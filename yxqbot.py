from __future__ import annotations

import atexit
from collections import Counter
from datetime import date, datetime, timedelta
from functools import lru_cache
import getpass
import hashlib
import hmac
import json
import math
import os
from pathlib import Path
import random
import re
import shutil
import sqlite3
import sys
import time
import unicodedata

try:
    import numpy as np

    _NP_RNG = np.random.default_rng()
    _HAS_NUMPY = True
except ImportError:
    _NP_RNG = None
    _HAS_NUMPY = False

try:
    from prompt_toolkit import PromptSession
    from prompt_toolkit.completion import WordCompleter
    from prompt_toolkit.history import InMemoryHistory

    _HAS_PROMPT_TOOLKIT = True
except ImportError:
    _HAS_PROMPT_TOOLKIT = False

try:
    import readline

    _HAS_READLINE = True
except ImportError:
    _HAS_READLINE = False

admin = False
semi_admin = False
SERVER_MODE = False

BOT_VERSION = "v8"

_ADMIN_SALT = bytes.fromhex("c3f83367047f60a014b491799f370d0f")
_ADMIN_HASH = bytes.fromhex("2e3deea9b496f768e5efba8b513368f0e8fb39a5610d96e811965aa5c8b5caa1")

def _verify_admin_password(inline_pw: str = "") -> bool:
    pw = inline_pw.strip()
    if not pw:
        if SERVER_MODE:
            print(f"{RED}Usage in multiplayer: admin <password>{RESET}")
            return False
        try:
            pw = (
                getpass.getpass("Enter admin password: ")
                if sys.stdin.isatty()
                else input("Enter admin password: ")
            )
        except (EOFError, KeyboardInterrupt):
            return False
    candidate = hashlib.pbkdf2_hmac("sha256", pw.encode("utf-8"), _ADMIN_SALT, 260_000)
    if hmac.compare_digest(candidate, _ADMIN_HASH):
        return True
    print(f"{RED}Incorrect password.{RESET}")
    return False

RESET = "\033[0m"
BOLD = "\033[1m"
grey = "\033[38;5;242m"
GREEN = "\033[38;5;82m"
YELLOW = "\033[38;5;220m"
RED = "\033[38;5;196m"
CYAN = "\033[38;5;51m"
MAGENTA = "\033[38;5;201m"
GOLD = "\033[38;5;214m"

rarity_colours = {
    "common":    "\033[38;5;196m",  # Red
    "uncommon":  "\033[38;5;50m",   # Cyan
    "rare":      "\033[38;5;208m",  # Orange
    "epic":      "\033[38;5;33m",   # Blue
    "mythic":    "\033[38;5;129m",  # Purple
    "legendary": "\033[38;5;220m",  # Gold
    "fabled":    "\033[38;5;117m",  # Light blue
    "hidden":    "\033[38;5;205m",  # Pink
    "cosmic":    "\033[38;5;159m",  # Iridescent ice-cyan (gem tier)
    "cheats":    "\033[38;5;82m",   # Green
}

animals_by_rarity = {
    "common":    ["Bee", "Bug", "Snail", "Beetle", "Butterfly"],
    "uncommon":  ["Chick", "Mouse", "Chicken", "Rabbit", "Chipmunk"],
    "rare":      ["Sheep", "Pig", "Cow", "Dog", "Cat"],
    "epic":      ["Crocodile", "Tiger", "Penguin", "Elephant", "Whale"],
    "mythic":    ["Dragon", "Unicorn", "Snowman", "Ghost", "Dove"],
    "legendary": ["Deer", "Fox", "Lion", "Owl", "Squid"],
    "fabled":    ["Boar", "Eagle", "Frog", "Gorilla", "Wolf"],
    "hidden":    ["Koala", "Lizard", "Monkey", "Snake", "Octopus"],
    "cheats":    ["Eight", "Acht", "Otto", "Åtte", "Octa"],
}

options = list(animals_by_rarity.keys())
chances = [0.50, 0.30, 0.10, 0.01, 0.001, 0.0005, 0.00001, 0.000001, 0]

_RARITY_BASE_STATS = {
    "common":    (25, 5),
    "uncommon":  (50, 10),
    "rare":      (75, 15),
    "epic":      (100, 20),
    "mythic":    (125, 25),
    "legendary": (150, 30),
    "fabled":    (175, 35),
    "hidden":    (200, 40),
    "cheats":    (8888, 888),
}

_ROLE_MODS = (
    (0.7, 1.4, "Attacker"),
    (1,   1,   "Balanced"),
    (1.4, 0.7, "Tank"),
    (1.2, 0.9, "Defender"),
    (0.9, 1.2, "Speedster"),
)
ROLE_INFO = {
    "Attacker":  ("20% crit chance (1.5x DMG)", "Power Strike (1.6x DMG every 3 turns)"),
    "Balanced":  ("Regenerates 5% max HP after acting", "Harmony (1.25x DMG + 8% team heal every 3 turns)"),
    "Tank":      ("2.5x aggro weight regardless of slot", "Fortify Bash (1.2x DMG + 15% self-heal every 3 turns)"),
    "Defender":  ("Reduces incoming damage by 20%", "Shield Slam (1.35x DMG + 10% self-heal every 3 turns)"),
    "Speedster": ("15% dodge chance & +10% turn priority", "Double Strike (2 hits at 0.8x DMG every 3 turns)"),
}
_AWAKENED_ROLE_BONUS = {
    "Attacker":  "+10% Crit Chance & 2.0x Power Strike",
    "Balanced":  "Basic turns heal lowest ally 5% & 12% Harmony team heal",
    "Tank":      "+10% Damage Reduction & 20% Fortify heal",
    "Defender":  "10% built-in Thorns & 1.65x Shield Slam",
    "Speedster": "+5% Dodge Chance & 1.0x Double Strike hits",
}
_ROLE_LOWER = {r.lower(): r for r in ROLE_INFO}

animal_stats = {
    animal: {
        "health": base_hp * hp_m,
        "strength": base_str * str_m,
        "role": role,
    }
    for rarity, (base_hp, base_str) in _RARITY_BASE_STATS.items()
    for animal, (hp_m, str_m, role) in zip(animals_by_rarity[rarity], _ROLE_MODS)
}

all_animals = [
    animal
    for rarity, animal_list in animals_by_rarity.items()
    if rarity != "cheats"
    for animal in animal_list
]
_NON_CHEAT_RARITIES = tuple(r for r in options if r != "cheats")

_BOSS_POOL = (
    animals_by_rarity["mythic"]
    + animals_by_rarity["legendary"]
    + animals_by_rarity["fabled"]
)
_RAID_BOSS_POOL = (
    animals_by_rarity["legendary"]
    + animals_by_rarity["fabled"]
    + animals_by_rarity["hidden"]
)

zoo_points = {
    "common": 1,
    "uncommon": 5,
    "rare": 20,
    "epic": 250,
    "mythic": 3000,
    "legendary": 10000,
    "fabled": 100000,
    "hidden": 500000,
    "cheats": 88888888,
}

SELL_VALUES = {
    "common": 3,
    "uncommon": 10,
    "rare": 35,
    "epic": 180,
    "mythic": 750,
    "legendary": 3000,
    "fabled": 15000,
    "hidden": 75000,
    "cheats": 888888,
}

SACRIFICE_XP = {
    "common": 50,
    "uncommon": 150,
    "rare": 400,
    "epic": 1500,
    "mythic": 5000,
    "legendary": 15000,
    "fabled": 50000,
    "hidden": 200000,
    "cheats": 888888,
}

# GEMS (including Hidden & Cosmic overclock tiers) ##############################
gem_stats = {
    "common":    {"uses": 100,  "animals": 2,  "luck": 1.0001, "xp_mult": 1.15, "value": 150,    "shrine_pts": 1},
    "uncommon":  {"uses": 200,  "animals": 3,  "luck": 1.0005, "xp_mult": 1.30, "value": 350,    "shrine_pts": 3},
    "rare":      {"uses": 300,  "animals": 4,  "luck": 1.001,  "xp_mult": 1.50, "value": 800,    "shrine_pts": 10},
    "epic":      {"uses": 400,  "animals": 5,  "luck": 1.005,  "xp_mult": 1.75, "value": 2000,   "shrine_pts": 30},
    "mythic":    {"uses": 500,  "animals": 6,  "luck": 1.01,   "xp_mult": 2.00, "value": 5000,   "shrine_pts": 100},
    "legendary": {"uses": 600,  "animals": 7,  "luck": 1.05,   "xp_mult": 2.50, "value": 12000,  "shrine_pts": 300},
    "fabled":    {"uses": 700,  "animals": 8,  "luck": 1.10,   "xp_mult": 3.00, "value": 30000,  "shrine_pts": 1000},
    "hidden":    {"uses": 1000, "animals": 10, "luck": 1.25,   "xp_mult": 4.00, "value": 100000, "shrine_pts": 10000},
    "cosmic":    {"uses": 1500, "animals": 12, "luck": 1.50,   "xp_mult": 6.00, "value": 500000, "shrine_pts": 100000},
}
GEM_TIERS = tuple(gem_stats.keys())
GEM_TYPES = ("diamond", "heart", "star")
_GEM_META = (
    ("diamond", "♦", "Diamond", "extra animals"),
    ("heart",   "♥", "Heart",   "luck boost"),
    ("star",    "★", "Star",    "XP & battle loot"),
)

# WEAPONS, RELICS & ABSOLUTE WEAPONS (bitmask effects for fast combat) ##########
EFF_LIFESTEAL  = 1 << 0
EFF_THORNS     = 1 << 1
EFF_SPLASH     = 1 << 2
EFF_STR_BOOST  = 1 << 3
EFF_HP_BOOST   = 1 << 4
EFF_ASSASSIN   = 1 << 5
EFF_EVASION    = 1 << 6
EFF_EXECUTE    = 1 << 7
EFF_PERCENT_HP = 1 << 8
EFF_TEAM_HEAL  = 1 << 9

_EFF_BITS = {
    "lifesteal":  EFF_LIFESTEAL,
    "thorns":     EFF_THORNS,
    "splash":     EFF_SPLASH,
    "str_boost":  EFF_STR_BOOST,
    "hp_boost":   EFF_HP_BOOST,
    "assassin":   EFF_ASSASSIN,
    "evasion":    EFF_EVASION,
    "execute":    EFF_EXECUTE,
    "percent_hp": EFF_PERCENT_HP,
    "team_heal":  EFF_TEAM_HEAL,
}

MAX_WEAPON_LEVEL = 50
RELIC_CRAFT_WEAPON_REQ = 50
RELIC_CRAFT_COIN_REQ = 100_000

WEAPONS = {
    "vampire_fang": {
        "name": "Vampire Fang",
        "alias": "fang",
        "effects": ("lifesteal",),
        "price": 2500,
        "relic": False,
        "desc": "Heal 20% of damage dealt",
    },
    "thorn_shield": {
        "name": "Thorn Shield",
        "alias": "shield",
        "effects": ("thorns",),
        "price": 2500,
        "relic": False,
        "desc": "Reflect 15% of damage taken",
    },
    "flame_staff": {
        "name": "Flame Staff",
        "alias": "staff",
        "effects": ("splash",),
        "price": 3500,
        "relic": False,
        "desc": "Deal 25% splash damage to other enemies",
    },
    "power_blade": {
        "name": "Power Blade",
        "alias": "blade",
        "effects": ("str_boost",),
        "price": 3000,
        "relic": False,
        "desc": "+20% STR in battle",
    },
    "titan_armor": {
        "name": "Titan Armor",
        "alias": "armor",
        "effects": ("hp_boost",),
        "price": 3000,
        "relic": False,
        "desc": "+25% Max HP in battle",
    },
    "shadow_dagger": {
        "name": "Shadow Dagger",
        "alias": "dagger",
        "effects": ("assassin",),
        "price": 3500,
        "relic": False,
        "desc": "+15% Crit Chance & +30% Crit Damage",
    },
    "wind_cloak": {
        "name": "Wind Cloak",
        "alias": "cloak",
        "effects": ("evasion",),
        "price": 3200,
        "relic": False,
        "desc": "+15% Dodge Chance & +10% Max HP",
    },
    "executioner_axe": {
        "name": "Executioner Axe",
        "alias": "axe",
        "effects": ("execute",),
        "price": 4000,
        "relic": False,
        "desc": "+40% DMG vs enemies below 50% HP",
    },
    "venom_bow": {
        "name": "Venom Bow",
        "alias": "bow",
        "effects": ("percent_hp",),
        "price": 3500,
        "relic": False,
        "desc": "Bonus 5% of target's Max HP per hit",
    },
    "holy_mace": {
        "name": "Holy Mace",
        "alias": "mace",
        "effects": ("team_heal",),
        "price": 3200,
        "relic": False,
        "desc": "Heals lowest-HP ally for 8% Max HP after acting",
    },
    "bloodfire_staff": {
        "name": "Bloodfire Staff",
        "alias": "bloodfire",
        "effects": ("lifesteal", "splash"),
        "price": 0,
        "relic": True,
        "recipe": ("vampire_fang", "flame_staff"),
        "desc": "[RELIC] 20% Lifesteal + 25% Splash DMG",
    },
    "aegis_of_thorns": {
        "name": "Aegis of Thorns",
        "alias": "aegis",
        "effects": ("hp_boost", "thorns"),
        "price": 0,
        "relic": True,
        "recipe": ("titan_armor", "thorn_shield"),
        "desc": "[RELIC] +25% Max HP + 15% Thorns reflect",
    },
    "phantom_reaper": {
        "name": "Phantom Reaper",
        "alias": "reaper",
        "effects": ("assassin", "execute"),
        "price": 0,
        "relic": True,
        "recipe": ("shadow_dagger", "executioner_axe"),
        "desc": "[RELIC] +15% Crit/+30% Crit DMG + 40% Execute",
    },
    "storm_tempest": {
        "name": "Storm Tempest",
        "alias": "tempest",
        "effects": ("evasion", "str_boost"),
        "price": 0,
        "relic": True,
        "recipe": ("wind_cloak", "power_blade"),
        "desc": "[RELIC] +15% Dodge/+10% HP + +20% STR",
    },
    "plague_chalice": {
        "name": "Plague Chalice",
        "alias": "chalice",
        "effects": ("percent_hp", "team_heal"),
        "price": 0,
        "relic": True,
        "recipe": ("venom_bow", "holy_mace"),
        "desc": "[RELIC] 5% Max-HP Venom + 8% Lowest-Ally Heal",
    },
    "celestial_omniblade": {
        "name": "Celestial Omniblade",
        "alias": "omniblade",
        "effects": ("str_boost", "assassin", "execute"),
        "price": 0,
        "relic": False,
        "absolute": True,
        "desc": "[ABSOLUTE] +25% STR + 19% Crit/38% Crit DMG + 50% Execute",
    },
    "eternal_bastion": {
        "name": "Eternal Bastion",
        "alias": "bastion",
        "effects": ("hp_boost", "thorns", "team_heal"),
        "price": 0,
        "relic": False,
        "absolute": True,
        "desc": "[ABSOLUTE] +31% Max HP + 19% Thorns + 10% Lowest-Ally Heal",
    },
    "void_cataclysm": {
        "name": "Void Cataclysm",
        "alias": "cataclysm",
        "effects": ("lifesteal", "splash", "percent_hp"),
        "price": 0,
        "relic": False,
        "absolute": True,
        "desc": "[ABSOLUTE] 25% Lifesteal + 31% Splash + 6.25% Max-HP Void DMG",
    },
}
BASE_WEAPON_IDS = tuple(wid for wid, w in WEAPONS.items() if not w["relic"] and not w.get("absolute"))
RELIC_IDS = tuple(wid for wid, w in WEAPONS.items() if w["relic"])
ABSOLUTE_WEAPON_IDS = tuple(wid for wid, w in WEAPONS.items() if w.get("absolute"))

_WEAPON_MASK: dict[str, int] = {}
_WEAPON_LOOKUP: dict[str, str] = {}
for _wid, _wdata in WEAPONS.items():
    _m = 0
    for _ef in _wdata["effects"]:
        _m |= _EFF_BITS[_ef]
    _WEAPON_MASK[_wid] = _m
    _WEAPON_LOOKUP[_wid] = _wid
    _WEAPON_LOOKUP[_wdata["name"].lower()] = _wid
    _WEAPON_LOOKUP[_wdata["alias"]] = _wid

# ENDGAME CONSTANTS: MASTERY, VARIANTS, ASCENSION, LAB, AWAKENING, MUTATORS #####
MASTERY_TIERS = (
#   (threshold, name, color, stat_bonus, zp_mult)
    (5_000_000, "Celestial", CYAN,    0.50, 3.00),
    (1_000_000, "Gold",      YELLOW,  0.30, 2.00),
    (100_000,   "Silver",    "\033[38;5;252m", 0.15, 1.50),
    (1_000,     "Bronze",    "\033[38;5;173m", 0.05, 1.25),
)

VARIANTS = {
    "shiny":     {"chance": 1 / 10_000,    "mult": 1.15, "symbol": "✦", "color": YELLOW,  "label": "Shiny"},
    "corrupted": {"chance": 1 / 250_000,   "mult": 1.30, "symbol": "☣", "color": MAGENTA, "label": "Corrupted"},
    "cosmic":    {"chance": 1 / 2_500_000, "mult": 1.50, "symbol": "✧", "color": CYAN,    "label": "Cosmic"},
}
VARIANT_ORDER = ("cosmic", "corrupted", "shiny")

ASCENSION_PERKS = {
    "luck":        {"name": "Astral Fortune",  "base_cost": 2,  "max": None, "desc": "+10% base hunt luck per level"},
    "extra_catch": {"name": "Twin Nets",       "base_cost": 10, "max": None, "desc": "+1 extra animal per hunt per level"},
    "keep_gear":   {"name": "Soulbound Vault", "base_cost": 5,  "max": 3,    "desc": "Keep +1 equipped weapon slot on Ascend (max 3)"},
    "power":       {"name": "Starlit Might",   "base_cost": 3,  "max": None, "desc": "+5% all animal HP & STR per level"},
    "wealth":      {"name": "Astral Greed",    "base_cost": 3,  "max": None, "desc": "+10% coins & battle XP per level"},
}

RESEARCH_LAB = {
    "crit_dmg":  {"name": "Lethal Precision", "desc": "+5% Crit Damage per tier"},
    "xp_boost":  {"name": "Neural Training",  "desc": "+10% Battle & Sacrifice XP per tier"},
    "boss_loot": {"name": "Relic Cartography","desc": "+15% Boss & Raid coins/gear bonus per tier"},
    "vitality":  {"name": "Bio-Fortification","desc": "+5% Team Max HP per tier"},
    "ferocity":  {"name": "Apex Adrenaline",  "desc": "+5% Team STR per tier"},
}

AWAKEN_REQ_LEVEL = 250
AWAKEN_REQ_DUPS_BY_RARITY = {
    "common":    500_000,
    "uncommon":  300_000,
    "rare":      200_000,
    "epic":       20_000,
    "mythic":      2_000,
    "legendary":   1_000,
    "fabled":         20,
    "hidden":          2,
    "cheats":          1,
}
AWAKEN_REQ_COINS = 10_000_000

MUTATORS = {
    "double_stats": {
        "name": "Titan Foes",
        "desc": "Enemies have 2x HP & 2x STR",
        "coin_bonus": 1.50,
        "xp_bonus": 1.00,
        "drop_bonus": 0.25,
    },
    "no_speed_cap": {
        "name": "Unbound Tempo",
        "desc": "Speedster priority cap widens from 25–75% to 10–90%",
        "coin_bonus": 0.50,
        "xp_bonus": 0.50,
        "drop_bonus": 0.05,
    },
    "early_sd": {
        "name": "Bloodlust",
        "desc": "Sudden Death escalates starting at Round 10",
        "coin_bonus": 0.75,
        "xp_bonus": 0.50,
        "drop_bonus": 0.10,
    },
    "no_heal": {
        "name": "Cursed Ground",
        "desc": "All healing & lifesteal are disabled for both sides",
        "coin_bonus": 1.00,
        "xp_bonus": 0.75,
        "drop_bonus": 0.15,
    },
}

MAX_TOWER_FLOOR = 100
TOWER_MODIFIERS = (
    ("no_heal",       "No Healing (all heals disabled)"),
    ("double_shield", "2x Enemy Shield (2x enemy HP)"),
    ("thorns_30",     "Abyssal Thorns (enemies reflect 30% DMG)"),
    ("triple_boss",   "Triple Bosses (3 boss-tier foes)"),
    ("enraged",       "Enraged (+50% enemy STR)"),
    ("armored",       "Armored (-25% damage taken by enemies)"),
)

RAID_ATTACK_CAP = 100
RAID_WINDOW_SECONDS = 15 * 60

MAX_COOLDOWN_LEVEL = 8
MAX_BULK_HUNT_LEVEL = 10
MAX_BULK_BATTLE_LEVEL = 10

DEFAULT_SETTINGS = {
    "battle_speed": "normal",  # normal | fast | instant
    "difficulty":   "normal",  # easy | normal | hard
    "auto_equip":   "off",     # on | off
    "auto_sell":    "off",     # off | common | uncommon | rare | epic
    "auto_fuse":    "off",     # off | common | uncommon | rare | epic | mythic | legendary
}
_VALID_SETTINGS = {
    "battle_speed": ("normal", "fast", "instant"),
    "difficulty":   ("easy", "normal", "hard"),
    "auto_equip":   ("on", "off"),
    "auto_sell":    ("off", "common", "uncommon", "rare", "epic"),
    "auto_fuse":    ("off", "common", "uncommon", "rare", "epic", "mythic", "legendary"),
}
_AUTO_SELL_ORDER = ("common", "uncommon", "rare", "epic")
_AUTO_FUSE_ORDER = ("common", "uncommon", "rare", "epic", "mythic", "legendary")

QUEST_POOL = (
    ("hunt",            15,      150, "diamond:uncommon",  "Hunt 15 times"),
    ("battle_win",       5,      250, "star:uncommon",     "Win 5 battles"),
    ("catch_rare_plus",  3,      300, "heart:rare",        "Catch 3 Rare+ animals"),
    ("sell_or_sac",      5,      150, "diamond:common",    "Sell or sacrifice 5 animals"),
    ("earn_coins",    1000,      200, "heart:uncommon",    "Earn 1,000 coins"),
    ("hunt",            50,      600, "diamond:rare",      "Hunt 50 times"),
    ("hunt",           150,     1500, "diamond:epic",      "Hunt 150 times"),
    ("hunt",           400,     3500, "diamond:mythic",    "Hunt 400 times"),
    ("battle_win",      15,      800, "star:rare",         "Win 15 battles"),
    ("battle_win",      40,     2000, "star:epic",         "Win 40 battles"),
    ("battle_win",     100,     5000, "star:mythic",       "Win 100 battles"),
    ("catch_rare_plus", 10,      850, "heart:epic",        "Catch 10 Rare+ animals"),
    ("catch_rare_plus", 30,     2500, "heart:mythic",      "Catch 30 Rare+ animals"),
    ("catch_epic_plus",  2,     1800, "heart:epic",        "Catch 2 Epic+ animals"),
    ("catch_epic_plus",  8,     5500, "heart:legendary",   "Catch 8 Epic+ animals"),
    ("sell_or_sac",     25,      700, "diamond:rare",      "Sell or sacrifice 25 animals"),
    ("sell_or_sac",    100,     2200, "star:epic",         "Sell or sacrifice 100 animals"),
    ("earn_coins",   10000,     1000, "heart:rare",        "Earn 10,000 coins"),
    ("earn_coins",   50000,     3500, "star:epic",         "Earn 50,000 coins"),
    ("earn_coins",  250000,    12000, "diamond:legendary", "Earn 250,000 coins"),
    ("boss_win",         1,     1400, "star:rare",         "Defeat 1 Boss in battle"),
    ("boss_win",         5,     5500, "diamond:mythic",    "Defeat 5 Bosses in battle"),
    ("fuse_gems",        3,     1200, "heart:rare",        "Fuse gems 3 times"),
    ("tower_clear",      5,     3000, "star:epic",         "Clear 5 Abyss Tower floors"),
    ("raid_attack",      5,     4500, "diamond:epic",      "Attack a World Raid Boss 5 times"),
)
_QUEST_LABELS = {(q[0], q[1]): q[4] for q in QUEST_POOL}

ACHIEVEMENTS = (
    ("first_hunt",        "First Steps",      "Hunt for the first time",          50,   None),
    ("hunter_100",        "Seasoned Hunter",  "Complete 100 hunts",              400,   "diamond:rare"),
    ("hunter_1k",         "Master Tracker",   "Complete 1,000 hunts",           2000,   "diamond:epic"),
    ("hunter_10k",        "Relentless Hunter","Complete 10,000 hunts",         12000,   "diamond:mythic"),
    ("hunter_100k",       "Apex Predator",    "Complete 100,000 hunts",        85000,   "diamond:fabled"),
    ("hunter_1m",         "Million Hunter",   "Complete 1,000,000 hunts",     350000,   "diamond:hidden"),
    ("first_win",         "First Victory",    "Win your first battle",            75,   None),
    ("warrior_25",        "Battle Veteran",   "Win 25 battles",                  600,   "star:rare"),
    ("warrior_250",       "Arena Champion",   "Win 250 battles",                5500,   "star:epic"),
    ("warrior_2500",      "Warlord",          "Win 2,500 battles",             35000,   "star:legendary"),
    ("warrior_25k",       "Grand Marshal",    "Win 25,000 battles",           175000,   "star:fabled"),
    ("streak_10",         "Unstoppable",      "Reach a 10-win streak",           400,   "heart:epic"),
    ("streak_20",         "Legend",           "Reach a 20-win streak",          1200,   "star:mythic"),
    ("boss_slayer",       "Boss Slayer",      "Defeat a Boss in battle",         800,   "diamond:epic"),
    ("complete_common",   "Common Curator",   "Discover all Common animals",     200,   None),
    ("complete_uncommon", "Uncommon Curator", "Discover all Uncommon animals",   400,   None),
    ("complete_rare",     "Rare Curator",     "Discover all Rare animals",      1000,   None),
    ("zoo_half",          "Halfway There",    "Discover 20/40 animals",         1200,   "heart:mythic"),
    ("rich_10k",          "High Roller",      "Hold 10,000+ coins at once",      400,   "star:epic"),
    ("first_ascend",      "Starborn",         "Ascend for the first time",     18000,   "heart:fabled"),
    ("first_awaken",      "Awakened Power",   "Awaken any animal",             35000,   "star:fabled"),
    ("tower_100",         "Abyss Conqueror",  "Clear Tower Floor 100",        175000,   "star:hidden"),
    ("raid_slayer",       "World Breaker",    "Defeat a World Raid Boss",      90000,   "diamond:fabled"),
)
_ACH_MAP = {a[0]: a for a in ACHIEVEMENTS}

_ANIMAL_RARITY = {
    animal: rarity
    for rarity, animal_list in animals_by_rarity.items()
    for animal in animal_list
}
_ANIMAL_COLOUR = {
    animal: rarity_colours.get(rarity, "")
    for animal, rarity in _ANIMAL_RARITY.items()
}
_ANIMAL_LOWER = {animal.lower(): animal for animal in animal_stats}
_RARE_PLUS = frozenset(
    animal
    for rarity, animal_list in animals_by_rarity.items()
    if rarity not in ("common", "uncommon")
    for animal in animal_list
)
_EPIC_PLUS = frozenset(
    animal
    for rarity, animal_list in animals_by_rarity.items()
    if rarity not in ("common", "uncommon", "rare")
    for animal in animal_list
)
_ANIMAL_HUNT_MSG = {
    animal: (
        f"You caught {'an' if animal[0].lower() in 'aeio' else 'a'} "
        f"{_ANIMAL_COLOUR[animal]}{animal}{RESET}!"
    )
    for animal in animal_stats
}
_RARITY_HEADER = {
    rarity: f"{rarity_colours.get(rarity, '')}❏ {BOLD}{rarity.capitalize()} ❐{RESET}"
    for rarity in animals_by_rarity
}
_ZOO_PREFIX = {
    animal: f"{_ANIMAL_COLOUR[animal]}{animal:<10}: "
    for animal in animal_stats
}
_GEM_LABEL = {
    gtype: {
        tier: f"{rarity_colours.get(tier, '')}{tier.capitalize()} {gtype.capitalize()}{RESET}"
        for tier in gem_stats
    }
    for gtype in GEM_TYPES
}

@lru_cache(maxsize=64)
def _get_hunt_probs(luck_key: int) -> tuple[tuple[float, ...], tuple[float, ...]]:
    luck_mult = luck_key / 10_000.0
    raw = []
    cum = []
    running = 0.0
    for i, rarity in enumerate(options):
        if rarity == "cheats":
            continue
        w = chances[i] * (luck_mult if i > 0 else 1.0)
        for _ in animals_by_rarity[rarity]:
            raw.append(w)
            running += w
            cum.append(running)
    inv = 1.0 / running
    probs = tuple(w * inv for w in raw)
    return tuple(cum), probs

def _sample_binomial_fallback(n: int, p: float) -> int:
    if n <= 0 or p <= 0.0:
        return 0
    if p >= 1.0:
        return n
    lam = n * p
    if lam < 30.0:
        limit = math.exp(-lam)
        k = 0
        prod = 1.0
        rand = random.random
        while True:
            k += 1
            prod *= rand()
            if prod <= limit:
                return min(n, k - 1)
    std = math.sqrt(n * p * (1.0 - p))
    return max(0, min(n, round(random.gauss(lam, std))))

zoo: dict[str, int] = {}
lifetime_caught: dict[str, int] = {}
variants: dict[str, dict[str, int]] = {}
awakened: set[str] = set()
animal_levels: dict[str, dict[str, int]] = {}
team: list[str | None] = [None, None, None]
streak = 0
max_streak = 0
wins = 0
losses = 0
hunts = 0
battles = 0

coins = 0
daily_streak = 0
daily_last_date = ""
cooldown_level = 0
bulk_hunt_level = 0
bulk_battle_level = 0
bosses_defeated = 0

gem_inventory: dict[str, dict[str, int]] = {}
equipped_gems: dict[str, dict | None] = {}
weapons_inventory: dict[str, int] = {}
weapon_levels: dict[str, int] = {}
equipped_weapons: list[str | None] = [None, None, None]
settings: dict[str, str] = {}
daily_quests: list[dict] = []
quests_date = ""
unlocked_achievements: dict[str, str] = {}

ascensions = 0
astral_shards = 0
ascension_perks: dict[str, int] = {}
research_lab: dict[str, int] = {}
shrine_points: dict[str, int] = {}
tower_floor = 1
tower_best = 0
tower_absolute_claimed = False
raid_state: dict = {}
raids_defeated = 0
raid_attacks_used = 0
raid_window_start = 0.0
active_mutators: set[str] = set()
_bj_game: dict | None = None

COOLDOWN = 2.0
last_hunt_time = -10.0

DB_FILE = "yxqbot.db"
_current_profile = "default"
_PROFILES_DIR = Path("profiles")
_BACKUPS_DIR = Path("backups")
_SAFE_NAME_RE = re.compile(r"^[a-zA-Z0-9_-]{1,32}$")

_db_conn: sqlite3.Connection | None = None
_db_path: str | None = None

_dirty_zoo: set[str] = set()
_dirty_mastery: set[str] = set()
_dirty_variants: set[str] = set()
_dirty_awakened: set[str] = set()
_dirty_levels: set[str] = set()
_dirty_gems_inv: set[tuple[str, str]] = set()
_dirty_gems_eq = False
_dirty_player = False
_dirty_stats = False
_dirty_economy = False
_dirty_settings = False
_dirty_weapons_inv: set[str] = set()
_dirty_weapon_levels: set[str] = set()
_dirty_weapons_eq = False
_dirty_quests = False
_dirty_achievements: set[str] = set()
_dirty_endgame = False

def _spawn_raid_boss(tier: int) -> dict:
    boss_name = random.choice(_RAID_BOSS_POOL)
    max_hp = round(750_000 * (4 ** (tier - 1)))
    return {
        "tier": tier,
        "boss": boss_name,
        "hp": max_hp,
        "max_hp": max_hp,
        "total_dmg": 0,
        "attacks": 0,
    }

def _reset_state() -> None:
    global zoo, lifetime_caught, variants, awakened, animal_levels, team
    global streak, max_streak, wins, losses, hunts, battles
    global coins, daily_streak, daily_last_date, cooldown_level, bulk_hunt_level, bulk_battle_level, bosses_defeated
    global gem_inventory, equipped_gems, weapons_inventory, weapon_levels, equipped_weapons
    global settings, daily_quests, quests_date, unlocked_achievements, last_hunt_time
    global ascensions, astral_shards, ascension_perks, research_lab, shrine_points
    global tower_floor, tower_best, tower_absolute_claimed, raid_state, raids_defeated
    global raid_attacks_used, raid_window_start, active_mutators, _bj_game

    zoo = {animal: 0 for animal in animal_stats}
    lifetime_caught = {animal: 0 for animal in animal_stats}
    variants = {animal: {"shiny": 0, "corrupted": 0, "cosmic": 0} for animal in animal_stats}
    awakened = set()
    animal_levels = {animal: {"level": 0, "xp": 0} for animal in animal_stats}
    team = [None, None, None]
    streak = 0
    max_streak = 0
    wins = 0
    losses = 0
    hunts = 0
    battles = 0

    coins = 0
    daily_streak = 0
    daily_last_date = ""
    cooldown_level = 0
    bulk_hunt_level = 0
    bulk_battle_level = 0
    bosses_defeated = 0

    gem_inventory = {
        gtype: {tier: (1 if tier not in ("hidden", "cosmic") else 0) for tier in gem_stats}
        for gtype in GEM_TYPES
    }
    equipped_gems = {gtype: None for gtype in GEM_TYPES}
    weapons_inventory = {wid: 0 for wid in WEAPONS}
    weapon_levels = {wid: 0 for wid in WEAPONS}
    equipped_weapons = [None, None, None]
    settings = dict(DEFAULT_SETTINGS)
    daily_quests = []
    quests_date = ""
    unlocked_achievements = {}
    last_hunt_time = -10.0

    ascensions = 0
    astral_shards = 0
    ascension_perks = {k: 0 for k in ASCENSION_PERKS}
    research_lab = {k: 0 for k in RESEARCH_LAB}
    shrine_points = {gt: 0 for gt in GEM_TYPES}
    tower_floor = 1
    tower_best = 0
    tower_absolute_claimed = False
    raid_state = _spawn_raid_boss(1)
    raids_defeated = 0
    raid_attacks_used = 0
    raid_window_start = 0.0
    active_mutators = set()
    _bj_game = None
    _clear_dirty()

def _clear_dirty() -> None:
    global _dirty_gems_eq, _dirty_player, _dirty_stats, _dirty_economy
    global _dirty_settings, _dirty_weapons_eq, _dirty_quests, _dirty_endgame
    _dirty_zoo.clear()
    _dirty_mastery.clear()
    _dirty_variants.clear()
    _dirty_awakened.clear()
    _dirty_levels.clear()
    _dirty_gems_inv.clear()
    _dirty_weapons_inv.clear()
    _dirty_weapon_levels.clear()
    _dirty_achievements.clear()
    _dirty_gems_eq = False
    _dirty_player = False
    _dirty_stats = False
    _dirty_economy = False
    _dirty_settings = False
    _dirty_weapons_eq = False
    _dirty_quests = False
    _dirty_endgame = False

# STAT & ENDGAME MULTIPLIER HELPERS #############################################
def get_effective_cooldown() -> float:
    return max(0.4, round(COOLDOWN - cooldown_level * 0.2, 1))

def get_max_bulk_hunt() -> int:
    return 1 if bulk_hunt_level <= 0 else min(100, bulk_hunt_level * 10)

def get_max_bulk_battle() -> int:
    return 1 if bulk_battle_level <= 0 else min(100, bulk_battle_level * 10)

def get_awaken_req_dups(animal_name: str) -> int:
    return AWAKEN_REQ_DUPS_BY_RARITY.get(_ANIMAL_RARITY[animal_name], 1)

def get_dup_bonus(animal_name: str) -> float:
    dups = max(0, zoo[animal_name] - 1)
    return min(0.25, dups * 0.005)

def get_mastery_info(animal_name: str) -> tuple[str, str, float, float]:
    total = lifetime_caught.get(animal_name, 0)
    for threshold, name, col, s_bonus, zp_m in MASTERY_TIERS:
        if total >= threshold:
            return name, col, s_bonus, zp_m
    return "None", grey, 0.0, 1.0

def get_variant_bonus(animal_name: str) -> tuple[str | None, float]:
    vmap = variants.get(animal_name)
    if vmap:
        for vkey in VARIANT_ORDER:
            if vmap.get(vkey, 0) > 0:
                return vkey, VARIANTS[vkey]["mult"]
    return None, 1.0

def get_shrine_level(gtype: str) -> int:
    pts = shrine_points.get(gtype, 0)
    return int(math.sqrt(pts / 10_000)) if pts >= 10_000 else 0

def get_tower_stat_mult() -> float:
    capped_best = min(MAX_TOWER_FLOOR, tower_best)
    return 1.0 + (capped_best // 10) * 0.005

def get_total_luck_mult() -> float:
    heart_eq = equipped_gems["heart"]
    gem_luck = gem_stats[heart_eq["tier"]]["luck"] if heart_eq else 1.0
    shrine_luck = 1.0 + get_shrine_level("heart") * 0.02
    asc_luck = 1.0 + ascension_perks.get("luck", 0) * 0.10
    return gem_luck * shrine_luck * asc_luck

def get_mutator_multipliers() -> tuple[float, float, float]:
    c = 1.0
    x = 1.0
    d = 0.0
    for m in active_mutators:
        md = MUTATORS[m]
        c += md["coin_bonus"]
        x += md["xp_bonus"]
        d += md["drop_bonus"]
    return c, x, d

def get_weapon_scale(wid: str | None) -> float:
    if not wid:
        return 1.0
    base = 1.0 + 0.02 * weapon_levels.get(wid, 0)
    return base * 1.25 if WEAPONS[wid].get("absolute") else base

def get_animal_stats(
    animal_name: str,
    level_override: int | None = None,
    include_dup_bonus: bool = True,
    for_player: bool = True,
) -> dict:
    base = animal_stats[animal_name]
    lvl = level_override if level_override is not None else animal_levels[animal_name]["level"]
    is_awakened = for_player and (animal_name in awakened)
    hp_per_lvl = 3.5 if is_awakened else 2.5
    str_per_lvl = 0.75 if is_awakened else 0.5

    hp = base["health"] + (lvl * hp_per_lvl)
    strength = base["strength"] + (lvl * str_per_lvl)

    if include_dup_bonus:
        mult = 1.0 + get_dup_bonus(animal_name)
        hp *= mult
        strength *= mult

    if for_player:
        _, _, m_bonus, _ = get_mastery_info(animal_name)
        _, v_mult = get_variant_bonus(animal_name)
        asc_mult = 1.0 + ascension_perks.get("power", 0) * 0.05
        tower_mult = get_tower_stat_mult()
        hp_lab = 1.0 + research_lab.get("vitality", 0) * 0.05
        str_lab = 1.0 + research_lab.get("ferocity", 0) * 0.05

        common_mult = (1.0 + m_bonus) * v_mult * asc_mult * tower_mult
        hp *= common_mult * hp_lab
        strength *= common_mult * str_lab

    return {
        "health": round(hp, 1),
        "strength": round(strength, 1),
        "level": lvl,
    }

def _calc_total_zoo_points(rarities: tuple[str, ...] | None = None) -> int:
    total = 0
    pool = rarities if rarities is not None else tuple(animals_by_rarity.keys())
    for rarity in pool:
        pts = zoo_points.get(rarity, 0)
        for animal in animals_by_rarity[rarity]:
            cnt = lifetime_caught.get(animal, 0)
            if cnt > 0:
                _, _, _, zp_mult = get_mastery_info(animal)
                total += round(cnt * pts * zp_mult)
    return total

# Database ######################################################################
def _get_conn() -> sqlite3.Connection:
    global _db_conn, _db_path
    if _db_conn is None or _db_path != DB_FILE:
        if _db_conn is not None:
            _db_conn.close()
        conn = sqlite3.connect(DB_FILE)
        conn.execute("PRAGMA journal_mode = DELETE")
        conn.execute("PRAGMA synchronous = NORMAL")
        conn.execute("PRAGMA temp_store = MEMORY")
        _db_conn = conn
        _db_path = DB_FILE
    return _db_conn

def close_db() -> None:
    global _db_conn, _db_path
    if _db_conn is not None:
        _db_conn.close()
        _db_conn = None
        _db_path = None

atexit.register(close_db)

def init_db() -> None:
    conn = _get_conn()
    conn.executescript(
        """
        CREATE TABLE IF NOT EXISTS zoo (animal TEXT PRIMARY KEY, count INTEGER);
        CREATE TABLE IF NOT EXISTS mastery (animal TEXT PRIMARY KEY, lifetime INTEGER);
        CREATE TABLE IF NOT EXISTS variants (animal TEXT PRIMARY KEY, shiny INTEGER, corrupted INTEGER, cosmic INTEGER);
        CREATE TABLE IF NOT EXISTS awakened (animal TEXT PRIMARY KEY);
        CREATE TABLE IF NOT EXISTS levels (animal TEXT PRIMARY KEY, level INTEGER, xp INTEGER);
        CREATE TABLE IF NOT EXISTS player (id INTEGER PRIMARY KEY, streak INTEGER, slot1 TEXT, slot2 TEXT, slot3 TEXT);
        CREATE TABLE IF NOT EXISTS gems_inv (gem_type TEXT, tier TEXT, count INTEGER, PRIMARY KEY (gem_type, tier));
        CREATE TABLE IF NOT EXISTS gems_equipped (gem_type TEXT PRIMARY KEY, equipped_tier TEXT, uses_left INTEGER);
        CREATE TABLE IF NOT EXISTS stats (id INTEGER PRIMARY KEY, hunts INTEGER, battles INTEGER, wins INTEGER, losses INTEGER, max_streak INTEGER);
        CREATE TABLE IF NOT EXISTS economy (
            id INTEGER PRIMARY KEY,
            coins INTEGER,
            daily_streak INTEGER,
            daily_last_date TEXT,
            cooldown_level INTEGER,
            bosses_defeated INTEGER
        );
        CREATE TABLE IF NOT EXISTS settings (key TEXT PRIMARY KEY, value TEXT);
        CREATE TABLE IF NOT EXISTS weapons_inv (weapon_id TEXT PRIMARY KEY, count INTEGER);
        CREATE TABLE IF NOT EXISTS weapon_levels (weapon_id TEXT PRIMARY KEY, level INTEGER);
        CREATE TABLE IF NOT EXISTS weapons_equipped (slot INTEGER PRIMARY KEY, weapon_id TEXT);
        CREATE TABLE IF NOT EXISTS quests (
            quest_date TEXT,
            slot INTEGER,
            qtype TEXT,
            target INTEGER,
            progress INTEGER,
            reward_coins INTEGER,
            reward_gem TEXT,
            claimed INTEGER,
            PRIMARY KEY (quest_date, slot)
        );
        CREATE TABLE IF NOT EXISTS achievements (ach_id TEXT PRIMARY KEY, unlocked_at TEXT);
        CREATE TABLE IF NOT EXISTS endgame_meta (key TEXT PRIMARY KEY, value TEXT);
        """
    )

def _endgame_meta_payload() -> list[tuple[str, str]]:
    return [
        ("ascensions", str(ascensions)),
        ("astral_shards", str(astral_shards)),
        ("ascension_perks", json.dumps(ascension_perks)),
        ("research_lab", json.dumps(research_lab)),
        ("shrine_points", json.dumps(shrine_points)),
        ("tower_floor", str(tower_floor)),
        ("tower_best", str(tower_best)),
        ("tower_absolute_claimed", "1" if tower_absolute_claimed else "0"),
        ("raid_state", json.dumps(raid_state)),
        ("raids_defeated", str(raids_defeated)),
        ("raid_attacks_used", str(raid_attacks_used)),
        ("raid_window_start", str(raid_window_start)),
        ("bulk_hunt_level", str(bulk_hunt_level)),
        ("bulk_battle_level", str(bulk_battle_level)),
        ("active_mutators", json.dumps(sorted(active_mutators))),
    ]

def _save_dirty() -> None:
    if not (
        _dirty_zoo
        or _dirty_mastery
        or _dirty_variants
        or _dirty_awakened
        or _dirty_levels
        or _dirty_gems_inv
        or _dirty_gems_eq
        or _dirty_player
        or _dirty_stats
        or _dirty_economy
        or _dirty_settings
        or _dirty_weapons_inv
        or _dirty_weapon_levels
        or _dirty_weapons_eq
        or _dirty_quests
        or _dirty_achievements
        or _dirty_endgame
    ):
        return

    conn = _get_conn()
    with conn:
        if _dirty_zoo:
            conn.executemany(
                "INSERT OR REPLACE INTO zoo (animal, count) VALUES (?, ?)",
                ((a, zoo[a]) for a in _dirty_zoo),
            )
        if _dirty_mastery:
            conn.executemany(
                "INSERT OR REPLACE INTO mastery (animal, lifetime) VALUES (?, ?)",
                ((a, lifetime_caught[a]) for a in _dirty_mastery),
            )
        if _dirty_variants:
            conn.executemany(
                "INSERT OR REPLACE INTO variants (animal, shiny, corrupted, cosmic) VALUES (?, ?, ?, ?)",
                (
                    (a, variants[a]["shiny"], variants[a]["corrupted"], variants[a]["cosmic"])
                    for a in _dirty_variants
                ),
            )
        if _dirty_awakened:
            conn.executemany(
                "INSERT OR REPLACE INTO awakened (animal) VALUES (?)",
                ((a,) for a in _dirty_awakened),
            )
        if _dirty_levels:
            conn.executemany(
                "INSERT OR REPLACE INTO levels (animal, level, xp) VALUES (?, ?, ?)",
                ((a, animal_levels[a]["level"], animal_levels[a]["xp"]) for a in _dirty_levels),
            )
        if _dirty_player:
            conn.execute(
                "INSERT OR REPLACE INTO player (id, streak, slot1, slot2, slot3) VALUES (1, ?, ?, ?, ?)",
                (streak, team[0], team[1], team[2]),
            )
        if _dirty_gems_inv:
            conn.executemany(
                "INSERT OR REPLACE INTO gems_inv (gem_type, tier, count) VALUES (?, ?, ?)",
                ((gt, t, gem_inventory[gt][t]) for gt, t in _dirty_gems_inv),
            )
        if _dirty_gems_eq:
            conn.executemany(
                "INSERT OR REPLACE INTO gems_equipped (gem_type, equipped_tier, uses_left) VALUES (?, ?, ?)",
                (
                    (gt, eq["tier"], eq["uses"]) if eq else (gt, None, 0)
                    for gt, eq in equipped_gems.items()
                ),
            )
        if _dirty_stats:
            conn.execute(
                "INSERT OR REPLACE INTO stats (id, hunts, battles, wins, losses, max_streak) VALUES (1, ?, ?, ?, ?, ?)",
                (hunts, battles, wins, losses, max_streak),
            )
        if _dirty_economy:
            conn.execute(
                "INSERT OR REPLACE INTO economy (id, coins, daily_streak, daily_last_date, cooldown_level, bosses_defeated) "
                "VALUES (1, ?, ?, ?, ?, ?)",
                (coins, daily_streak, daily_last_date, cooldown_level, bosses_defeated),
            )
        if _dirty_settings:
            conn.executemany(
                "INSERT OR REPLACE INTO settings (key, value) VALUES (?, ?)",
                settings.items(),
            )
        if _dirty_weapons_inv:
            conn.executemany(
                "INSERT OR REPLACE INTO weapons_inv (weapon_id, count) VALUES (?, ?)",
                ((wid, weapons_inventory[wid]) for wid in _dirty_weapons_inv),
            )
        if _dirty_weapon_levels:
            conn.executemany(
                "INSERT OR REPLACE INTO weapon_levels (weapon_id, level) VALUES (?, ?)",
                ((wid, weapon_levels[wid]) for wid in _dirty_weapon_levels),
            )
        if _dirty_weapons_eq:
            conn.executemany(
                "INSERT OR REPLACE INTO weapons_equipped (slot, weapon_id) VALUES (?, ?)",
                ((idx, wid) for idx, wid in enumerate(equipped_weapons, 1)),
            )
        if _dirty_quests and daily_quests:
            conn.executemany(
                "INSERT OR REPLACE INTO quests "
                "(quest_date, slot, qtype, target, progress, reward_coins, reward_gem, claimed) "
                "VALUES (?, ?, ?, ?, ?, ?, ?, ?)",
                (
                    (
                        quests_date,
                        q["slot"],
                        q["qtype"],
                        q["target"],
                        q["progress"],
                        q["reward_coins"],
                        q["reward_gem"],
                        1 if q["claimed"] else 0,
                    )
                    for q in daily_quests
                ),
            )
        if _dirty_achievements:
            conn.executemany(
                "INSERT OR REPLACE INTO achievements (ach_id, unlocked_at) VALUES (?, ?)",
                ((aid, unlocked_achievements[aid]) for aid in _dirty_achievements),
            )
        if _dirty_endgame:
            conn.executemany(
                "INSERT OR REPLACE INTO endgame_meta (key, value) VALUES (?, ?)",
                _endgame_meta_payload(),
            )
    _clear_dirty()

def save_game() -> None:
    conn = _get_conn()
    with conn:
        conn.executemany("INSERT OR REPLACE INTO zoo (animal, count) VALUES (?, ?)", zoo.items())
        conn.executemany("INSERT OR REPLACE INTO mastery (animal, lifetime) VALUES (?, ?)", lifetime_caught.items())
        conn.executemany(
            "INSERT OR REPLACE INTO variants (animal, shiny, corrupted, cosmic) VALUES (?, ?, ?, ?)",
            ((a, v["shiny"], v["corrupted"], v["cosmic"]) for a, v in variants.items()),
        )
        conn.execute("DELETE FROM awakened")
        conn.executemany("INSERT OR REPLACE INTO awakened (animal) VALUES (?)", ((a,) for a in awakened))
        conn.executemany(
            "INSERT OR REPLACE INTO levels (animal, level, xp) VALUES (?, ?, ?)",
            ((a, d["level"], d["xp"]) for a, d in animal_levels.items()),
        )
        conn.execute(
            "INSERT OR REPLACE INTO player (id, streak, slot1, slot2, slot3) VALUES (1, ?, ?, ?, ?)",
            (streak, team[0], team[1], team[2]),
        )
        conn.executemany(
            "INSERT OR REPLACE INTO gems_inv (gem_type, tier, count) VALUES (?, ?, ?)",
            (
                (gtype, tier, count)
                for gtype, tiers in gem_inventory.items()
                for tier, count in tiers.items()
            ),
        )
        conn.executemany(
            "INSERT OR REPLACE INTO gems_equipped (gem_type, equipped_tier, uses_left) VALUES (?, ?, ?)",
            (
                (gtype, eq["tier"], eq["uses"]) if eq else (gtype, None, 0)
                for gtype, eq in equipped_gems.items()
            ),
        )
        conn.execute(
            "INSERT OR REPLACE INTO stats (id, hunts, battles, wins, losses, max_streak) VALUES (1, ?, ?, ?, ?, ?)",
            (hunts, battles, wins, losses, max_streak),
        )
        conn.execute(
            "INSERT OR REPLACE INTO economy (id, coins, daily_streak, daily_last_date, cooldown_level, bosses_defeated) "
            "VALUES (1, ?, ?, ?, ?, ?)",
            (coins, daily_streak, daily_last_date, cooldown_level, bosses_defeated),
        )
        conn.executemany("INSERT OR REPLACE INTO settings (key, value) VALUES (?, ?)", settings.items())
        conn.executemany("INSERT OR REPLACE INTO weapons_inv (weapon_id, count) VALUES (?, ?)", weapons_inventory.items())
        conn.executemany("INSERT OR REPLACE INTO weapon_levels (weapon_id, level) VALUES (?, ?)", weapon_levels.items())
        conn.executemany(
            "INSERT OR REPLACE INTO weapons_equipped (slot, weapon_id) VALUES (?, ?)",
            ((idx, wid) for idx, wid in enumerate(equipped_weapons, 1)),
        )
        if daily_quests:
            conn.executemany(
                "INSERT OR REPLACE INTO quests "
                "(quest_date, slot, qtype, target, progress, reward_coins, reward_gem, claimed) "
                "VALUES (?, ?, ?, ?, ?, ?, ?, ?)",
                (
                    (
                        quests_date,
                        q["slot"],
                        q["qtype"],
                        q["target"],
                        q["progress"],
                        q["reward_coins"],
                        q["reward_gem"],
                        1 if q["claimed"] else 0,
                    )
                    for q in daily_quests
                ),
            )
        conn.executemany(
            "INSERT OR REPLACE INTO achievements (ach_id, unlocked_at) VALUES (?, ?)",
            unlocked_achievements.items(),
        )
        conn.executemany(
            "INSERT OR REPLACE INTO endgame_meta (key, value) VALUES (?, ?)",
            _endgame_meta_payload(),
        )
    _clear_dirty()

def _ensure_daily_quests() -> None:
    global daily_quests, quests_date, _dirty_quests
    today = date.today().isoformat()
    if quests_date == today and len(daily_quests) == 3:
        return

    conn = _get_conn()
    rows = conn.execute(
        "SELECT slot, qtype, target, progress, reward_coins, reward_gem, claimed "
        "FROM quests WHERE quest_date = ? ORDER BY slot",
        (today,),
    ).fetchall()
    if rows:
        quests_date = today
        daily_quests = [
            {
                "slot": r[0],
                "qtype": r[1],
                "target": r[2],
                "progress": r[3],
                "reward_coins": r[4],
                "reward_gem": r[5],
                "claimed": bool(r[6]),
            }
            for r in rows
        ]
        return

    chosen = random.sample(QUEST_POOL, 3)
    quests_date = today
    daily_quests = [
        {
            "slot": idx,
            "qtype": q[0],
            "target": q[1],
            "progress": 0,
            "reward_coins": q[2],
            "reward_gem": q[3],
            "claimed": False,
        }
        for idx, q in enumerate(chosen, 1)
    ]
    _dirty_quests = True

def load_game() -> None:
    global streak, team, hunts, battles, wins, losses, max_streak
    global coins, daily_streak, daily_last_date, cooldown_level, bulk_hunt_level, bulk_battle_level, bosses_defeated
    global ascensions, astral_shards, tower_floor, tower_best, tower_absolute_claimed
    global raid_state, raids_defeated, raid_attacks_used, raid_window_start

    conn = _get_conn()
    cur = conn.cursor()

    for animal, count in cur.execute("SELECT animal, count FROM zoo"):
        if animal in zoo:
            zoo[animal] = count

    has_mastery_rows = False
    for animal, lt in cur.execute("SELECT animal, lifetime FROM mastery"):
        has_mastery_rows = True
        if animal in lifetime_caught:
            lifetime_caught[animal] = max(lt, zoo.get(animal, 0))
    if not has_mastery_rows:
        for animal, cnt in zoo.items():
            lifetime_caught[animal] = cnt

    for animal, sh, co, cs in cur.execute("SELECT animal, shiny, corrupted, cosmic FROM variants"):
        if animal in variants:
            variants[animal]["shiny"] = sh
            variants[animal]["corrupted"] = co
            variants[animal]["cosmic"] = cs

    for (animal,) in cur.execute("SELECT animal FROM awakened"):
        if animal in animal_stats:
            awakened.add(animal)

    for animal, level, xp in cur.execute("SELECT animal, level, xp FROM levels"):
        if animal in animal_levels:
            data = animal_levels[animal]
            data["level"] = level
            data["xp"] = xp

    row = cur.execute("SELECT streak, slot1, slot2, slot3 FROM player WHERE id = 1").fetchone()
    if row:
        streak = row[0]
        team = [row[1], row[2], row[3]]

    for gtype, tier, count in cur.execute("SELECT gem_type, tier, count FROM gems_inv"):
        if gtype in gem_inventory and tier in gem_inventory[gtype]:
            gem_inventory[gtype][tier] = count

    for gtype, eq_tier, uses_left in cur.execute("SELECT gem_type, equipped_tier, uses_left FROM gems_equipped"):
        if gtype in equipped_gems:
            equipped_gems[gtype] = {"tier": eq_tier, "uses": uses_left} if eq_tier in gem_stats else None

    row = cur.execute("SELECT hunts, battles, wins, losses, max_streak FROM stats WHERE id = 1").fetchone()
    if row:
        hunts, battles, wins, losses, max_streak = row

    row = cur.execute(
        "SELECT coins, daily_streak, daily_last_date, cooldown_level, bosses_defeated "
        "FROM economy WHERE id = 1"
    ).fetchone()
    if row:
        coins, daily_streak, daily_last_date, cooldown_level, bosses_defeated = row

    for key, val in cur.execute("SELECT key, value FROM settings"):
        if key in _VALID_SETTINGS and val in _VALID_SETTINGS[key]:
            settings[key] = val

    for wid, count in cur.execute("SELECT weapon_id, count FROM weapons_inv"):
        if wid in weapons_inventory:
            weapons_inventory[wid] = count

    for wid, lvl in cur.execute("SELECT weapon_id, level FROM weapon_levels"):
        if wid in weapon_levels:
            weapon_levels[wid] = min(MAX_WEAPON_LEVEL, max(0, lvl))

    for slot, wid in cur.execute("SELECT slot, weapon_id FROM weapons_equipped"):
        if 1 <= slot <= 3 and (wid is None or wid in WEAPONS):
            equipped_weapons[slot - 1] = wid

    for ach_id, ts in cur.execute("SELECT ach_id, unlocked_at FROM achievements"):
        if ach_id in _ACH_MAP:
            unlocked_achievements[ach_id] = ts

    meta = dict(cur.execute("SELECT key, value FROM endgame_meta").fetchall())
    if meta:
        ascensions = int(meta.get("ascensions", 0))
        astral_shards = int(meta.get("astral_shards", 0))
        for k, v in json.loads(meta.get("ascension_perks", "{}")).items():
            if k in ascension_perks:
                ascension_perks[k] = int(v)
        for k, v in json.loads(meta.get("research_lab", "{}")).items():
            if k in research_lab:
                research_lab[k] = int(v)
        for k, v in json.loads(meta.get("shrine_points", "{}")).items():
            if k in shrine_points:
                shrine_points[k] = int(v)
        tower_floor = min(MAX_TOWER_FLOOR + 1, max(1, int(meta.get("tower_floor", 1))))
        tower_best = min(MAX_TOWER_FLOOR, max(0, int(meta.get("tower_best", 0))))
        tower_absolute_claimed = (
            meta.get("tower_absolute_claimed", "0") == "1"
            or any(weapons_inventory.get(w, 0) > 0 for w in ABSOLUTE_WEAPON_IDS)
            or any(w in ABSOLUTE_WEAPON_IDS for w in equipped_weapons if w)
        )
        raids_defeated = max(0, int(meta.get("raids_defeated", 0)))
        raid_attacks_used = max(0, int(meta.get("raid_attacks_used", 0)))
        raid_window_start = float(meta.get("raid_window_start", 0.0))
        bulk_hunt_level = min(MAX_BULK_HUNT_LEVEL, max(0, int(meta.get("bulk_hunt_level", 0))))
        bulk_battle_level = min(MAX_BULK_BATTLE_LEVEL, max(0, int(meta.get("bulk_battle_level", 0))))
        if "raid_state" in meta:
            loaded_raid = json.loads(meta["raid_state"])
            if loaded_raid.get("boss") in animal_stats:
                raid_state = loaded_raid
        if "active_mutators" in meta:
            active_mutators.clear()
            for m in json.loads(meta["active_mutators"]):
                if m in MUTATORS:
                    active_mutators.add(m)

    _clear_dirty()
    _ensure_daily_quests()
    if _dirty_quests:
        _save_dirty()

# Frame & Visual Helpers ########################################################
_ANSI_RE = re.compile(r"\033\[[0-9;]*m")
_eaw = unicodedata.east_asian_width

@lru_cache(maxsize=2048)
def _display_width(text: str) -> int:
    clean = _ANSI_RE.sub("", text) if "\033" in text else text
    if clean.isascii():
        return len(clean)
    return sum(2 if _eaw(c) in ("F", "W") else 1 for c in clean)

def render_frame(title: str, lines) -> str:
    title_w = _display_width(title)
    max_content_w = title_w + 4
    processed = []

    for line in lines:
        if line is None:
            continue
        s = str(line).lstrip()
        if s.startswith("〡"):
            s = s[2:] if s.startswith("〡 ") else s[1:]
        w = _display_width(s)
        if w > max_content_w:
            max_content_w = w
        processed.append((s, w))

    if not processed:
        processed.append(("", 0))

    eq_count = max(2, (max_content_w - title_w + 1) // 2)
    inner_width = title_w + 2 * eq_count

    border_l = f" {grey}〡{RESET} "
    border_r = f" {grey}〡{RESET}"
    out = [f" {grey}--{'=' * eq_count}{RESET} {title} {grey}{'=' * eq_count}--{RESET}"]
    for text, w in processed:
        out.append(f"{border_l}{text}{' ' * (inner_width - w)}{border_r}")
    out.append(f" {grey}--{'=' * (2 * eq_count + title_w + 2)}--{RESET}")
    return "\n".join(out)

def frame(title: str, lines) -> None:
    sys.stdout.write(render_frame(title, lines) + "\n")

def _hp_bar(hp10: int, max_hp10: int, width: int = 10) -> str:
    ratio = 0.0 if max_hp10 <= 0 else max(0.0, min(1.0, hp10 / max_hp10))
    filled = round(ratio * width)
    if hp10 > 0 and filled == 0:
        filled = 1
    colour = GREEN if ratio > 0.5 else (YELLOW if ratio > 0.25 else RED)
    return f"[{colour}{'█' * filled}{grey}{'░' * (width - filled)}{RESET}]"

def _format_animal_name(name: str) -> str:
    col = _ANIMAL_COLOUR[name]
    vkey, _ = get_variant_bonus(name)
    v_prefix = f"{VARIANTS[vkey]['color']}{VARIANTS[vkey]['symbol']}{RESET}" if vkey else ""
    awk_prefix = f"{YELLOW}★{RESET}" if name in awakened else ""
    return f"{awk_prefix}{v_prefix}{col}{name}{RESET}"

def _format_weapon_name(wid: str, lvl_override: int | None = None) -> str:
    w = WEAPONS[wid]
    lvl = weapon_levels.get(wid, 0) if lvl_override is None else lvl_override
    if w.get("absolute"):
        col = f"{MAGENTA}{BOLD}"
    elif w["relic"]:
        col = GOLD
    else:
        col = CYAN
    lvl_tag = f" +{lvl}" if lvl > 0 else ""
    return f"{col}{w['name']}{lvl_tag}{RESET}"

def _apply_gear_stat_mods(hp_val: float, str_val: float, mask: int, scale: float) -> tuple[float, float]:
    if mask & EFF_HP_BOOST:
        hp_val *= 1.0 + 0.25 * scale
    if mask & EFF_EVASION:
        hp_val *= 1.0 + 0.10 * scale
    if mask & EFF_STR_BOOST:
        str_val *= 1.0 + 0.20 * scale
    return hp_val, str_val

def _roll_enemy_gear(is_boss: bool, enemy_lvl: int) -> tuple[int, float, str]:
    if enemy_lvl < 0:
        return 0, 1.0, f"{grey}None{RESET}"
    relic_chance = 0.65 if is_boss else (0.20 if (enemy_lvl >= 25 or settings.get("difficulty") == "hard") else 0.10)
    wid = random.choice(RELIC_IDS) if random.random() < relic_chance else random.choice(BASE_WEAPON_IDS)
    e_w_lvl = min(MAX_WEAPON_LEVEL, max(0, enemy_lvl // 25))
    scale = 1.0 + 0.02 * e_w_lvl
    return _WEAPON_MASK[wid], scale, _format_weapon_name(wid, lvl_override=e_w_lvl)

def _add_coins(amount: int, track_quest: bool = True, notices: list[str] | None = None) -> None:
    global coins, _dirty_economy
    if amount <= 0:
        return
    coins += amount
    _dirty_economy = True
    if track_quest:
        _progress_quest("earn_coins", amount, notices=notices)

def _grant_gem_spec(spec: str | None) -> str:
    if not spec:
        return ""
    gtype, tier = spec.split(":", 1)
    gem_inventory[gtype][tier] += 1
    _dirty_gems_inv.add((gtype, tier))
    colour = rarity_colours.get(tier, "")
    return f" + 1 {colour}{tier} {gtype}{RESET} gem"

def _progress_quest(qtype: str, amount: int = 1, notices: list[str] | None = None) -> None:
    global _dirty_quests
    if amount <= 0:
        return
    _ensure_daily_quests()
    for q in daily_quests:
        if q["qtype"] == qtype and not q["claimed"]:
            q["progress"] = min(q["target"], q["progress"] + amount)
            _dirty_quests = True
            if q["progress"] >= q["target"]:
                q["claimed"] = True
                _add_coins(q["reward_coins"], track_quest=False)
                gem_str = _grant_gem_spec(q["reward_gem"])
                label = _QUEST_LABELS.get((qtype, q["target"]), f"{qtype} ({q['target']:,})")
                msg = (
                    f"{GREEN}✓ Quest Complete:{RESET} {label} "
                    f"→ +{YELLOW}{q['reward_coins']:,} coins{RESET}{gem_str}!"
                )
                if notices is not None:
                    notices.append(msg)
                else:
                    print(msg)

def _check_achievements(notices: list[str] | None = None) -> None:
    checks = {
        "first_hunt":        hunts >= 1,
        "hunter_100":        hunts >= 100,
        "hunter_1k":         hunts >= 1_000,
        "hunter_10k":        hunts >= 10_000,
        "hunter_100k":       hunts >= 100_000,
        "hunter_1m":         hunts >= 1_000_000,
        "first_win":         wins >= 1,
        "warrior_25":        wins >= 25,
        "warrior_250":       wins >= 250,
        "warrior_2500":      wins >= 2_500,
        "warrior_25k":       wins >= 25_000,
        "streak_10":         max_streak >= 10,
        "streak_20":         max_streak >= 20,
        "boss_slayer":       bosses_defeated >= 1,
        "complete_common":   all(zoo[a] > 0 for a in animals_by_rarity["common"]),
        "complete_uncommon": all(zoo[a] > 0 for a in animals_by_rarity["uncommon"]),
        "complete_rare":     all(zoo[a] > 0 for a in animals_by_rarity["rare"]),
        "zoo_half":          sum(1 for a in all_animals if zoo[a] > 0) >= 20,
        "rich_10k":          coins >= 10000,
        "first_ascend":      ascensions >= 1,
        "first_awaken":      len(awakened) >= 1,
        "tower_100":         tower_best >= 100,
        "raid_slayer":       raids_defeated >= 1,
    }
    now = datetime.now().strftime("%Y-%m-%d %H:%M")
    for ach_id, title, _desc, reward_coins, reward_gem in ACHIEVEMENTS:
        if ach_id not in unlocked_achievements and checks[ach_id]:
            unlocked_achievements[ach_id] = now
            _dirty_achievements.add(ach_id)
            _add_coins(reward_coins, track_quest=False)
            gem_str = _grant_gem_spec(reward_gem)
            msg = (
                f"{YELLOW}★ Achievement Unlocked:{RESET} {BOLD}{title}{RESET} "
                f"→ +{YELLOW}{reward_coins:,} coins{RESET}{gem_str}!"
            )
            if notices is not None:
                notices.append(msg)
            else:
                print(msg)

def _try_auto_equip(gtype: str, lines: list[str]) -> None:
    global _dirty_gems_eq
    if settings.get("auto_equip") != "on":
        return
    inv = gem_inventory[gtype]
    for tier in GEM_TIERS:
        if inv[tier] > 0:
            inv[tier] -= 1
            max_u = gem_stats[tier]["uses"]
            equipped_gems[gtype] = {"tier": tier, "uses": max_u}
            _dirty_gems_inv.add((gtype, tier))
            _dirty_gems_eq = True
            colour = rarity_colours.get(tier, "")
            lines.append(f"Auto-equipped {colour}{tier} {gtype}{RESET} gem ({max_u}/{max_u} uses)!")
            return

def _apply_auto_fuse() -> int:
    cap = settings.get("auto_fuse", "off")
    if cap == "off" or cap not in _AUTO_FUSE_ORDER:
        return 0
    max_idx = _AUTO_FUSE_ORDER.index(cap)
    total_fusions = 0
    for gtype in GEM_TYPES:
        inv = gem_inventory[gtype]
        for idx in range(max_idx + 1):
            tier = GEM_TIERS[idx]
            next_tier = GEM_TIERS[idx + 1]
            cnt = inv[tier]
            if cnt >= 3:
                fusions = cnt // 3
                inv[tier] = cnt - fusions * 3
                inv[next_tier] += fusions
                _dirty_gems_inv.add((gtype, tier))
                _dirty_gems_inv.add((gtype, next_tier))
                total_fusions += fusions
    return total_fusions

def _apply_auto_sell_for_counts(counts: dict[str, int], notices: list[str] | None = None) -> tuple[int, int]:
    cap = settings.get("auto_sell", "off")
    if cap == "off" or cap not in _AUTO_SELL_ORDER:
        return 0, 0
    allowed = set(_AUTO_SELL_ORDER[: _AUTO_SELL_ORDER.index(cap) + 1])
    sold = 0
    earned = 0
    for animal, c in counts.items():
        if c <= 0:
            continue
        rarity = _ANIMAL_RARITY[animal]
        if rarity not in allowed:
            continue
        sellable = min(c, max(0, zoo[animal] - 1))
        if sellable > 0:
            zoo[animal] -= sellable
            _dirty_zoo.add(animal)
            sold += sellable
            earned += sellable * SELL_VALUES[rarity]
    if earned > 0:
        wealth_mult = 1.0 + ascension_perks.get("wealth", 0) * 0.10
        earned = round(earned * wealth_mult)
        _add_coins(earned, notices=notices)
    return sold, earned

def _add_animal_xp(name: str, xp_gained: int) -> tuple[int, int, int, int]:
    data = animal_levels[name]
    old_lvl = lvl = data["level"]
    xp = data["xp"] + xp_gained
    req_xp = (lvl + 1) * (lvl + 1) * 100
    while xp >= req_xp:
        xp -= req_xp
        lvl += 1
        req_xp = (lvl + 1) * (lvl + 1) * 100
    data["level"] = lvl
    data["xp"] = xp
    _dirty_levels.add(name)
    return old_lvl, lvl, xp, req_xp

# YXQH & ULTRA-FAST BULK HUNT ###################################################
def _calc_hunt_catch_count() -> tuple[int, float]:
    diamond_eq = equipped_gems["diamond"]
    base = gem_stats[diamond_eq["tier"]]["animals"] if diamond_eq else 1
    asc_extra = ascension_perks.get("extra_catch", 0)
    shrine_lv = get_shrine_level("diamond")
    shrine_whole = shrine_lv // 4
    shrine_frac = (shrine_lv % 4) * 0.25
    return base + asc_extra + shrine_whole, shrine_frac

def yxqh(ignore_cooldown: bool = False, save: bool = True) -> None:
    global last_hunt_time, hunts, _dirty_gems_eq, _dirty_stats
    current_time = time.monotonic()
    eff_cd = get_effective_cooldown()
    if not ignore_cooldown:
        elapsed = current_time - last_hunt_time
        if elapsed < eff_cd:
            remaining = round(eff_cd - elapsed, 1)
            print(f"Please wait {remaining}s before hunting again!")
            return
    last_hunt_time = current_time

    base_catch, frac_extra = _calc_hunt_catch_count()
    catch_count = base_catch + (1 if (frac_extra > 0 and random.random() < frac_extra) else 0)
    luck_key = max(1, round(get_total_luck_mult() * 10_000))
    cum_w, _ = _get_hunt_probs(luck_key)

    caught = random.choices(all_animals, cum_weights=cum_w, k=catch_count)
    lines = []
    rare_plus_caught = 0
    epic_plus_caught = 0
    counts_this_hunt: Counter[str] = Counter()
    rand = random.random

    for animal in caught:
        zoo[animal] += 1
        lifetime_caught[animal] += 1
        counts_this_hunt[animal] += 1
        _dirty_zoo.add(animal)
        _dirty_mastery.add(animal)
        if animal in _RARE_PLUS:
            rare_plus_caught += 1
        if animal in _EPIC_PLUS:
            epic_plus_caught += 1

        v_tag = ""
        for vkey in VARIANT_ORDER:
            if rand() < VARIANTS[vkey]["chance"]:
                variants[animal][vkey] += 1
                _dirty_variants.add(animal)
                vd = VARIANTS[vkey]
                v_tag = f" {vd['color']}{BOLD}[{vd['symbol']} {vd['label'].upper()}!]{RESET}"
                break
        lines.append(_ANIMAL_HUNT_MSG[animal] + v_tag)

    sold_cnt, sold_coins = _apply_auto_sell_for_counts(counts_this_hunt, notices=lines)
    if sold_cnt > 0:
        lines.append(f"{grey}Auto-sold {sold_cnt} duplicate(s) for +{YELLOW}{sold_coins:,} coins{RESET}")

    active_display = []
    for gtype in ("diamond", "heart"):
        eq = equipped_gems[gtype]
        if eq is not None:
            if not semi_admin:
                eq["uses"] -= 1
                _dirty_gems_eq = True
            tier = eq["tier"]
            uses = eq["uses"]
            if uses <= 0:
                colour = rarity_colours.get(tier, "")
                lines.append(f"Your {colour}{tier} {gtype}{RESET} gem broke!")
                equipped_gems[gtype] = None
                _dirty_gems_eq = True
                _try_auto_equip(gtype, lines)
                eq = equipped_gems[gtype]
                if eq is not None:
                    active_display.append(f"{_GEM_LABEL[gtype][eq['tier']]} ({eq['uses']} uses left)")
            else:
                active_display.append(f"{_GEM_LABEL[gtype][tier]} ({uses} uses left)")

    lines.append(f"Active gems: {' | '.join(active_display) if active_display else 'None'}")

    hunts += 1
    _dirty_stats = True
    _progress_quest("hunt", 1, notices=lines)
    if rare_plus_caught:
        _progress_quest("catch_rare_plus", rare_plus_caught, notices=lines)
    if epic_plus_caught:
        _progress_quest("catch_epic_plus", epic_plus_caught, notices=lines)
    _check_achievements(notices=lines)

    sys.stdout.write("\n".join(lines) + "\n")
    if save:
        _save_dirty()

def _player_multi_hunt(count: int) -> None:
    if count <= 1:
        yxqh(ignore_cooldown=admin)
        return
    max_bulk = get_max_bulk_hunt()
    if not admin:
        if max_bulk <= 1:
            print("Bulk hunting is locked! Buy 'Bulk Hunt' in 'yxq shop' (Lv.1 = 10 hunts, max 100).")
            return
        if count > max_bulk:
            print(f"Your Bulk Hunt limit is {max_bulk:,} (Lv.{bulk_hunt_level}/{MAX_BULK_HUNT_LEVEL}). Upgrade in 'yxq shop' (max 100)!")
            return
        eff_cd = min(10.0, get_effective_cooldown() * min(5.0, 1.0 + count * 0.01))
        elapsed = time.monotonic() - last_hunt_time
        if elapsed < eff_cd:
            print(f"Please wait {round(eff_cd - elapsed, 1)}s before multi-hunting again!")
            return
    _bulk_hunt(count)


def _bulk_hunt(count: int) -> None:
    global last_hunt_time, hunts, _dirty_stats, _dirty_gems_eq
    if count <= 0:
        return

    t0 = time.perf_counter()
    notices: list[str] = []
    total_counts: Counter[str] = Counter()
    total_caught = 0
    remaining = count

    while remaining > 0:
        chunk = remaining
        if not semi_admin:
            for gtype in ("diamond", "heart"):
                eq = equipped_gems[gtype]
                if eq is not None:
                    if eq["uses"] <= 0:
                        tier = eq["tier"]
                        notices.append(f"Your {rarity_colours.get(tier, '')}{tier} {gtype}{RESET} gem broke!")
                        equipped_gems[gtype] = None
                        _dirty_gems_eq = True
                        _try_auto_equip(gtype, notices)
                        eq = equipped_gems[gtype]
                    if eq is not None:
                        chunk = min(chunk, eq["uses"])

        base_catch, frac_extra = _calc_hunt_catch_count()
        extra_catches = 0
        if frac_extra > 0.0:
            extra_catches = (
                int(_NP_RNG.binomial(chunk, frac_extra))
                if _HAS_NUMPY
                else _sample_binomial_fallback(chunk, frac_extra)
            )
        chunk_caught = chunk * base_catch + extra_catches
        total_caught += chunk_caught

        luck_key = max(1, round(get_total_luck_mult() * 10_000))
        _, probs = _get_hunt_probs(luck_key)

        if _HAS_NUMPY:
            draws = _NP_RNG.multinomial(chunk_caught, probs)
            for animal, c_val in zip(all_animals, draws.tolist()):
                if c_val > 0:
                    total_counts[animal] += c_val
        else:
            rem = chunk_caught
            rem_p = 1.0
            for idx, animal in enumerate(all_animals):
                if rem <= 0:
                    break
                if idx == len(all_animals) - 1:
                    c_val = rem
                else:
                    p_cond = min(1.0, probs[idx] / rem_p) if rem_p > 0 else 0.0
                    c_val = _sample_binomial_fallback(rem, p_cond)
                    rem -= c_val
                    rem_p -= probs[idx]
                if c_val > 0:
                    total_counts[animal] += c_val

        if not semi_admin:
            for gtype in ("diamond", "heart"):
                eq = equipped_gems[gtype]
                if eq is not None:
                    eq["uses"] -= chunk
                    _dirty_gems_eq = True
                    if eq["uses"] <= 0:
                        tier = eq["tier"]
                        notices.append(f"Your {rarity_colours.get(tier, '')}{tier} {gtype}{RESET} gem broke!")
                        equipped_gems[gtype] = None
                        _try_auto_equip(gtype, notices)

        remaining -= chunk

    rare_plus_caught = 0
    epic_plus_caught = 0
    variant_totals = {"shiny": 0, "corrupted": 0, "cosmic": 0}
    for animal, c in total_counts.items():
        zoo[animal] += c
        lifetime_caught[animal] += c
        _dirty_zoo.add(animal)
        _dirty_mastery.add(animal)
        if animal in _RARE_PLUS:
            rare_plus_caught += c
        if animal in _EPIC_PLUS:
            epic_plus_caught += c

        for vkey in VARIANT_ORDER:
            p_v = VARIANTS[vkey]["chance"]
            hits = (
                int(_NP_RNG.binomial(c, p_v))
                if _HAS_NUMPY
                else _sample_binomial_fallback(c, p_v)
            )
            if hits > 0:
                variants[animal][vkey] += hits
                variant_totals[vkey] += hits
                _dirty_variants.add(animal)

    sold_cnt, sold_coins = _apply_auto_sell_for_counts(total_counts, notices=notices)

    hunts += count
    last_hunt_time = time.monotonic()
    _dirty_stats = True

    _progress_quest("hunt", count, notices=notices)
    if rare_plus_caught:
        _progress_quest("catch_rare_plus", rare_plus_caught, notices=notices)
    if epic_plus_caught:
        _progress_quest("catch_epic_plus", epic_plus_caught, notices=notices)
    _check_achievements(notices=notices)
    _save_dirty()

    elapsed = time.perf_counter() - t0
    gained_points = 0
    lines = [
        f"Hunts: {count:,}  |  Caught: {total_caught:,}  |  Time: {elapsed:.4f}s",
        f"{grey}────────────────────────────────────────{RESET}",
    ]
    for rarity, animal_list in animals_by_rarity.items():
        r_total = sum(total_counts.get(a, 0) for a in animal_list)
        if r_total > 0:
            col = rarity_colours.get(rarity, "")
            for a in animal_list:
                ac = total_counts.get(a, 0)
                if ac > 0:
                    _, _, _, zp_m = get_mastery_info(a)
                    gained_points += round(ac * zoo_points.get(rarity, 0) * zp_m)
            lines.append(f"{col}{rarity.capitalize():<10}{RESET}: +{r_total:,}")

    v_parts = [
        f"{VARIANTS[vk]['color']}{VARIANTS[vk]['symbol']} {variant_totals[vk]:,} {VARIANTS[vk]['label']}{RESET}"
        for vk in VARIANT_ORDER
        if variant_totals[vk] > 0
    ]
    if v_parts:
        lines.append(f"Variants:   {' | '.join(v_parts)}")
    if sold_cnt > 0:
        lines.append(f"Auto-sold:  {sold_cnt:,} dups → +{YELLOW}{sold_coins:,} coins{RESET}")

    active_parts = [
        f"{_GEM_LABEL[gt][equipped_gems[gt]['tier']]} ({equipped_gems[gt]['uses']} uses)"
        for gt in ("diamond", "heart")
        if equipped_gems[gt] is not None
    ]
    lines.append(f"{grey}────────────────────────────────────────{RESET}")
    lines.append(f"Zoo points gained: +{gained_points:,}")
    lines.append(f"Active gems: {' | '.join(active_parts) if active_parts else 'None'}")

    frame(f"Bulk Hunt ({count:,})", lines)
    if notices:
        sys.stdout.write("\n".join(notices) + "\n")

# YXQZ & VARIANTS / MASTERY #####################################################
def yxqz(rarity_filter: str = "") -> None:
    tokens = rarity_filter.strip().lower().split()
    all_time = False
    if tokens and tokens[0] in ("d", "alltime", "lifetime"):
        all_time = True
        tokens = tokens[1:]

    rf = tokens[0] if tokens else ""
    if rf == "variants":
        yxqvariants()
        return

    if rf:
        if rf not in animals_by_rarity:
            print(f"Unknown rarity '{rf}'. Options: {', '.join(options)}, d, variants")
            return
        rarities_to_show = (rf,)
    else:
        rarities_to_show = tuple(animals_by_rarity.keys())

    source_counts = lifetime_caught if all_time else zoo
    lines = []
    for rarity in rarities_to_show:
        animal_list = animals_by_rarity[rarity]
        caught = [animal for animal in animal_list if source_counts[animal] > 0]
        if caught:
            lines.append(_RARITY_HEADER[rarity])
            for animal in caught:
                count = source_counts[animal]
                m_name, m_col, _, _ = get_mastery_info(animal)
                vkey, _ = get_variant_bonus(animal)
                v_tag = f" {VARIANTS[vkey]['color']}{VARIANTS[vkey]['symbol']}{RESET}" if vkey else ""
                m_tag = f" {m_col}[{m_name[0]}]{RESET}" if m_name != "None" else ""
                awk_tag = f" {YELLOW}★{RESET}" if animal in awakened else ""
                lines.append(f"{_ZOO_PREFIX[animal]}{count:,}{RESET}{awk_tag}{v_tag}{m_tag}")
        elif rf:
            lines.append(f"{grey}No {rarity} animals caught yet.{RESET}")

    total_zoo_points = _calc_total_zoo_points(rarities_to_show)
    lines.append(f"{grey}────────────────────────{RESET}")
    lines.append(f"❍ Zoo points: {total_zoo_points:,} ❍")

    title_prefix = "YxqZ (All-Time)" if all_time else "YxqZ"
    if rf:
        pool = animals_by_rarity[rf]
        found = sum(1 for a in pool if source_counts[a] > 0)
        lines.append(f"Discovered ({rf.capitalize()}): {found}/{len(pool)}")
        frame(f"{title_prefix} - {rf.capitalize()}", lines)
    else:
        discovered = sum(1 for a in all_animals if source_counts[a] > 0)
        pct = round(discovered * 100 / len(all_animals), 1)
        tip = "All-time catches" if all_time else "Tip: 'yxqz d' (all-time) | 'yxqz variants'"
        lines.append(f"Discovered: {discovered}/{len(all_animals)} ({pct}%)  |  {tip}")
        frame(title_prefix, lines)

def yxqvariants() -> None:
    sh_found = sum(1 for a in all_animals if variants[a]["shiny"] > 0)
    co_found = sum(1 for a in all_animals if variants[a]["corrupted"] > 0)
    cs_found = sum(1 for a in all_animals if variants[a]["cosmic"] > 0)
    lines = [
        f"{YELLOW}✦ Shiny (+15% stats){RESET}:     {sh_found}/{len(all_animals)} species ({sum(variants[a]['shiny'] for a in all_animals):,} total)",
        f"{MAGENTA}☣ Corrupted (+30% stats){RESET}: {co_found}/{len(all_animals)} species ({sum(variants[a]['corrupted'] for a in all_animals):,} total)",
        f"{CYAN}✧ Cosmic (+50% stats){RESET}:    {cs_found}/{len(all_animals)} species ({sum(variants[a]['cosmic'] for a in all_animals):,} total)",
        f"{grey}────────────────────────────────────────────────{RESET}",
    ]
    any_shown = False
    for a in all_animals:
        v = variants[a]
        if v["shiny"] or v["corrupted"] or v["cosmic"]:
            any_shown = True
            parts = []
            if v["shiny"]:
                parts.append(f"{YELLOW}✦{v['shiny']:,}{RESET}")
            if v["corrupted"]:
                parts.append(f"{MAGENTA}☣{v['corrupted']:,}{RESET}")
            if v["cosmic"]:
                parts.append(f"{CYAN}✧{v['cosmic']:,}{RESET}")
            lines.append(f"  {_ANIMAL_COLOUR[a]}{a:<10}{RESET} : {'  '.join(parts)}")
    if not any_shown:
        lines.append(f"  {grey}No mutated variants discovered yet — keep hunting!{RESET}")
    frame("Variant Zoo", lines)

def yxqmastery() -> None:
    counts = Counter()
    for a in all_animals:
        m_name, _, _, _ = get_mastery_info(a)
        counts[m_name] += 1
    lines = [
        "Mastery Ranks (based on lifetime caught — kept on Ascend!):",
        f"  Bronze (1,000):        +5% stats | 1.25x Zoo Pts — {counts['Bronze']} species",
        f"  Silver (100,000):     +15% stats | 1.50x Zoo Pts — {counts['Silver']} species",
        f"  Gold (1,000,000):     +30% stats | 2.00x Zoo Pts — {counts['Gold']} species",
        f"  Celestial (5,000,000):+50% stats | 3.00x Zoo Pts — {counts['Celestial']} species",
        f"{grey}────────────────────────────────────────────────────{RESET}",
        "Top 10 Species by Lifetime Caught:",
    ]
    top10 = sorted(all_animals, key=lambda a: lifetime_caught[a], reverse=True)[:10]
    for a in top10:
        lt = lifetime_caught[a]
        if lt <= 0:
            continue
        m_name, m_col, _, _ = get_mastery_info(a)
        lines.append(f"  {_ANIMAL_COLOUR[a]}{a:<10}{RESET} : {lt:>12,}  [{m_col}{m_name}{RESET}]")
    frame("Animal Mastery", lines)

# YXQD ##########################################################################
def yxqd(query: str) -> None:
    q_low = query.strip().lower()

    if q_low in _ROLE_LOWER:
        role_name = _ROLE_LOWER[q_low]
        passive, skill = ROLE_INFO[role_name]
        lines = [
            f"Role:    {BOLD}{role_name}{RESET}",
            f"Passive: {passive}",
            f"Skill:   {skill}",
            f"{grey}────────────────────────────────────────{RESET}",
        ]
        for rarity, animal_list in animals_by_rarity.items():
            for animal in animal_list:
                if animal_stats[animal]["role"] != role_name:
                    continue
                if rarity == "cheats" and zoo[animal] == 0 and not admin:
                    continue
                base = animal_stats[animal]
                colour = _ANIMAL_COLOUR[animal]
                owned = f"{GREEN}✓{RESET}" if zoo[animal] > 0 else f"{grey}✗{RESET}"
                lines.append(
                    f"{owned} {colour}{animal:<10}{RESET} ({rarity.capitalize():<9}) "
                    f"HP: {round(base['health'], 1):<6} STR: {round(base['strength'], 1)}"
                )
        frame(f"YxqD - {role_name}", lines)
        return

    target_animal = _ANIMAL_LOWER.get(q_low)
    if not target_animal:
        print(f"'{query}' couldn't be found... (try an animal name or role: {', '.join(ROLE_INFO)})")
        return

    rarity_found = _ANIMAL_RARITY[target_animal]
    base = animal_stats[target_animal]
    lvl_data = animal_levels[target_animal]
    lvl = lvl_data["level"]
    xp = lvl_data["xp"]
    req_xp = (lvl + 1) * (lvl + 1) * 100
    stats = get_animal_stats(target_animal)
    dup_pct = round(get_dup_bonus(target_animal) * 100, 1)
    colour = _ANIMAL_COLOUR[target_animal]
    role = base["role"]
    passive, skill = ROLE_INFO[role]
    m_name, m_col, m_bonus, zp_m = get_mastery_info(target_animal)
    vkey, v_mult = get_variant_bonus(target_animal)
    v_str = (
        f"{VARIANTS[vkey]['color']}{VARIANTS[vkey]['symbol']} {VARIANTS[vkey]['label']} (+{round((v_mult - 1) * 100)}%){RESET}"
        if vkey
        else "None"
    )
    awk_str = f"{YELLOW}★ AWAKENED{RESET} ({_AWAKENED_ROLE_BONUS[role]})" if target_animal in awakened else "No"

    lines = (
        _format_animal_name(target_animal),
        f"Rarity:      {colour}{rarity_found.capitalize()}{RESET}",
        f"Owned:       {zoo[target_animal]:,} (+{dup_pct}% duplicate stat bonus)",
        f"Mastery:     {m_col}{m_name}{RESET} ({lifetime_caught[target_animal]:,} lifetime | +{round(m_bonus * 100)}% stats, {zp_m}x ZP)",
        f"Variant:     {v_str}",
        f"Awakened:    {awk_str}",
        f"Level:       {lvl:,} ({xp:,}/{req_xp:,} XP)",
        f"Base Health: {round(base['health'], 1)} ～ Current Health: {stats['health']:,}",
        f"Strength:    {round(base['strength'], 1)} ～ Current Strength: {stats['strength']:,}",
        f"Role:        {role}",
        f"Passive:     {passive}",
        f"Skill:       {skill}",
        f"Sell / Sac:  {SELL_VALUES[rarity_found]:,} coins / {SACRIFICE_XP[rarity_found]:,} XP",
    )
    frame("YxqD", lines)

# YXQTM #########################################################################
def yxqtm(args: str = "") -> None:
    global team, _dirty_player
    args = args.strip()
    if not args:
        lines = []
        for t, animal in enumerate(team, 1):
            w_id = equipped_weapons[t - 1]
            w_name = _format_weapon_name(w_id) if w_id else "[ None ]"
            if animal:
                stats = get_animal_stats(animal)
                lvl = stats["level"]
                xp = animal_levels[animal]["xp"]
                req_xp = (lvl + 1) * (lvl + 1) * 100
                role = animal_stats[animal]["role"]
                lines.append(f"Slot {t}: {_format_animal_name(animal)} [{role}]")
                lines.append(f"⟹ LVL:  {lvl:,} ({xp:,}/{req_xp:,} XP)")
                lines.append(f"⟹ HP:   {stats['health']:,}  STR: {stats['strength']:,}")
                lines.append(f"⟹ Gear: {w_name}")
            else:
                lines.append(f"Slot {t}: [ Empty ]  Gear: {w_name}")
            lines.append("")
        if lines and lines[-1] == "":
            lines.pop()
        lines.append("────────────────────────")
        mut_txt = f"  |  Mutators: {len(active_mutators)}" if active_mutators else ""
        lines.append(f"Streak: {streak}  |  Difficulty: {settings['difficulty'].capitalize()}{mut_txt}")

        sys.stdout.write(
            render_frame("YxqTm", lines)
            + "\nUse: 'yxqtm <1-3> <animal>' | 'yxqtm <1-3> clear' | 'yxqtm auto' | 'yxqtm clear'\n"
        )
        return

    low = args.lower()
    if low == "clear":
        team = [None, None, None]
        _dirty_player = True
        _save_dirty()
        print("Your team has been cleared")
        return

    if low == "auto":
        owned = [a for a, c in zoo.items() if c > 0]
        if not owned:
            print("You haven't caught any animals yet!")
            return

        def _score(name: str) -> float:
            st = get_animal_stats(name)
            return st["health"] + st["strength"] * 4.5

        top = sorted(owned, key=_score, reverse=True)[:3]
        for idx, name in enumerate(top):
            if animal_stats[name]["role"] in ("Tank", "Defender") and idx != 0:
                top[0], top[idx] = top[idx], top[0]
                break
        team = [top[0] if len(top) > 0 else None, top[1] if len(top) > 1 else None, top[2] if len(top) > 2 else None]
        _dirty_player = True
        _save_dirty()
        picked = ", ".join(_format_animal_name(a) for a in top)
        print(f"Auto-filled team with your strongest animals: {picked}")
        return

    parts = args.split(maxsplit=1)
    if not parts[0].isdigit() or int(parts[0]) not in (1, 2, 3):
        print("Invalid slot, choose 1, 2 or 3 (e.g. 'yxqtm 1 bee', 'yxqtm auto')")
        return
    slot_idx = int(parts[0]) - 1

    if len(parts) < 2:
        print("Enter an animal (e.g. 'yxqtm 1 bee') or 'clear'")
        return

    animal_input = parts[1].strip()
    if animal_input.lower() == "clear":
        removed = team[slot_idx]
        team[slot_idx] = None
        if removed:
            _dirty_player = True
            _save_dirty()
            print(f"Slot {slot_idx + 1} ({removed}) is cleared")
        else:
            print(f"Slot {slot_idx + 1} was already empty")
        return

    target_animal = _ANIMAL_LOWER.get(animal_input.lower())
    if not target_animal:
        print(f"{animal_input} does not exist...")
        return

    if zoo[target_animal] <= 0:
        print(f"You haven't caught a {target_animal}")
        return

    if target_animal in team:
        existing_slot = team.index(target_animal)
        if existing_slot != slot_idx:
            print(f"{target_animal} has already occupied slot {existing_slot + 1}...")
            return

    team[slot_idx] = target_animal
    _dirty_player = True
    _save_dirty()
    print(f"{_format_animal_name(target_animal)} has been added to slot {slot_idx + 1}")

# SHARED HIGH-SPEED COMBAT KERNEL ###############################################
def _build_player_units(active_player_team: list[tuple[int, str]]) -> list[list]:
    units = []
    for slot_nr, name in active_player_team:
        st = get_animal_stats(name, include_dup_bonus=True, for_player=True)
        w_id = equipped_weapons[slot_nr - 1]
        mask = _WEAPON_MASK[w_id] if w_id else 0
        scale = get_weapon_scale(w_id)
        hp_val = st["health"]
        str_val = st["strength"]
        if mask & EFF_HP_BOOST:
            hp_val *= 1.0 + 0.25 * scale
        if mask & EFF_EVASION:
            hp_val *= 1.0 + 0.10 * scale
        if mask & EFF_STR_BOOST:
            str_val *= 1.0 + 0.20 * scale
        hp10 = max(1, round(hp_val * 10))
        str10 = max(1, round(str_val * 10))
        w_disp = _format_weapon_name(w_id) if w_id else f"{grey}None{RESET}"
        units.append([
            slot_nr, name, st["level"], hp10, hp10, str10,
            animal_stats[name]["role"], _ANIMAL_COLOUR[name],
            mask, 0, scale, name in awakened, w_disp,
        ])
    return units

def _pick_target_index(defenders: list[list], rand) -> int:
    n = len(defenders)
    if n == 1:
        return 0
    if n == 2:
        w0 = 0.66 * (2.5 if defenders[0][6] == "Tank" else 1.0)
        w1 = 0.34 * (2.5 if defenders[1][6] == "Tank" else 1.0)
        return 0 if rand() * (w0 + w1) < w0 else 1
    w0 = 0.50 * (2.5 if defenders[0][6] == "Tank" else 1.0)
    w1 = 0.25 * (2.5 if defenders[1][6] == "Tank" else 1.0)
    w2 = 0.25 * (2.5 if defenders[2][6] == "Tank" else 1.0)
    r = rand() * (w0 + w1 + w2)
    return 0 if r < w0 else (1 if r < w0 + w1 else 2)

def _run_combat(
    pteam: list[list],
    eteam: list[list],
    *,
    is_instant: bool,
    delay: float,
    is_boss: bool,
    no_heal: bool = False,
    no_speed_cap: bool = False,
    sd_start: int = 50,
    enemy_thorns_pct: float = 0.0,
    enemy_dr_mult: float = 1.0,
    max_rounds: int = 0,
    p_crit_lab: float | None = None,
    e_crit_lab: float = 0.0,
    p_label: str = "Your",
    e_label: str = "Enemy",
    p_team_title: str = "Your team",
    e_team_title: str | None = None,
) -> tuple[bool, int, int]:

    rand = random.random
    p_alive = [a for a in pteam if a[3] > 0]
    e_alive = [a for a in eteam if a[3] > 0]
    round_nr = 1
    p_attacker_idx = 0
    e_attacker_idx = 0
    total_p_dmg10 = 0

    lab_crit_p = research_lab.get("crit_dmg", 0) * 0.05 if p_crit_lab is None else p_crit_lab
    lab_crit_e = e_crit_lab
    p_min_ch = 0.10 if no_speed_cap else 0.25
    p_max_ch = 0.90 if no_speed_cap else 0.75

    while p_alive and e_alive:
        if max_rounds and round_nr > max_rounds:
            break

        p_spd = sum(1 for a in p_alive if a[6] == "Speedster")
        e_spd = sum(1 for a in e_alive if a[6] == "Speedster")
        p_chance = 0.50 + 0.10 * (p_spd - e_spd)
        if p_chance > p_max_ch:
            p_chance = p_max_ch
        elif p_chance < p_min_ch:
            p_chance = p_min_ch

        if rand() < p_chance:
            attacker = p_alive[p_attacker_idx % len(p_alive)]
            p_attacker_idx += 1
            ally_alive = p_alive
            defenders = e_alive
            is_player = True
        else:
            attacker = e_alive[e_attacker_idx % len(e_alive)]
            e_attacker_idx += 1
            ally_alive = e_alive
            defenders = p_alive
            is_player = False

        attacker[9] += 1
        role = attacker[6]
        a_mask = attacker[8]
        a_scale = attacker[10]
        a_awk = attacker[11]
        is_skill = (attacker[9] % 3) == 0
        sd_mult = 1.0 if round_nr <= sd_start else 1.0 + (round_nr - sd_start) * 0.05

        hits = 2 if (is_skill and role == "Speedster") else 1
        skill_mult = 1.0
        skill_label = ""
        if is_skill:
            if role == "Attacker":
                skill_mult, skill_label = (2.00 if a_awk else 1.60), " [Power Strike]"
            elif role == "Balanced":
                skill_mult, skill_label = (1.50 if a_awk else 1.25), " [Harmony]"
            elif role == "Tank":
                skill_mult, skill_label = (1.45 if a_awk else 1.20), " [Fortify Bash]"
            elif role == "Defender":
                skill_mult, skill_label = (1.65 if a_awk else 1.35), " [Shield Slam]"
            elif role == "Speedster":
                skill_mult, skill_label = (1.00 if a_awk else 0.80), " [Double Strike]"

        action_logs: list[str] = [] if not is_instant else None
        a_side = p_label if is_player else e_label
        d_side = e_label if is_player else p_label

        for _hit in range(hits):
            if not defenders or attacker[3] <= 0:
                break
            t_idx = _pick_target_index(defenders, rand)
            target = defenders[t_idx]
            t_mask = target[8]
            t_scale = target[10]
            t_awk = target[11]

            # Dodge check (Speedster + Awakened Speedster + Wind Cloak/Storm Tempest)
            dodge = 0.0
            if target[6] == "Speedster":
                dodge += 0.20 if t_awk else 0.15
            if t_mask & EFF_EVASION:
                dodge += min(0.35, 0.15 * t_scale)
            if dodge > 0.0 and rand() < min(0.65, dodge):
                if not is_instant:
                    action_logs.append(
                        f"{d_side} {target[7]}{target[1]}{RESET} dodged {a_side} {attacker[7]}{attacker[1]}{RESET}'s attack!"
                    )
                continue

            variance = 0.9 + rand() * 0.2
            crit_chance = (0.30 if (role == "Attacker" and a_awk) else (0.20 if role == "Attacker" else 0.05))
            if a_mask & EFF_ASSASSIN:
                crit_chance += min(0.50, 0.15 * a_scale)
            is_crit = rand() < crit_chance
            if is_crit:
                crit_mult = 1.50 + (0.30 * a_scale if (a_mask & EFF_ASSASSIN) else 0.0) + (lab_crit_p if is_player else lab_crit_e)
            else:
                crit_mult = 1.0

            def_mult = 0.80 if target[6] == "Defender" else (0.90 if (target[6] == "Tank" and t_awk) else 1.0)
            if is_player and enemy_dr_mult != 1.0:
                def_mult *= enemy_dr_mult

            exec_mult = (1.0 + 0.40 * a_scale) if ((a_mask & EFF_EXECUTE) and target[3] * 2 < target[4]) else 1.0

            raw = attacker[5] * variance * skill_mult * crit_mult * def_mult * exec_mult * sd_mult
            if a_mask & EFF_PERCENT_HP:
                # Cap percent-HP bonus on mega raid bosses to 25x attacker STR so Raid HP stays meaningful
                pct_bonus = target[4] * min(0.10, 0.05 * a_scale) * def_mult
                if max_rounds > 0:
                    pct_bonus = min(pct_bonus, attacker[5] * 25.0)
                raw += pct_bonus

            dmg10 = round(raw)
            if dmg10 < 1:
                dmg10 = 1

            old_hp10 = target[3]
            new_hp10 = old_hp10 - dmg10
            actual_dmg10 = old_hp10 if new_hp10 <= 0 else dmg10
            if is_player:
                total_p_dmg10 += actual_dmg10

            if new_hp10 <= 0:
                new_hp10 = 0
                target[3] = 0
                del defenders[t_idx]
            else:
                target[3] = new_hp10

            if not is_instant:
                crit_tag = f" {YELLOW}CRIT!{RESET}" if is_crit else ""
                action_logs.append(
                    f"{a_side} {attacker[7]}{attacker[1]}{RESET} (Slot {attacker[0]}){skill_label} "
                    f"attacks {d_side} {target[7]}{target[1]}{RESET} (Slot {target[0]}) for {dmg10 / 10} DMG!{crit_tag}"
                )
                action_logs.append(f" ↳ {target[7]}{target[1]}{RESET} HP: {old_hp10 / 10} ➝ {new_hp10 / 10}")

            # Splash damage
            if (a_mask & EFF_SPLASH) and defenders:
                splash10 = max(1, round(dmg10 * min(0.50, 0.25 * a_scale)))
                i = 0
                while i < len(defenders):
                    other = defenders[i]
                    if other is not target:
                        s_act = min(other[3], splash10)
                        if is_player:
                            total_p_dmg10 += s_act
                        other[3] -= splash10
                        if not is_instant:
                            action_logs.append(f" ↳ Splash hits {other[7]}{other[1]}{RESET} for {splash10 / 10} DMG!")
                        if other[3] <= 0:
                            other[3] = 0
                            del defenders[i]
                            continue
                    i += 1

            # Lifesteal
            if not no_heal and (a_mask & EFF_LIFESTEAL) and attacker[3] > 0:
                heal10 = max(1, round(dmg10 * min(0.45, 0.20 * a_scale)))
                attacker[3] = min(attacker[4], attacker[3] + heal10)

            # Thorns (gear + Awakened Defender + Tower modifier)
            ref_pct = 0.0
            if t_mask & EFF_THORNS:
                ref_pct += min(0.35, 0.15 * t_scale)
            if target[6] == "Defender" and t_awk:
                ref_pct += 0.10
            if is_player and enemy_thorns_pct > 0.0:
                ref_pct += enemy_thorns_pct
            if ref_pct > 0.0 and attacker[3] > 0:
                ref10 = max(1, round(dmg10 * ref_pct))
                attacker[3] = max(0, attacker[3] - ref10)
                if not is_instant:
                    action_logs.append(f" ↳ Thorns reflects {ref10 / 10} DMG to {attacker[7]}{attacker[1]}{RESET}!")
                if attacker[3] == 0 and attacker in ally_alive:
                    ally_alive.remove(attacker)

        # Post-action heals
        if not no_heal and attacker[3] > 0:
            if (a_mask & EFF_TEAM_HEAL) and ally_alive:
                lowest = min(ally_alive, key=lambda u: u[3] / u[4])
                h10 = max(1, round(lowest[4] * min(0.18, 0.08 * a_scale)))
                lowest[3] = min(lowest[4], lowest[3] + h10)
                if not is_instant:
                    action_logs.append(f" ↳ {GREEN}Holy heal restores {lowest[1]} for {h10 / 10} HP!{RESET}")

            if is_skill and role == "Balanced":
                pct = 0.12 if a_awk else 0.08
                for ally in ally_alive:
                    ally[3] = min(ally[4], ally[3] + max(1, round(ally[4] * pct)))
                if not is_instant:
                    action_logs.append(f" ↳ {GREEN}Harmony healed {a_side.lower()} team!{RESET}")
            elif is_skill and role == "Tank":
                heal10 = max(1, round(attacker[4] * (0.20 if a_awk else 0.15)))
                attacker[3] = min(attacker[4], attacker[3] + heal10)
                if not is_instant:
                    action_logs.append(f" ↳ {GREEN}Fortify healed {attacker[1]} for {heal10 / 10} HP!{RESET}")
            elif is_skill and role == "Defender":
                heal10 = max(1, round(attacker[4] * (0.15 if a_awk else 0.10)))
                attacker[3] = min(attacker[4], attacker[3] + heal10)
                if not is_instant:
                    action_logs.append(f" ↳ {GREEN}Shield Slam healed {attacker[1]} for {heal10 / 10} HP!{RESET}")
            elif role == "Balanced":
                heal10 = max(1, round(attacker[4] * 0.05))
                attacker[3] = min(attacker[4], attacker[3] + heal10)
                if a_awk and ally_alive:
                    lowest = min(ally_alive, key=lambda u: u[3] / u[4])
                    lowest[3] = min(lowest[4], lowest[3] + max(1, round(lowest[4] * 0.05)))

        if not is_instant:
            round_out = [
                f"==== Round {round_nr} ====",
                render_frame(
                    p_team_title,
                    [f"Slot {p[0]}: {p[7]}{p[1]:<10}{RESET} {_hp_bar(p[3], p[4])} {p[3] / 10} HP" for p in pteam],
                ),
                render_frame(
                    e_team_title if e_team_title else ("Boss" if is_boss else "Enemy team"),
                    [f"Slot {e[0]}: {e[7]}{e[1]:<15}{RESET} {_hp_bar(e[3], e[4])} {e[3] / 10} HP" for e in eteam],
                ),
            ]
            round_out.extend(action_logs)
            round_out.append("")
            sys.stdout.write("\n".join(round_out) + "\n")
            if delay and not SERVER_MODE:
                time.sleep(delay)

        round_nr += 1

    return len(p_alive) > 0 and not e_alive, round_nr - 1, total_p_dmg10 // 10

# YXQB & BULK BATTLE ############################################################
def yxqb(save: bool = True, out_buf: list[str] | None = None, silent: bool = False) -> bool:
    global streak, max_streak, wins, losses, battles, bosses_defeated
    global _dirty_player, _dirty_stats, _dirty_gems_eq, _dirty_economy

    active_player_team = [(idx, animal) for idx, animal in enumerate(team, 1) if animal is not None]
    if not active_player_team:
        if not silent:
            print("You need at least one animal on your team to battle!")
        return False

    battles += 1

    p_max_lvl = max(animal_levels[name]["level"] for _, name in active_player_team)
    diff = settings["difficulty"]
    if diff == "easy":
        min_e_lvl, max_e_lvl = 0, max(0, int(p_max_lvl * 0.5))
        diff_coin_mult = 0.7
    elif diff == "hard":
        min_e_lvl = max(0, int(p_max_lvl * 0.85))
        max_e_lvl = max(min_e_lvl, int(p_max_lvl * 1.15) + (1 if p_max_lvl > 0 else 0))
        diff_coin_mult = 1.35
    else:
        min_e_lvl = max(0, int(p_max_lvl * 0.5))
        max_e_lvl = max(min_e_lvl, p_max_lvl)
        diff_coin_mult = 1.0

    is_boss = (wins + 1) % 10 == 0
    is_admin = admin
    speed_mode = "instant" if (silent or semi_admin) else settings["battle_speed"]
    is_instant = speed_mode == "instant"
    delay = 0.0 if is_instant else (0.1 if speed_mode == "fast" else 0.5)

    mut_double = "double_stats" in active_mutators
    mut_no_spd = "no_speed_cap" in active_mutators
    mut_early_sd = "early_sd" in active_mutators
    mut_no_heal = "no_heal" in active_mutators
    mut_coin_m, mut_xp_m, mut_drop_bonus = get_mutator_multipliers()
    e_stat_mult = 2.0 if (mut_double and not is_admin) else 1.0

    rand = random.random
    randint = random.randint
    pteam = _build_player_units(active_player_team)

    eteam = []
    if is_boss:
        b_name = random.choice(_BOSS_POOL)
        e_lvl = -8888 if is_admin else max(1, max_e_lvl + 3)
        st = get_animal_stats(b_name, level_override=e_lvl, include_dup_bonus=False, for_player=False)
        g_mask, g_scale, g_disp = _roll_enemy_gear(True, e_lvl)
        hp_v = st["health"] * (1.0 if is_admin else 2.2 * e_stat_mult)
        str_v = st["strength"] * (1.0 if is_admin else 1.35 * e_stat_mult)
        hp_v, str_v = _apply_gear_stat_mods(hp_v, str_v, g_mask, g_scale)
        hp10 = round(hp_v * 10)
        str10 = max(1, round(str_v * 10)) if not is_admin else round(str_v * 10)
        eteam.append([
            1, f"[BOSS] {b_name}", e_lvl, hp10, max(1, hp10), str10,
            animal_stats[b_name]["role"], _ANIMAL_COLOUR[b_name], g_mask, 0, g_scale, False, g_disp,
        ])
    else:
        for slot_nr, name in enumerate(random.sample(all_animals, 3), 1):
            e_lvl = -8888 if is_admin else randint(min_e_lvl, max(min_e_lvl, max_e_lvl))
            st = get_animal_stats(name, level_override=e_lvl, include_dup_bonus=False, for_player=False)
            g_mask, g_scale, g_disp = _roll_enemy_gear(False, e_lvl)
            hp_v = st["health"] * e_stat_mult
            str_v = st["strength"] * e_stat_mult
            hp_v, str_v = _apply_gear_stat_mods(hp_v, str_v, g_mask, g_scale)
            hp10 = round(hp_v * 10)
            str10 = max(1, round(str_v * 10)) if not is_admin else round(str_v * 10)
            eteam.append([
                slot_nr, name, e_lvl, hp10, max(1, hp10), str10,
                animal_stats[name]["role"], _ANIMAL_COLOUR[name], g_mask, 0, g_scale, False, g_disp,
            ])

    header_out: list[str] = []
    if not silent:
        mut_banner = f" {MAGENTA}[{len(active_mutators)} MUTATOR(S)]{RESET}" if active_mutators else ""
        banner = (f" {RED}{BOLD}======= BOSS BATTLE ======={RESET}" if is_boss else " ======= BATTLE =======") + mut_banner
        header_out = [
            banner,
            render_frame(
                "Your team",
                [
                    f"Slot {p[0]}: {p[7]}{p[1]:<10}{RESET} (Lv.{p[2]}) {_hp_bar(p[3], p[4])} {p[3] / 10} HP | {p[5] / 10} STR | Gear: {p[12]}"
                    for p in pteam
                ],
            ),
            render_frame(
                "Boss" if is_boss else "Enemy team",
                [
                    f"Slot {e[0]}: {e[7]}{e[1]:<15}{RESET} (Lv.{e[2]}) {_hp_bar(e[3], e[4])} {e[3] / 10} HP | {e[5] / 10} STR | Gear: {e[12]}"
                    for e in eteam
                ],
            ),
        ]
        if not is_instant:
            sys.stdout.write("\n".join(header_out) + "\n")
            if delay and not SERVER_MODE:
                time.sleep(delay)

    player_won, rounds_elapsed, _ = _run_combat(
        pteam,
        eteam,
        is_instant=is_instant,
        delay=delay,
        is_boss=is_boss,
        no_heal=mut_no_heal,
        no_speed_cap=mut_no_spd,
        sd_start=10 if mut_early_sd else 50,
    )

    star_eq = equipped_gems["star"]
    star_mult = gem_stats[star_eq["tier"]]["xp_mult"] if star_eq else 1.0
    shrine_star_mult = 1.0 + get_shrine_level("star") * 0.05
    asc_wealth_mult = 1.0 + ascension_perks.get("wealth", 0) * 0.10
    lab_xp_mult = 1.0 + research_lab.get("xp_boost", 0) * 0.10
    lab_boss_mult = 1.0 + research_lab.get("boss_loot", 0) * 0.15

    end_lines: list[str] = []
    notice_sink = out_buf if (silent and out_buf is not None) else end_lines

    if not player_won:
        streak = 0
        losses += 1
        _add_coins(5, notices=notice_sink)
        if not silent:
            end_lines.append(f"All your animals have died in {rounds_elapsed} round(s), you lose!")
            end_lines.append(f"Streak: {streak}")
            end_lines.append(f"Consolation prize: +{YELLOW}5 coins{RESET}")

        if rand() < 0.50:
            g_type = random.choice(GEM_TYPES)
            r = rand()
            g_tier = "common" if r < 0.50 else ("uncommon" if r < 0.80 else ("rare" if r < 0.95 else "epic"))
            gem_inventory[g_type][g_tier] += 1
            _dirty_gems_inv.add((g_type, g_tier))
            if not silent:
                end_lines.append(f"You found a {rarity_colours.get(g_tier, '')}{g_tier} {g_type}{RESET} gem!")
    else:
        wins += 1
        streak += 1
        if max_streak < streak:
            max_streak = streak
        if is_boss:
            bosses_defeated += 1
            _dirty_economy = True

        boss_mult = (3.0 * lab_boss_mult) if is_boss else 1.0
        coin_reward = round(
            (20 + min(streak, 50) * 2) * diff_coin_mult * star_mult * shrine_star_mult * asc_wealth_mult * mut_coin_m * boss_mult
        )
        _add_coins(coin_reward, notices=notice_sink)

        if not silent:
            if is_boss:
                end_lines.append(f"{GREEN}{BOLD}BOSS DEFEATED in {rounds_elapsed} round(s)! You win!{RESET}")
            else:
                end_lines.append(f"You managed to kill all of your opponents animals in {rounds_elapsed} round(s), you win!")
            end_lines.append(f"Streak: {streak}")
            end_lines.append(f"Reward: +{YELLOW}{coin_reward:,} coins{RESET}")

        gem_chance = 1.0 if is_boss else min(0.98, 0.75 * (1.0 + (star_mult - 1.0) * 0.2))
        if rand() < gem_chance:
            g_type = random.choice(GEM_TYPES)
            r = rand()
            g_tier = "mythic" if r < 0.70 else ("legendary" if r < 0.95 else "fabled")
            gem_inventory[g_type][g_tier] += 1
            _dirty_gems_inv.add((g_type, g_tier))
            if not silent:
                end_lines.append(f"You found a {rarity_colours.get(g_tier, '')}{g_tier} {g_type}{RESET} gem!")

        gear_chance = 1.0 if is_boss else min(0.85, 0.15 + mut_drop_bonus)
        if rand() < gear_chance:
            if is_boss and active_mutators and rand() < min(0.25, 0.03 * len(active_mutators) * lab_boss_mult):
                dropped_w = random.choice(RELIC_IDS)
            else:
                dropped_w = random.choice(BASE_WEAPON_IDS)
            weapons_inventory[dropped_w] += 1
            _dirty_weapons_inv.add(dropped_w)
            if not silent:
                end_lines.append(f"⚔ Gear drop: {_format_weapon_name(dropped_w)}!")

        e_avg_lvl = sum(e[2] for e in eteam) / len(eteam)
        boss_xp_mult = 2.0 if is_boss else 1.0
        total_xp_mult = star_mult * shrine_star_mult * asc_wealth_mult * lab_xp_mult * mut_xp_m * boss_xp_mult
        for p in pteam:
            name = p[1]
            p_lvl = animal_levels[name]["level"]
            base_xp = 200 if e_avg_lvl < p_lvl else 500
            xp_gained = round(base_xp * total_xp_mult)
            old_lvl, new_lvl, cur_xp, req_xp = _add_animal_xp(name, xp_gained)
            if not silent:
                colour = p[7]
                if new_lvl > old_lvl:
                    end_lines.append(f"✪ {colour}{name}{RESET}: +{xp_gained:,} XP ➝ LEVEL UP! (Lvl: {old_lvl} ➝ {new_lvl})")
                else:
                    end_lines.append(f"⍟ {colour}{name}{RESET}: +{xp_gained:,} XP ({cur_xp:,}/{req_xp:,} XP)")

        _progress_quest("battle_win", 1, notices=notice_sink)
        if is_boss:
            _progress_quest("boss_win", 1, notices=notice_sink)

    if star_eq is not None:
        if not semi_admin:
            star_eq["uses"] -= 1
            _dirty_gems_eq = True
        if star_eq["uses"] <= 0:
            tier = star_eq["tier"]
            notice_sink.append(f"Your {rarity_colours.get(tier, '')}{tier} star{RESET} gem broke!")
            equipped_gems["star"] = None
            _dirty_gems_eq = True
            _try_auto_equip("star", notice_sink)

    if not silent:
        _apply_auto_fuse()

    _dirty_player = True
    _dirty_stats = True

    if not silent:
        _check_achievements(notices=end_lines)
        if is_instant:
            header_out.extend(end_lines)
            if out_buf is not None:
                out_buf.extend(header_out)
            else:
                sys.stdout.write("\n".join(header_out) + "\n")
        else:
            sys.stdout.write("\n".join(end_lines) + "\n")

    if save:
        _save_dirty()
    return True

def _player_multi_battle(count: int) -> None:
    if count <= 1:
        yxqb()
        return
    max_bulk = get_max_bulk_battle()
    if not admin:
        if max_bulk <= 1:
            print("Bulk battling is locked! Buy 'Bulk Battle' in 'yxq shop' (Lv.1 = 10 battles, max 100).")
            return
        if count > max_bulk:
            print(f"Your Bulk Battle limit is {max_bulk:,} (Lv.{bulk_battle_level}/{MAX_BULK_BATTLE_LEVEL}). Upgrade in 'yxq shop' (max 100)!")
            return
    _bulk_battle(count)


def _bulk_battle(count: int) -> None:
    if not any(team):
        print("You need at least one animal on your team to battle!")
        return

    t0 = time.perf_counter()
    start_wins = wins
    start_losses = losses
    start_bosses = bosses_defeated
    start_coins = coins
    start_gems = {gt: dict(tiers) for gt, tiers in gem_inventory.items()}
    start_weapons = dict(weapons_inventory)
    start_levels = {a: animal_levels[a]["level"] for a in team if a}

    notices: list[str] = []
    completed = 0
    show_progress = count >= 50_000

    try:
        for i in range(1, count + 1):
            yxqb(save=False, out_buf=notices, silent=True)
            completed = i
            if show_progress and i % 10_000 == 0:
                pct = (i * 100) // count
                sys.stdout.write(f"\rBattling... {i:,}/{count:,} ({pct}%)")
                sys.stdout.flush()
    except KeyboardInterrupt:
        if show_progress:
            sys.stdout.write("\n")
        print(f"Stopped early after {completed:,} battles.")
    else:
        if show_progress:
            sys.stdout.write("\r" + " " * 40 + "\r")
            sys.stdout.flush()

    fusions = _apply_auto_fuse()
    _check_achievements(notices=notices)
    _save_dirty()

    elapsed = time.perf_counter() - t0
    w_diff = wins - start_wins
    l_diff = losses - start_losses
    b_diff = bosses_defeated - start_bosses
    c_diff = coins - start_coins
    winrate = round((w_diff / completed) * 100, 1) if completed else 0.0

    lines = [
        f"Battles: {completed:,}  |  Time: {elapsed:.2f}s",
        f"Wins: {GREEN}{w_diff:,}{RESET}  |  Losses: {RED}{l_diff:,}{RESET}  |  Winrate: {winrate}%",
        f"Bosses slain: {b_diff:,}  |  Streak: {streak} (Max: {max_streak})",
        f"Coins earned: +{YELLOW}{c_diff:,}{RESET}",
        f"{grey}────────────────────────────────────────{RESET}",
    ]

    gem_icons = {"diamond": "♦", "heart": "♥", "star": "★"}
    type_totals = {gt: 0 for gt in GEM_TYPES}
    tier_chunks = []
    for tier in GEM_TIERS:
        parts = []
        col = rarity_colours.get(tier, "")
        for gt in GEM_TYPES:
            diff = gem_inventory[gt][tier] - start_gems[gt][tier]
            if diff > 0:
                type_totals[gt] += diff
                parts.append(f"{diff:,}{gem_icons[gt]}")
        if parts:
            tier_chunks.append(f"{col}{tier.capitalize()}{RESET}: {' '.join(parts)}")

    total_gems = sum(type_totals.values())
    if total_gems == 0:
        lines.append("Gems found:   None")
    else:
        tot_str = " ".join(f"{type_totals[gt]:,}{gem_icons[gt]}" for gt in GEM_TYPES if type_totals[gt] > 0)
        lines.append(f"Gems found:   +{total_gems:,} ({tot_str})")
        for i in range(0, len(tier_chunks), 2):
            lines.append("  " + "  |  ".join(tier_chunks[i : i + 2]))

    if fusions > 0:
        lines.append(f"Auto-fused:   {fusions:,} gem fusion(s)")

    weapon_gains = [
        f"{weapons_inventory[wid] - start_weapons[wid]:,}x {_format_weapon_name(wid)}"
        for wid in WEAPONS
        if weapons_inventory[wid] > start_weapons[wid]
    ]
    if not weapon_gains:
        lines.append("Gear found:   None")
    else:
        lines.append(f"Gear found:   {', '.join(weapon_gains[:3])}")
        for i in range(3, len(weapon_gains), 3):
            lines.append("              " + ", ".join(weapon_gains[i : i + 3]))

    lvl_lines = []
    for a, old_lvl in start_levels.items():
        new_lvl = animal_levels[a]["level"]
        if new_lvl > old_lvl:
            lvl_lines.append(f"{_ANIMAL_COLOUR[a]}{a}{RESET} ({old_lvl} ➝ {new_lvl})")
    if lvl_lines:
        lines.append(f"Level ups:    {', '.join(lvl_lines)}")

    frame(f"Bulk Battle ({completed:,})", lines)
    if notices:
        sys.stdout.write("\n".join(notices) + "\n")

# ENDGAME 1: ASCENSION (PRESTIGE) ###############################################
def _calc_ascension_shards() -> int:
    zp = _calc_total_zoo_points()
    if zp < 250_000 and hunts < 2_500:
        return 0
    return max(1, int(math.sqrt(zp / 50_000)) + max_streak // 10 + bosses_defeated // 15)

def yxqascend(args: str = "") -> None:
    global ascensions, astral_shards, coins, streak, cooldown_level, team
    global _dirty_endgame, _dirty_economy, _dirty_player, _dirty_weapons_eq

    parts = args.strip().lower().split()
    preview_shards = _calc_ascension_shards()

    if not parts:
        lines = [
            f"Ascensions:    {CYAN}{ascensions:,}{RESET}  |  Astral Shards: {MAGENTA}{astral_shards:,}{RESET}",
            f"Zoo Points:    {_calc_total_zoo_points():,}",
            f"Next Ascend:   +{MAGENTA}{preview_shards:,} Astral Shards{RESET} (requires 250,000 Zoo Pts or 2,500 hunts)",
            f"{grey}────────────────────────────────────────────────────────────{RESET}",
            f"{BOLD}Permanent Astral Perks (kept forever):{RESET}",
        ]
        for key, pdata in ASCENSION_PERKS.items():
            lvl = ascension_perks[key]
            cap_str = f"/{pdata['max']}" if pdata["max"] else ""
            cost = pdata["base_cost"] * (lvl + 1)
            cost_str = "MAX" if (pdata["max"] and lvl >= pdata["max"]) else f"{cost:,} Shards"
            lines.append(f"  {key:<12} Lv.{lvl}{cap_str:<3} ({cost_str:<12}) — {pdata['desc']}")
        lines.append(f"{grey}────────────────────────────────────────────────────────────{RESET}")
        lines.append("Resets: Zoo, Coins, Animal Levels, Streak, Cooldown.")
        lines.append("Keeps:  Mastery, Variants, Awakenings, Shrines, Lab, Tower, Gems, Gear.")
        frame("Ascension", lines)
        print("Use: 'yxq ascend confirm' | 'yxq ascend buy <perk> [qty]'")
        return

    action = parts[0]
    if action == "buy":
        if len(parts) < 2 or parts[1] not in ASCENSION_PERKS:
            print(f"Specify a valid perk: {', '.join(ASCENSION_PERKS)}")
            return
        key = parts[1]
        qty = 1
        if len(parts) >= 3:
            if not parts[2].isdigit() or int(parts[2]) <= 0:
                print("Quantity must be a positive whole number.")
                return
            qty = int(parts[2])

        pdata = ASCENSION_PERKS[key]
        bought = 0
        spent = 0
        for _ in range(qty):
            lvl = ascension_perks[key]
            if pdata["max"] and lvl >= pdata["max"]:
                break
            cost = pdata["base_cost"] * (lvl + 1)
            if astral_shards < cost:
                break
            astral_shards -= cost
            ascension_perks[key] += 1
            spent += cost
            bought += 1

        if bought == 0:
            lvl = ascension_perks[key]
            if pdata["max"] and lvl >= pdata["max"]:
                print(f"{pdata['name']} is already at maximum level!")
            else:
                need = pdata["base_cost"] * (lvl + 1)
                print(f"Not enough Astral Shards! Need {need:,}, you have {astral_shards:,}.")
            return

        _dirty_endgame = True
        _save_dirty()
        print(
            f"Upgraded {CYAN}{pdata['name']}{RESET} +{bought} → Lv.{ascension_perks[key]} "
            f"(spent {spent:,} Shards, {astral_shards:,} left)!"
        )
        return

    if action == "confirm":
        if preview_shards <= 0:
            print("You need at least 250,000 Zoo Points or 2,500 hunts to Ascend!")
            return

        ascensions += 1
        astral_shards += preview_shards

        for a in zoo:
            zoo[a] = 0
            animal_levels[a]["level"] = 0
            animal_levels[a]["xp"] = 0
        coins = 0
        streak = 0
        cooldown_level = 0
        team = [None, None, None]

        keep_slots = min(3, ascension_perks.get("keep_gear", 0))
        for idx in range(keep_slots, 3):
            old = equipped_weapons[idx]
            if old:
                weapons_inventory[old] += 1
                equipped_weapons[idx] = None

        notices: list[str] = []
        _check_achievements(notices=notices)
        save_game()
        print(
            f"{MAGENTA}{BOLD}★ ASCENSION #{ascensions} COMPLETE! ★{RESET} "
            f"Earned +{MAGENTA}{preview_shards:,} Astral Shards{RESET} (Total: {astral_shards:,})!"
        )
        if keep_slots > 0:
            print(f"Soulbound Vault kept your equipped gear in Slot(s) 1–{keep_slots}.")
        for n in notices:
            print(n)
        return

    print("Use: 'yxq ascend' | 'yxq ascend confirm' | 'yxq ascend buy <perk> [qty]'")

# ENDGAME 2: RESEARCH LAB (INFINITE COIN SINK) ##################################
def _lab_cost(tier: int) -> int:
    return 1_000_000 * (10 ** tier)

def yxqlab(args: str = "") -> None:
    global coins, _dirty_economy, _dirty_endgame
    parts = args.strip().lower().split()
    if not parts:
        lines = [
            f"Wallet: {YELLOW}{coins:,} coins{RESET}",
            f"{grey}────────────────────────────────────────────────────────────{RESET}",
        ]
        for key, info in RESEARCH_LAB.items():
            lvl = research_lab[key]
            cost = _lab_cost(lvl)
            lines.append(f"  {key:<10} Tier {lvl:<3} ({cost:>15,}c) — {info['name']}: {info['desc']}")
        frame("Research Lab", lines)
        print("Use: 'yxq lab buy <research>'")
        return

    if parts[0] == "buy" and len(parts) >= 2:
        key = parts[1]
    else:
        key = parts[0]

    if key not in RESEARCH_LAB:
        print(f"Unknown research '{key}'. Options: {', '.join(RESEARCH_LAB)}")
        return

    lvl = research_lab[key]
    cost = _lab_cost(lvl)
    if coins < cost:
        print(f"Not enough coins! Need {cost:,}, you have {coins:,}.")
        return

    coins -= cost
    research_lab[key] += 1
    _dirty_economy = True
    _dirty_endgame = True
    _save_dirty()
    print(f"Researched {CYAN}{RESEARCH_LAB[key]['name']}{RESET} Tier {lvl + 1} for {YELLOW}{cost:,} coins{RESET}!")

# ENDGAME 3: WEAPON FORGE & RELIC CRAFTING ######################################
def _forge_upgrade_cost(cur_lvl: int) -> tuple[int, int]:
    return 1 + cur_lvl, 5_000 * (cur_lvl + 1)

def yxqforge(args: str = "") -> None:
    global coins, _dirty_economy
    parts = args.strip().lower().split()
    if not parts:
        lines = [
            f"Wallet: {YELLOW}{coins:,} coins{RESET}  |  Each +1 adds +2% effect power (Max +{MAX_WEAPON_LEVEL} = 2.0x)",
            f"{grey}────────────────────────────────────────────────────────────────{RESET}",
            f"{BOLD}Forge Levels (Owned in Inventory):{RESET}",
        ]
        for wid, w in WEAPONS.items():
            lvl = weapon_levels[wid]
            cnt = weapons_inventory[wid]
            if cnt > 0 or lvl > 0 or wid in equipped_weapons:
                dups_req, c_req = _forge_upgrade_cost(lvl)
                nxt = "MAX" if lvl >= MAX_WEAPON_LEVEL else f"Next: {dups_req}x dup + {c_req:,}c"
                lines.append(f"  {_format_weapon_name(wid):<28} (inv: {cnt:,}) | {nxt}")
        lines.append(f"{grey}────────────────────────────────────────────────────────────────{RESET}")
        lines.append(f"{BOLD}Relic Recipes ({RELIC_CRAFT_WEAPON_REQ}x Weapon A + {RELIC_CRAFT_WEAPON_REQ}x Weapon B + {RELIC_CRAFT_COIN_REQ:,} coins):{RESET}")
        for rid in RELIC_IDS:
            r = WEAPONS[rid]
            a, b = r["recipe"]
            lines.append(
                f"  {GOLD}{r['name']:<16}{RESET} ({r['alias']:<9}) = "
                f"{RELIC_CRAFT_WEAPON_REQ}x {WEAPONS[a]['name']} + {RELIC_CRAFT_WEAPON_REQ}x {WEAPONS[b]['name']}"
            )
            lines.append(f"     ↳ {r['desc']}")
        frame("YxqForge", lines)
        print("Use: 'yxq forge upgrade <weapon> [levels|max]' | 'yxq forge relic <relic> [amount|max]'")
        return

    action = parts[0]
    if action in ("upgrade", "up", "merge"):
        if len(parts) < 2:
            print("Usage: 'yxq forge upgrade <weapon> [levels|max]'")
            return
        wid = _WEAPON_LOOKUP.get(parts[1])
        if not wid:
            print(f"Unknown weapon '{parts[1]}'.")
            return
        steps = 1
        if len(parts) >= 3:
            if parts[2] == "max":
                steps = MAX_WEAPON_LEVEL
            elif parts[2].isdigit() and int(parts[2]) > 0:
                steps = int(parts[2])
            else:
                print("Levels must be a positive number or 'max'.")
                return

        upgraded = 0
        total_dups = 0
        total_coins = 0
        for _ in range(steps):
            lvl = weapon_levels[wid]
            if lvl >= MAX_WEAPON_LEVEL:
                break
            d_req, c_req = _forge_upgrade_cost(lvl)
            if weapons_inventory[wid] < d_req or coins < c_req:
                break
            weapons_inventory[wid] -= d_req
            coins -= c_req
            weapon_levels[wid] += 1
            upgraded += 1
            total_dups += d_req
            total_coins += c_req

        if upgraded == 0:
            lvl = weapon_levels[wid]
            if lvl >= MAX_WEAPON_LEVEL:
                print(f"{WEAPONS[wid]['name']} is already at MAX (+{MAX_WEAPON_LEVEL})!")
            else:
                d_req, c_req = _forge_upgrade_cost(lvl)
                print(
                    f"Need {d_req:,}x {WEAPONS[wid]['name']} in inventory (have {weapons_inventory[wid]:,}) "
                    f"and {c_req:,} coins (have {coins:,})."
                )
            return

        _dirty_weapons_inv.add(wid)
        _dirty_weapon_levels.add(wid)
        _dirty_economy = True
        _save_dirty()
        print(
            f"Forged {_format_weapon_name(wid)} (+{upgraded} level(s), "
            f"used {total_dups:,} duplicates & {YELLOW}{total_coins:,} coins{RESET})!"
        )
        return

    if action == "relic":
        if len(parts) < 2:
            print("Usage: 'yxq forge relic <bloodfire|aegis|reaper|tempest|chalice> [amount|max]'")
            return
        rid = _WEAPON_LOOKUP.get(parts[1])
        if not rid or not WEAPONS[rid]["relic"]:
            print("Unknown relic! Options: bloodfire, aegis, reaper, tempest, chalice")
            return
        a, b = WEAPONS[rid]["recipe"]
        req_w = RELIC_CRAFT_WEAPON_REQ
        cost = RELIC_CRAFT_COIN_REQ
        max_craft = min(weapons_inventory[a] // req_w, weapons_inventory[b] // req_w, coins // cost)

        qty_want = 1
        if len(parts) >= 3:
            if parts[2] in ("max", "all"):
                qty_want = max_craft
            elif parts[2].isdigit() and int(parts[2]) > 0:
                qty_want = int(parts[2])
            else:
                print("Amount must be a positive number or 'max'.")
                return

        crafted = min(qty_want, max_craft)
        if crafted <= 0:
            print(
                f"Need {req_w:,}x {WEAPONS[a]['name']} (have {weapons_inventory[a]:,}), "
                f"{req_w:,}x {WEAPONS[b]['name']} (have {weapons_inventory[b]:,}), and {cost:,} coins (have {coins:,})."
            )
            return

        weapons_inventory[a] -= req_w * crafted
        weapons_inventory[b] -= req_w * crafted
        coins -= cost * crafted
        weapons_inventory[rid] += crafted
        _dirty_weapons_inv.update((a, b, rid))
        _dirty_economy = True
        _save_dirty()
        if crafted == 1:
            print(f"Forged Relic {_format_weapon_name(rid)}! Equip with 'yxq equip <1-3> {WEAPONS[rid]['alias']}'.")
        else:
            print(
                f"Forged {crafted:,}x Relic {_format_weapon_name(rid)} "
                f"(used {req_w * crafted:,}x each & {YELLOW}{cost * crafted:,} coins{RESET})! "
                f"Equip with 'yxq equip <1-3> {WEAPONS[rid]['alias']}'."
            )
        return

    print("Use: 'yxq forge upgrade <weapon> [levels|max]' | 'yxq forge relic <relic> [amount|max]'")

# ENDGAME 4: PERMANENT GEM SHRINES ##############################################
def yxqshrine(args: str = "") -> None:
    global _dirty_endgame
    parts = args.strip().lower().split()
    if not parts:
        d_lv = get_shrine_level("diamond")
        h_lv = get_shrine_level("heart")
        s_lv = get_shrine_level("star")
        lines = [
            "Donate spare gems for permanent, always-active Shrine passives!",
            f"{grey}────────────────────────────────────────────────────────────{RESET}",
            f"♦ Diamond Shrine Lv.{d_lv:<4} ({shrine_points['diamond']:>12,} pts | next: {((d_lv + 1) ** 2) * 10_000:,}) → +{d_lv * 0.25:.2f} extra catches/hunt",
            f"♥ Heart Shrine   Lv.{h_lv:<4} ({shrine_points['heart']:>12,} pts | next: {((h_lv + 1) ** 2) * 10_000:,}) → +{h_lv * 2}% hunt luck",
            f"★ Star Shrine    Lv.{s_lv:<4} ({shrine_points['star']:>12,} pts | next: {((s_lv + 1) ** 2) * 10_000:,}) → +{s_lv * 5}% battle XP & coins",
        ]
        frame("Gem Shrines", lines)
        print("Use: 'yxq shrine donate <diamond|heart|star> <tier> <amount|all>'")
        return

    if parts[0] != "donate" or len(parts) < 4:
        print("Usage: 'yxq shrine donate <diamond|heart|star> <tier> <amount|all>'")
        return

    gtype, tier, qty_tok = parts[1], parts[2], parts[3]
    if gtype not in GEM_TYPES or tier not in gem_stats:
        print("Invalid gem type or tier.")
        return

    owned = gem_inventory[gtype][tier]
    if owned <= 0:
        print(f"You have no {tier} {gtype} gems to donate.")
        return
    if qty_tok == "all":
        qty = owned
    elif qty_tok.isdigit() and int(qty_tok) > 0:
        qty = min(owned, int(qty_tok))
    else:
        print("Amount must be a positive number or 'all'.")
        return

    old_lv = get_shrine_level(gtype)
    pts = qty * gem_stats[tier]["shrine_pts"]
    gem_inventory[gtype][tier] -= qty
    shrine_points[gtype] += pts
    new_lv = get_shrine_level(gtype)
    _dirty_gems_inv.add((gtype, tier))
    _dirty_endgame = True
    _save_dirty()

    lv_note = f" → {GREEN}LEVEL UP! (Lv.{old_lv} ➝ Lv.{new_lv}){RESET}" if new_lv > old_lv else ""
    print(f"Donated {qty:,}x {tier} {gtype} gem(s) for +{CYAN}{pts:,} Shrine Points{RESET}{lv_note}!")

# ENDGAME 5: ANIMAL AWAKENING ###################################################
def yxqawaken(args: str = "") -> None:
    global coins, _dirty_economy
    target = args.strip().lower()
    if not target:
        lines = [
            f"Requirements: Level ≥ {AWAKEN_REQ_LEVEL:,} | Fee: {AWAKEN_REQ_COINS:,} coins",
            "Duplicates:   Common 500k | Uncommon 300k | Rare 200k | Epic 20k",
            "              Mythic 2,000 | Legendary 1,000 | Fabled 20 | Hidden 2",
            "Effect: +3.5 HP & +0.75 STR per level, upgraded 3-turn Skill, and bonus Role Passive!",
            f"{grey}────────────────────────────────────────────────────────────────{RESET}",
            f"Awakened Animals ({len(awakened)}/{len(all_animals)}):",
        ]
        if awakened:
            for a in sorted(awakened):
                role = animal_stats[a]["role"]
                lines.append(f"  {_format_animal_name(a)} [{role}] — {_AWAKENED_ROLE_BONUS[role]}")
        else:
            lines.append(f"  {grey}None awakened yet.{RESET}")
        frame("Animal Awakening", lines)
        print("Use: 'yxq awaken <animal>'")
        return

    animal = _ANIMAL_LOWER.get(target)
    if not animal:
        print(f"Unknown animal '{target}'.")
        return
    if animal in awakened:
        print(f"{animal} is already Awakened!")
        return

    lvl = animal_levels[animal]["level"]
    dups = max(0, zoo[animal] - 1)
    req_dups = get_awaken_req_dups(animal)
    if lvl < AWAKEN_REQ_LEVEL or dups < req_dups or coins < AWAKEN_REQ_COINS:
        print(
            f"Cannot awaken {animal} yet! Need: "
            f"Lv.{AWAKEN_REQ_LEVEL:,} (have {lvl:,}), "
            f"{req_dups:,} duplicates (have {dups:,}), "
            f"{AWAKEN_REQ_COINS:,} coins (have {coins:,})."
        )
        return

    zoo[animal] -= req_dups
    coins -= AWAKEN_REQ_COINS
    awakened.add(animal)
    _dirty_zoo.add(animal)
    _dirty_awakened.add(animal)
    _dirty_economy = True

    notices: list[str] = []
    _check_achievements(notices=notices)
    _save_dirty()

    role = animal_stats[animal]["role"]
    print(f"{YELLOW}{BOLD}★ {animal.upper()} HAS AWAKENED! ★{RESET} Unlocked: {_AWAKENED_ROLE_BONUS[role]}")
    for n in notices:
        print(n)

# ENDGAME 6: THE ENDLESS ABYSS / TOWER ##########################################
def _get_tower_mods(floor: int) -> list[tuple[str, str]]:
    idx1 = (floor - 1) % len(TOWER_MODIFIERS)
    mods = [TOWER_MODIFIERS[idx1]]
    if floor >= 50:
        idx2 = (floor // 10) % len(TOWER_MODIFIERS)
        if idx2 == idx1:
            idx2 = (idx2 + 1) % len(TOWER_MODIFIERS)
        mods.append(TOWER_MODIFIERS[idx2])
    return mods

def _fight_tower_floor(silent: bool = False) -> tuple[bool, int, int, str | None]:
    global tower_floor, tower_best, tower_absolute_claimed, astral_shards, _dirty_endgame

    if tower_floor > MAX_TOWER_FLOOR:
        if not silent:
            print(f"{YELLOW}You have conquered all {MAX_TOWER_FLOOR} floors of the Abyss (Floor {MAX_TOWER_FLOOR + 1})!{RESET}")
        return False, 0, 0, None

    active_player_team = [(idx, animal) for idx, animal in enumerate(team, 1) if animal is not None]
    pteam = _build_player_units(active_player_team)

    mods = _get_tower_mods(tower_floor)
    mod_keys = {m[0] for m in mods}
    is_boss_floor = (tower_floor % 10 == 0)
    is_triple = "triple_boss" in mod_keys
    e_lvl = max(1, tower_floor * 15)
    hp_m = (2.0 if "double_shield" in mod_keys else 1.0) * (2.5 if (is_boss_floor or is_triple) else 1.2)
    str_m = (1.5 if "enraged" in mod_keys else 1.0) * (1.4 if (is_boss_floor or is_triple) else 1.1)

    eteam = []
    if is_triple:
        names = random.sample(_BOSS_POOL, 3)
        for slot_nr, nm in enumerate(names, 1):
            st = get_animal_stats(nm, level_override=e_lvl, include_dup_bonus=False, for_player=False)
            g_mask, g_scale, _ = _roll_enemy_gear(True, e_lvl)
            hp_v, str_v = _apply_gear_stat_mods(st["health"] * hp_m, st["strength"] * str_m, g_mask, g_scale)
            hp10 = round(hp_v * 10)
            str10 = max(1, round(str_v * 10))
            eteam.append([slot_nr, f"[ABYSS] {nm}", e_lvl, hp10, hp10, str10, animal_stats[nm]["role"], _ANIMAL_COLOUR[nm], g_mask, 0, g_scale, False])
    elif is_boss_floor:
        nm = random.choice(_BOSS_POOL)
        st = get_animal_stats(nm, level_override=e_lvl + 10, include_dup_bonus=False, for_player=False)
        g_mask, g_scale, _ = _roll_enemy_gear(True, e_lvl + 10)
        hp_v, str_v = _apply_gear_stat_mods(st["health"] * hp_m * 1.4, st["strength"] * str_m * 1.2, g_mask, g_scale)
        hp10 = round(hp_v * 10)
        str10 = max(1, round(str_v * 10))
        eteam.append([1, f"[FLOOR {tower_floor} BOSS] {nm}", e_lvl + 10, hp10, hp10, str10, animal_stats[nm]["role"], _ANIMAL_COLOUR[nm], g_mask, 0, g_scale, False])
    else:
        for slot_nr, nm in enumerate(random.sample(all_animals, 3), 1):
            st = get_animal_stats(nm, level_override=e_lvl, include_dup_bonus=False, for_player=False)
            g_mask, g_scale, _ = _roll_enemy_gear(False, e_lvl)
            hp_v, str_v = _apply_gear_stat_mods(st["health"] * hp_m, st["strength"] * str_m, g_mask, g_scale)
            hp10 = round(hp_v * 10)
            str10 = max(1, round(str_v * 10))
            eteam.append([slot_nr, nm, e_lvl, hp10, hp10, str10, animal_stats[nm]["role"], _ANIMAL_COLOUR[nm], g_mask, 0, g_scale, False])

    won, rounds_elapsed, _ = _run_combat(
        pteam,
        eteam,
        is_instant=True,
        delay=0.0,
        is_boss=is_boss_floor,
        no_heal="no_heal" in mod_keys,
        enemy_thorns_pct=0.30 if "thorns_30" in mod_keys else 0.0,
        enemy_dr_mult=0.75 if "armored" in mod_keys else 1.0,
    )

    if not won:
        if not silent:
            print(f"{RED}Defeated on Abyss Floor {tower_floor} after {rounds_elapsed} rounds!{RESET}")
        return False, 0, 0, None

    cleared = tower_floor
    tower_floor = min(MAX_TOWER_FLOOR + 1, tower_floor + 1)
    if cleared > tower_best:
        tower_best = min(MAX_TOWER_FLOOR, cleared)
    _dirty_endgame = True

    wealth_m = 1.0 + ascension_perks.get("wealth", 0) * 0.10
    c_reward = round(450 * cleared * (3 if is_boss_floor else 1) * wealth_m)
    _add_coins(c_reward, track_quest=False)

    shards = 0
    special_drop = None
    if cleared % 10 == 0:
        shards = max(1, cleared // 10)
        astral_shards += shards
    if cleared == MAX_TOWER_FLOOR and not tower_absolute_claimed:
        special_drop = random.choice(ABSOLUTE_WEAPON_IDS)
        weapons_inventory[special_drop] += 1
        _dirty_weapons_inv.add(special_drop)
        tower_absolute_claimed = True

    _progress_quest("tower_clear", 1)
    if not silent:
        extras = []
        if shards:
            extras.append(f"+{MAGENTA}{shards:,} Astral Shards{RESET}")
        if special_drop:
            extras.append(f"ABSOLUTE WEAPON: {_format_weapon_name(special_drop)}")
        extra_str = f" | {' | '.join(extras)}" if extras else ""
        print(f"{GREEN}Cleared Abyss Floor {cleared}!{RESET} ({rounds_elapsed} rounds) +{YELLOW}{c_reward:,} coins{RESET}{extra_str}")
    return True, c_reward, shards, special_drop

def yxqtower(args: str = "") -> None:
    parts = args.strip().lower().split()
    if not parts:
        bonus_pct = (min(MAX_TOWER_FLOOR, tower_best) // 10) * 0.5
        if tower_floor > MAX_TOWER_FLOOR:
            mod_line = f"Active Mod(s):  {GREEN}CONQUERED — Tower capped at Floor {MAX_TOWER_FLOOR + 1}!{RESET}"
            lvl_line = "Enemy Level:    MAXED"
        else:
            mods = _get_tower_mods(tower_floor)
            mod_desc = ", ".join(m[1] for m in mods)
            mod_line = f"Active Mod(s):  {RED}{mod_desc}{RESET}"
            lvl_line = f"Enemy Level:    ~{tower_floor * 15:,}"
        lines = [
            f"Current Floor:  {CYAN}{tower_floor:,}{RESET} / {MAX_TOWER_FLOOR}  |  Highest Cleared: {tower_best:,}/{MAX_TOWER_FLOOR}",
            f"Tower Passive:  +{bonus_pct:.1f}% permanent all animal stats (+0.5% per 10 floors, max +5.0%)",
            mod_line,
            lvl_line,
            "Milestones:     Astral Shards every 10th floor | 1 of 3 Absolute Weapons at Floor 100!",
        ]
        frame("The Endless Abyss (Tower)", lines)
        print("Use: 'yxq tower fight' | 'yxq tower auto [max_floors]'")
        return

    if not any(team):
        print("You need at least one animal on your team to enter the Abyss!")
        return

    if tower_floor > MAX_TOWER_FLOOR:
        print(f"{YELLOW}You have conquered all {MAX_TOWER_FLOOR} floors of the Abyss (Floor {MAX_TOWER_FLOOR + 1})!{RESET}")
        return

    action = parts[0]
    notices: list[str] = []
    if action in ("fight", "f", "go"):
        _fight_tower_floor(silent=False)
        _check_achievements(notices=notices)
        _save_dirty()
        for n in notices:
            print(n)
        return

    if action == "auto":
        limit = MAX_TOWER_FLOOR
        if len(parts) >= 2 and parts[1].isdigit() and int(parts[1]) > 0:
            limit = min(MAX_TOWER_FLOOR, int(parts[1]))
        start_f = tower_floor
        tot_coins = 0
        tot_shards = 0
        drops_got: list[str] = []
        t0 = time.perf_counter()
        for _ in range(limit):
            if tower_floor > MAX_TOWER_FLOOR:
                break
            won, c_r, s_r, drop = _fight_tower_floor(silent=True)
            if not won:
                break
            tot_coins += c_r
            tot_shards += s_r
            if drop:
                drops_got.append(drop)
        cleared = tower_floor - start_f
        _check_achievements(notices=notices)
        _save_dirty()
        elapsed = time.perf_counter() - t0
        lines = [
            f"Floors cleared: {cleared:,} (Floor {start_f:,} ➝ {tower_floor:,}) in {elapsed:.2f}s",
            f"Coins earned:   +{YELLOW}{tot_coins:,}{RESET}",
            f"Shards earned:  +{MAGENTA}{tot_shards:,}{RESET}",
            f"Special Drop:   {', '.join(_format_weapon_name(r) for r in drops_got) if drops_got else 'None'}",
            f"Stopped at:     Floor {tower_floor:,} (Best: {tower_best:,}/{MAX_TOWER_FLOOR})",
        ]
        frame("Tower Auto-Climb", lines)
        for n in notices:
            print(n)
        return

    print("Use: 'yxq tower' | 'yxq tower fight' | 'yxq tower auto [max_floors]'")

# ENDGAME 7: MULTI-BATTLE WORLD RAID BOSSES #####################################
def _refresh_raid_window() -> tuple[int, int]:
    global raid_attacks_used, raid_window_start, _dirty_endgame
    now = time.time()
    if raid_window_start <= 0.0 or (now - raid_window_start) >= RAID_WINDOW_SECONDS:
        if raid_attacks_used != 0 or raid_window_start != 0.0:
            raid_attacks_used = 0
            raid_window_start = 0.0
            _dirty_endgame = True
        return RAID_ATTACK_CAP, 0
    rem_secs = max(0, math.ceil(RAID_WINDOW_SECONDS - (now - raid_window_start)))
    return max(0, RAID_ATTACK_CAP - raid_attacks_used), rem_secs

def yxqraid(args: str = "") -> None:
    global raid_state, raids_defeated, astral_shards, raid_attacks_used, raid_window_start, _dirty_endgame

    parts = args.strip().lower().split()
    rem_atk, rem_secs = _refresh_raid_window()
    if not parts:
        b = raid_state["boss"]
        hp = raid_state["hp"]
        mhp = raid_state["max_hp"]
        pct = round((hp / mhp) * 100, 2) if mhp else 0.0
        if rem_secs > 0:
            energy_line = f"Raid Energy: {rem_atk:,}/{RAID_ATTACK_CAP} attacks left (resets in {rem_secs // 60}m {rem_secs % 60:02d}s)"
        else:
            energy_line = f"Raid Energy: {RAID_ATTACK_CAP}/{RAID_ATTACK_CAP} attacks available ({RAID_ATTACK_CAP} per 15 min)"
        lines = [
            f"World Boss Tier {raid_state['tier']}: {RED}{BOLD}{b}{RESET} [{animal_stats[b]['role']}]",
            f"HP: {_hp_bar(hp, mhp, width=20)} {hp:,} / {mhp:,} ({pct}%)",
            f"Total Damage Dealt: {raid_state['total_dmg']:,} across {raid_state['attacks']:,} raid(s)",
            f"World Bosses Slain: {raids_defeated:,}",
            energy_line,
            "Rewards: Coins per damage dealt + Final Blow Jackpot (Shards, Hidden/Cosmic Gems, Relics)!",
        ]
        frame("World Raid Boss", lines)
        print("Use: 'yxq raid fight [count]' or 'yxq raid <count>' (e.g. 'yxq raid 100')")
        return

    if not any(team):
        print("You need at least one animal on your team to raid!")
        return

    count = 1
    if parts[0].isdigit():
        count = int(parts[0])
    elif parts[0] in ("fight", "attack", "f"):
        if len(parts) >= 2 and parts[1].isdigit():
            count = int(parts[1])
    else:
        print("Usage: 'yxq raid [fight] [count]'")
        return

    if not admin:
        if rem_atk <= 0:
            print(f"Raid attack limit reached ({RAID_ATTACK_CAP}/{RAID_ATTACK_CAP})! Resets in {rem_secs // 60}m {rem_secs % 60:02d}s.")
            return
        count = max(1, min(rem_atk, count))
        if raid_window_start <= 0.0:
            raid_window_start = time.time()
        raid_attacks_used += count
    else:
        count = max(1, min(100_000, count))

    t0 = time.perf_counter()
    active_player_team = [(idx, animal) for idx, animal in enumerate(team, 1) if animal is not None]
    lab_boss_mult = 1.0 + research_lab.get("boss_loot", 0) * 0.15
    wealth_m = 1.0 + ascension_perks.get("wealth", 0) * 0.10

    tot_dmg = 0
    tot_coins = 0
    tot_shards = 0
    kills = 0
    relics_won: list[str] = []
    gems_won: list[str] = []

    for _ in range(count):
        pteam = _build_player_units(active_player_team)
        b_name = raid_state["boss"]
        tier = raid_state["tier"]
        b_lvl = tier * 40
        st = get_animal_stats(b_name, level_override=b_lvl, include_dup_bonus=False, for_player=False)
        g_mask, g_scale, _ = _roll_enemy_gear(True, b_lvl)
        _, str_v = _apply_gear_stat_mods(1.0, st["strength"] * (1.25 + tier * 0.20), g_mask, g_scale)
        str10 = max(1, round(str_v * 10))
        boss_hp10 = max(10, raid_state["hp"] * 10)
        boss_max10 = max(10, raid_state["max_hp"] * 10)
        eteam = [[
            1, f"[RAID T{tier}] {b_name}", b_lvl, boss_hp10, boss_max10, str10,
            animal_stats[b_name]["role"], _ANIMAL_COLOUR[b_name], g_mask, 0, g_scale, False,
        ]]

        _, _, dealt = _run_combat(
            pteam,
            eteam,
            is_instant=True,
            delay=0.0,
            is_boss=True,
            max_rounds=30,
        )
        dealt = min(raid_state["hp"], max(1, dealt))
        raid_state["hp"] -= dealt
        raid_state["total_dmg"] += dealt
        raid_state["attacks"] += 1
        tot_dmg += dealt

        dmg_coins = round(max(5, dealt * 0.01) * wealth_m * lab_boss_mult)
        tot_coins += dmg_coins

        if raid_state["hp"] <= 0:
            kills += 1
            raids_defeated += 1
            kill_coins = round(3_000 * (2 ** min(12, tier)) * wealth_m * lab_boss_mult)
            kill_shards = max(5, tier * 10)
            tot_coins += kill_coins
            tot_shards += kill_shards
            astral_shards += kill_shards

            g_type = random.choice(GEM_TYPES)
            g_tier = "cosmic" if tier >= 5 else ("hidden" if tier >= 3 else "fabled")
            gem_inventory[g_type][g_tier] += 1
            _dirty_gems_inv.add((g_type, g_tier))
            gems_won.append(f"{rarity_colours.get(g_tier, '')}{g_tier} {g_type}{RESET}")

            rel = random.choice(RELIC_IDS)
            weapons_inventory[rel] += 1
            _dirty_weapons_inv.add(rel)
            relics_won.append(rel)

            raid_state = _spawn_raid_boss(tier + 1)

    _add_coins(tot_coins, track_quest=False)
    _dirty_endgame = True
    notices: list[str] = []
    _progress_quest("raid_attack", count, notices=notices)
    _check_achievements(notices=notices)
    _save_dirty()

    elapsed = time.perf_counter() - t0
    rem_after, rem_secs_after = _refresh_raid_window()
    lines = [
        f"Raid Attacks:  {count:,}  |  Time: {elapsed:.2f}s",
        f"Damage Dealt:  {RED}{tot_dmg:,}{RESET}",
        f"Coins Earned:  +{YELLOW}{tot_coins:,}{RESET}",
    ]
    if kills > 0:
        lines.append(f"{GREEN}{BOLD}BOSSES SLAIN:  {kills:,}!{RESET}  (+{MAGENTA}{tot_shards:,} Astral Shards{RESET})")
        lines.append(f"Relics Won:    {', '.join(_format_weapon_name(r) for r in relics_won[:5])}")
        lines.append(f"Gems Won:      {', '.join(gems_won[:5])}")
    hp = raid_state["hp"]
    mhp = raid_state["max_hp"]
    lines.append(f"Current Boss:  Tier {raid_state['tier']} {raid_state['boss']} — {hp:,}/{mhp:,} HP")
    if not admin:
        lines.append(f"Raid Energy:   {rem_after:,}/{RAID_ATTACK_CAP} attacks left (resets in {rem_secs_after // 60}m {rem_secs_after % 60:02d}s)")
    frame("Raid Report", lines)
    for n in notices:
        print(n)

# ENDGAME 8: HARDCORE MUTATORS ##################################################
def yxqmutators(args: str = "") -> None:
    global _dirty_endgame
    token = args.strip().lower()
    if not token:
        cm, xm, dm = get_mutator_multipliers()
        lines = [
            f"Active Bonuses: {YELLOW}{cm:.2f}x Coins{RESET} | {CYAN}{xm:.2f}x XP{RESET} | +{round(dm * 100)}% Gear Drop",
            f"{grey}────────────────────────────────────────────────────────────────{RESET}",
        ]
        for key, m in MUTATORS.items():
            on = key in active_mutators
            mark = f"{GREEN}[ON ]{RESET}" if on else f"{grey}[OFF]{RESET}"
            lines.append(
                f"  {mark} {key:<13} ({m['name']}) — {m['desc']} "
                f"(+{round(m['coin_bonus'] * 100)}%c, +{round(m['xp_bonus'] * 100)}%XP)"
            )
        frame("Hardcore Battle Mutators", lines)
        print("Use: 'yxq mutator <name|off>' to toggle a mutator")
        return

    if token in ("off", "clear", "none"):
        active_mutators.clear()
        _dirty_endgame = True
        _save_dirty()
        print("All battle mutators disabled.")
        return

    if token not in MUTATORS:
        print(f"Unknown mutator '{token}'. Options: {', '.join(MUTATORS)}, off")
        return

    if token in active_mutators:
        active_mutators.remove(token)
        state = f"{RED}OFF{RESET}"
    else:
        active_mutators.add(token)
        state = f"{GREEN}ON{RESET}"
    _dirty_endgame = True
    _save_dirty()
    cm, xm, dm = get_mutator_multipliers()
    print(f"Mutator '{MUTATORS[token]['name']}' is now {state}! (Total: {cm:.2f}x Coins, {xm:.2f}x XP, +{round(dm * 100)}% Drop)")

# ECONOMY: SELL, SACRIFICE, DAILY, SHOP, BUY, CASH ##############################
def yxqcash() -> None:
    print(
        f"Wallet: {YELLOW}{coins:,} coins{RESET}  |  Astral Shards: {MAGENTA}{astral_shards:,}{RESET}  |  "
        f"Daily streak: {daily_streak}  |  Hunt cooldown: {get_effective_cooldown()}s"
    )

def yxqdaily() -> None:
    global daily_streak, daily_last_date, _dirty_economy
    today = date.today()
    today_str = today.isoformat()
    if daily_last_date == today_str:
        print("You already claimed your daily reward today! Come back tomorrow.")
        return

    yesterday_str = (today - timedelta(days=1)).isoformat()
    daily_streak = (daily_streak + 1) if daily_last_date == yesterday_str else 1
    daily_last_date = today_str
    wealth_m = 1.0 + ascension_perks.get("wealth", 0) * 0.10
    reward = round((200 + min(daily_streak, 30) * 25) * wealth_m)
    _dirty_economy = True

    notices: list[str] = []
    _add_coins(reward, notices=notices)
    _check_achievements(notices=notices)
    _save_dirty()

    print(f"Daily claimed! +{YELLOW}{reward:,} coins{RESET} (Daily Streak: {daily_streak})")
    for n in notices:
        print(n)

def _sell_or_sacrifice(args: str, mode: str) -> None:
    parts = args.strip().lower().split()
    if not parts:
        print(f"Usage: 'yxq {mode} <animal|rarity|all> [amount]'")
        return

    target = parts[0]
    qty_limit: int | None = None
    if len(parts) >= 2:
        if not parts[1].isdigit() or int(parts[1]) <= 0:
            print("Amount must be a positive whole number.")
            return
        qty_limit = int(parts[1])

    to_process: list[tuple[str, int]] = []

    if target == "all":
        for a, c in zoo.items():
            if c > 1:
                to_process.append((a, c - 1))
    elif target in animals_by_rarity:
        for a in animals_by_rarity[target]:
            if zoo[a] > 1:
                to_process.append((a, zoo[a] - 1))
    elif target in _ANIMAL_LOWER:
        animal = _ANIMAL_LOWER[target]
        owned = zoo[animal]
        min_keep = 1 if animal in team else 0
        available = owned - min_keep
        if available <= 0:
            if animal in team and owned == 1:
                print(f"Cannot {mode} your only {animal} while it is on your team!")
            else:
                print(f"You don't have any {animal} to {mode}.")
            return
        amt = available if qty_limit is None else min(qty_limit, available)
        if qty_limit is not None and qty_limit > available:
            print(f"You can only {mode} up to {available} {animal}.")
            return
        to_process.append((animal, amt))
    else:
        print(f"Unknown target '{target}'. Use an animal name, rarity, or 'all'.")
        return

    if not to_process:
        print(f"No duplicate animals available to {mode} (at least 1 of each is kept for 'all'/rarity).")
        return

    wealth_m = 1.0 + ascension_perks.get("wealth", 0) * 0.10
    lab_xp_m = 1.0 + research_lab.get("xp_boost", 0) * 0.10

    total_count = 0
    total_coins = 0
    total_xp = 0
    level_ups: list[str] = []

    for animal, amt in to_process:
        rarity = _ANIMAL_RARITY[animal]
        zoo[animal] -= amt
        _dirty_zoo.add(animal)
        total_count += amt
        if mode == "sell":
            total_coins += round(SELL_VALUES[rarity] * amt * wealth_m)
        else:
            gained = round(SACRIFICE_XP[rarity] * amt * lab_xp_m)
            total_xp += gained
            old_l, new_l, _, _ = _add_animal_xp(animal, gained)
            if new_l > old_l:
                level_ups.append(f"{_ANIMAL_COLOUR[animal]}{animal}{RESET} (Lvl {old_l} ➝ {new_l})")

    notices: list[str] = []
    if mode == "sell":
        _add_coins(total_coins, notices=notices)
        print(f"Sold {total_count:,} animal(s) for {YELLOW}{total_coins:,} coins{RESET}!")
    else:
        print(f"Sacrificed {total_count:,} animal(s) for {CYAN}{total_xp:,} total XP{RESET}!")
        if level_ups:
            print("Level ups: " + ", ".join(level_ups[:10]) + ("..." if len(level_ups) > 10 else ""))

    _progress_quest("sell_or_sac", total_count, notices=notices)
    _check_achievements(notices=notices)
    for n in notices:
        print(n)
    _save_dirty()

def _cooldown_upgrade_cost() -> int:
    return 500 * (2 ** cooldown_level)

def _bulk_hunt_upgrade_cost() -> int:
    return 2_000 * (2 ** bulk_hunt_level)

def _bulk_battle_upgrade_cost() -> int:
    return 2_000 * (2 ** bulk_battle_level)

def yxqshop() -> None:
    cd_str = (
        f"MAX ({get_effective_cooldown()}s)"
        if cooldown_level >= MAX_COOLDOWN_LEVEL
        else f"{_cooldown_upgrade_cost():,} coins (Lv.{cooldown_level}/{MAX_COOLDOWN_LEVEL} → {round(get_effective_cooldown() - 0.2, 1)}s)"
    )
    bh_str = (
        f"MAX ({get_max_bulk_hunt()}/hunt)"
        if bulk_hunt_level >= MAX_BULK_HUNT_LEVEL
        else f"{_bulk_hunt_upgrade_cost():,} coins (Lv.{bulk_hunt_level}/{MAX_BULK_HUNT_LEVEL}: {get_max_bulk_hunt()} → {min(100, (bulk_hunt_level + 1) * 10)})"
    )
    bb_str = (
        f"MAX ({get_max_bulk_battle()}/battle)"
        if bulk_battle_level >= MAX_BULK_BATTLE_LEVEL
        else f"{_bulk_battle_upgrade_cost():,} coins (Lv.{bulk_battle_level}/{MAX_BULK_BATTLE_LEVEL}: {get_max_bulk_battle()} → {min(100, (bulk_battle_level + 1) * 10)})"
    )
    lines = [
        f"Wallet: {YELLOW}{coins:,} coins{RESET}",
        f"{grey}────────────────────────────────────────────────────────────{RESET}",
        f"{BOLD}Upgrades & Boxes:{RESET}",
        f"  cooldown    - Hunt Cooldown (-0.2s) : {cd_str}",
        f"  bulk_hunt   - Bulk Hunt Limit       : {bh_str}",
        f"  bulk_battle - Bulk Battle Limit     : {bb_str}",
        "  lootbox     - Mystery Gem Box       : 400 coins (Common–Mythic gem)",
        "  premium_box - Mythic Gem Box        : 2,500 coins (Epic–Fabled gem)",
        f"{grey}────────────────────────────────────────────────────────────{RESET}",
        f"{BOLD}Battle Gear (Base Weapons — combine in 'yxq forge' into Relics!):{RESET}",
    ]
    for wid in BASE_WEAPON_IDS:
        w = WEAPONS[wid]
        lines.append(f"  {wid:<15} ({w['alias']:<6}) - {w['price']:,}c | {w['desc']}")
    frame("YxqShop", lines)
    print("Use: 'yxq buy <item> [qty]'")

def yxqbuy(args: str = "") -> None:
    global coins, cooldown_level, bulk_hunt_level, bulk_battle_level, _dirty_economy, _dirty_endgame
    parts = args.strip().lower().split()
    if not parts:
        yxqshop()
        return

    item = parts[0]
    qty = 1
    if len(parts) >= 2:
        if not parts[1].isdigit() or int(parts[1]) <= 0:
            print("Quantity must be a positive whole number.")
            return
        qty = int(parts[1])

    if item == "cooldown":
        if cooldown_level >= MAX_COOLDOWN_LEVEL:
            print("Hunt cooldown is already at maximum level!")
            return
        cost = _cooldown_upgrade_cost()
        if coins < cost:
            print(f"Not enough coins! Need {cost:,}, you have {coins:,}.")
            return
        coins -= cost
        cooldown_level += 1
        _dirty_economy = True
        _save_dirty()
        print(f"Upgraded hunt cooldown to {GREEN}{get_effective_cooldown()}s{RESET} for {cost:,} coins!")
        return

    if item in ("bulk_hunt", "bulkhunt"):
        if bulk_hunt_level >= MAX_BULK_HUNT_LEVEL:
            print(f"Bulk Hunt is already at maximum level ({get_max_bulk_hunt()} hunts)!")
            return
        bought = 0
        total_cost = 0
        for _ in range(qty):
            if bulk_hunt_level >= MAX_BULK_HUNT_LEVEL:
                break
            cost = _bulk_hunt_upgrade_cost()
            if coins < cost:
                break
            coins -= cost
            bulk_hunt_level += 1
            total_cost += cost
            bought += 1
        if bought == 0:
            need = _bulk_hunt_upgrade_cost()
            print(f"Not enough coins! Need {need:,}, you have {coins:,}.")
            return
        _dirty_economy = True
        _dirty_endgame = True
        _save_dirty()
        print(
            f"Upgraded Bulk Hunt to {GREEN}Lv.{bulk_hunt_level} ({get_max_bulk_hunt()} hunts){RESET} "
            f"for {total_cost:,} coins!"
        )
        return

    if item in ("bulk_battle", "bulkbattle"):
        if bulk_battle_level >= MAX_BULK_BATTLE_LEVEL:
            print(f"Bulk Battle is already at maximum level ({get_max_bulk_battle()} battles)!")
            return
        bought = 0
        total_cost = 0
        for _ in range(qty):
            if bulk_battle_level >= MAX_BULK_BATTLE_LEVEL:
                break
            cost = _bulk_battle_upgrade_cost()
            if coins < cost:
                break
            coins -= cost
            bulk_battle_level += 1
            total_cost += cost
            bought += 1
        if bought == 0:
            need = _bulk_battle_upgrade_cost()
            print(f"Not enough coins! Need {need:,}, you have {coins:,}.")
            return
        _dirty_economy = True
        _dirty_endgame = True
        _save_dirty()
        print(
            f"Upgraded Bulk Battle to {GREEN}Lv.{bulk_battle_level} ({get_max_bulk_battle()} battles){RESET} "
            f"for {total_cost:,} coins!"
        )
        return

    if item in ("lootbox", "premium_box"):
        unit_price = 400 if item == "lootbox" else 2500
        total_cost = unit_price * qty
        if coins < total_cost:
            print(f"Not enough coins! Need {total_cost:,}, you have {coins:,}.")
            return
        coins -= total_cost
        _dirty_economy = True

        tiers = ("common", "uncommon", "rare", "epic", "mythic") if item == "lootbox" else ("epic", "mythic", "legendary", "fabled")
        weights = (0.45, 0.30, 0.15, 0.08, 0.02) if item == "lootbox" else (0.50, 0.32, 0.14, 0.04)
        got: Counter[tuple[str, str]] = Counter()
        for _ in range(qty):
            gtype = random.choice(GEM_TYPES)
            tier = random.choices(tiers, weights=weights, k=1)[0]
            gem_inventory[gtype][tier] += 1
            _dirty_gems_inv.add((gtype, tier))
            got[(gtype, tier)] += 1

        summary = ", ".join(
            f"{c}x {rarity_colours.get(t, '')}{t} {gt}{RESET}"
            for (gt, t), c in got.items()
        )
        _save_dirty()
        print(f"Opened {qty}x {item} for {total_cost:,} coins → Got: {summary}!")
        return

    wid = _WEAPON_LOOKUP.get(item)
    if wid is not None:
        w = WEAPONS[wid]
        if w.get("absolute"):
            print(f"{w['name']} is an Absolute Weapon and can only be earned by clearing Tower Floor {MAX_TOWER_FLOOR}!")
            return
        if w["relic"]:
            print(f"{w['name']} is a Relic and cannot be bought — craft it in 'yxq forge'!")
            return
        total_cost = w["price"] * qty
        if coins < total_cost:
            print(f"Not enough coins! Need {total_cost:,}, you have {coins:,}.")
            return
        coins -= total_cost
        weapons_inventory[wid] += qty
        _dirty_economy = True
        _dirty_weapons_inv.add(wid)
        _save_dirty()
        print(f"Bought {qty}x {_format_weapon_name(wid)} for {total_cost:,} coins! Equip with 'yxq equip <1-3> {w['alias']}'.")
        return

    print(f"Unknown shop item '{item}'. Type 'yxq shop' to view items.")

# WEAPONS / GEAR ################################################################
def yxqweapons() -> None:
    lines = ["Equipped Gear:"]
    for idx, wid in enumerate(equipped_weapons, 1):
        if wid:
            w = WEAPONS[wid]
            lines.append(f"Slot {idx}: {_format_weapon_name(wid)} ({w['desc']})")
        else:
            lines.append(f"Slot {idx}: [ None ]")
    lines.append(f"{grey}────────────────────────────────────────────────────────────{RESET}")
    lines.append("Owned Gear:")
    any_owned = False
    for wid, w in WEAPONS.items():
        cnt = weapons_inventory[wid]
        if cnt > 0:
            any_owned = True
            lines.append(f"  {_format_weapon_name(wid):<28} ({w['alias']:<9}) x{cnt:,} | {w['desc']}")
    if not any_owned:
        lines.append(f"  {grey}None in inventory (win battles, visit 'yxq shop', or craft Relics in 'yxq forge'){RESET}")
    frame("YxqGear", lines)
    print("Use: 'yxq equip <1-3> <weapon|clear>' | 'yxq forge' to upgrade & craft Relics")

def yxqequip(args: str = "") -> None:
    global _dirty_weapons_eq
    parts = args.strip().lower().split(maxsplit=1)
    if len(parts) < 2 or not parts[0].isdigit() or int(parts[0]) not in (1, 2, 3):
        print("Use: 'yxq equip <1-3> <weapon|clear>' (e.g. 'yxq equip 1 fang')")
        return

    slot_idx = int(parts[0]) - 1
    target = parts[1].strip()

    if target == "clear":
        old = equipped_weapons[slot_idx]
        if not old:
            print(f"Slot {slot_idx + 1} has no gear equipped.")
            return
        equipped_weapons[slot_idx] = None
        weapons_inventory[old] += 1
        _dirty_weapons_inv.add(old)
        _dirty_weapons_eq = True
        _save_dirty()
        print(f"Unequipped {_format_weapon_name(old)} from Slot {slot_idx + 1}.")
        return

    wid = _WEAPON_LOOKUP.get(target)
    if not wid:
        print(f"Unknown weapon '{target}'. Type 'yxq weapons' to see available gear.")
        return

    if weapons_inventory[wid] <= 0:
        print(f"You don't own a {WEAPONS[wid]['name']} in your inventory!")
        return

    old = equipped_weapons[slot_idx]
    if old:
        weapons_inventory[old] += 1
        _dirty_weapons_inv.add(old)

    weapons_inventory[wid] -= 1
    equipped_weapons[slot_idx] = wid
    _dirty_weapons_inv.add(wid)
    _dirty_weapons_eq = True
    _save_dirty()
    print(f"Equipped {_format_weapon_name(wid)} to Slot {slot_idx + 1}!")

# MINI-GAMES (COINFLIP, SLOTS, BLACKJACK) #######################################
def _parse_bet(token: str) -> int | None:
    t = token.strip().lower()
    if t == "all":
        if coins <= 0:
            print("You have no coins to bet!")
            return None
        return coins
    if not t.isdigit() or int(t) <= 0:
        print("Bet must be a positive number or 'all'.")
        return None
    bet = int(t)
    if bet > coins:
        print(f"Not enough coins! You have {coins:,}.")
        return None
    return bet

def yxqcf(args: str = "") -> None:
    global coins, _dirty_economy
    parts = args.strip().lower().split()
    if not parts:
        print("Usage: 'yxq cf <amount|all> [heads|tails]'")
        return
    bet = _parse_bet(parts[0])
    if bet is None:
        return
    choice = "heads"
    if len(parts) >= 2:
        if parts[1] in ("h", "heads"):
            choice = "heads"
        elif parts[1] in ("t", "tails"):
            choice = "tails"
        else:
            print("Choose 'heads' (h) or 'tails' (t).")
            return

    coins -= bet
    _dirty_economy = True
    result = random.choice(("heads", "tails"))
    notices: list[str] = []
    if result == choice:
        _add_coins(bet * 2, notices=notices)
        print(f"Coin landed on {BOLD}{result}{RESET}! You won {GREEN}+{bet:,} coins{RESET} (Balance: {coins:,})")
    else:
        print(f"Coin landed on {BOLD}{result}{RESET}! You lost {RED}-{bet:,} coins{RESET} (Balance: {coins:,})")
    _check_achievements(notices=notices)
    for n in notices:
        print(n)
    _save_dirty()

def yxqslots(args: str = "") -> None:
    global coins, _dirty_economy
    parts = args.strip().lower().split()
    if not parts:
        print("Usage: 'yxq slots <amount|all>'")
        return
    bet = _parse_bet(parts[0])
    if bet is None:
        return

    coins -= bet
    _dirty_economy = True
    symbols = ("🍒", "🍋", "🔔", "💎", "7️⃣")
    weights = (0.35, 0.30, 0.20, 0.10, 0.05)
    roll = random.choices(symbols, weights=weights, k=3)
    print(f"[ {roll[0]} | {roll[1]} | {roll[2]} ]")

    notices: list[str] = []
    if roll[0] == roll[1] == roll[2]:
        mult = 10 if roll[0] == "7️⃣" else (7 if roll[0] == "💎" else 4)
        payout = bet * mult
        _add_coins(payout, notices=notices)
        print(f"{YELLOW}{BOLD}JACKPOT ({mult}x)!{RESET} Won {GREEN}+{payout - bet:,} coins{RESET} (Balance: {coins:,})")
    elif len(set(roll)) == 2:
        payout = round(bet * 1.5)
        _add_coins(payout, notices=notices)
        print(f"Nice pair (1.5x)! Won {GREEN}+{payout - bet:,} coins{RESET} (Balance: {coins:,})")
    else:
        print(f"No match. Lost {RED}-{bet:,} coins{RESET} (Balance: {coins:,})")
    _check_achievements(notices=notices)
    for n in notices:
        print(n)
    _save_dirty()

def _bj_score(hand: list[str]) -> int:
    total = 0
    aces = 0
    for card in hand:
        if card == "A":
            total += 11
            aces += 1
        elif card in ("K", "Q", "J"):
            total += 10
        else:
            total += int(card)
    while total > 21 and aces > 0:
        total -= 10
        aces -= 1
    return total

def _bj_finish(game: dict, notices: list[str]) -> None:
    global coins, _dirty_economy, _bj_game
    bet = game["bet"]
    p_hand = game["p_hand"]
    d_hand = game["d_hand"]
    ranks = game["deck"]
    p_val = _bj_score(p_hand)

    if p_val > 21:
        print(f"Your hand: {', '.join(p_hand)} ({p_val}) — BUST! Lost {RED}-{bet:,} coins{RESET} (Balance: {coins:,})")
    else:
        while _bj_score(d_hand) < 17:
            d_hand.append(ranks.pop())
        d_val = _bj_score(d_hand)
        print(f"Final — You: {', '.join(p_hand)} ({p_val}) | Dealer: {', '.join(d_hand)} ({d_val})")
        if d_val > 21 or p_val > d_val:
            _add_coins(bet * 2, notices=notices)
            print(f"You win {GREEN}+{bet:,} coins{RESET}! (Balance: {coins:,})")
        elif p_val == d_val:
            _add_coins(bet, track_quest=False)
            print(f"Push! Your {bet:,} coins were returned. (Balance: {coins:,})")
        else:
            print(f"Dealer wins! Lost {RED}-{bet:,} coins{RESET}. (Balance: {coins:,})")

    _bj_game = None
    _check_achievements(notices=notices)
    for n in notices:
        print(n)
    _save_dirty()


def _bj_step(move: str) -> None:
    global coins, _dirty_economy, _bj_game
    if _bj_game is None:
        return
    game = _bj_game
    p_hand = game["p_hand"]
    d_hand = game["d_hand"]
    ranks = game["deck"]
    notices: list[str] = []

    if move in ("d", "double", "dd"):
        if len(p_hand) != 2:
            print("You can only double down on your opening 2-card hand! Type 'hit' (h) or 'stand' (s).")
            return
        if coins < game["bet"]:
            print(f"Not enough coins to double down (need {game['bet']:,}, have {coins:,})! Type 'hit' (h) or 'stand' (s).")
            return
        coins -= game["bet"]
        game["bet"] *= 2
        _dirty_economy = True
        p_hand.append(ranks.pop())
        print(f"Doubled down! New bet: {YELLOW}{game['bet']:,} coins{RESET}")
        _bj_finish(game, notices)
        return

    if move in ("h", "hit"):
        p_hand.append(ranks.pop())
        p_val = _bj_score(p_hand)
        if p_val >= 21:
            _bj_finish(game, notices)
        else:
            print(f"Your hand: {', '.join(p_hand)} ({p_val}) | Dealer shows: {d_hand[0]}, ?")
            print("Type 'hit' (h) or 'stand' (s)!")
            _save_dirty()
        return

    # stand
    _bj_finish(game, notices)


def yxqbj(args: str = "") -> None:
    global coins, _dirty_economy, _bj_game
    parts = args.strip().lower().split()
    if not parts:
        print("Usage: 'yxq bj <amount|all>'")
        return
    bet = _parse_bet(parts[0])
    if bet is None:
        return

    coins -= bet
    _dirty_economy = True

    ranks = ["2", "3", "4", "5", "6", "7", "8", "9", "10", "J", "Q", "K", "A"] * 4
    random.shuffle(ranks)
    p_hand = [ranks.pop(), ranks.pop()]
    d_hand = [ranks.pop(), ranks.pop()]
    notices: list[str] = []

    if _bj_score(p_hand) == 21:
        payout = int(bet * 2.5)
        _add_coins(payout, notices=notices)
        print(f"Your hand: {', '.join(p_hand)} (21) | Dealer: {', '.join(d_hand)} ({_bj_score(d_hand)})")
        print(f"{YELLOW}{BOLD}BLACKJACK!{RESET} Won {GREEN}+{payout - bet:,} coins{RESET} (Balance: {coins:,})")
        _check_achievements(notices=notices)
        for n in notices:
            print(n)
        _save_dirty()
        return

    _bj_game = {"bet": bet, "p_hand": p_hand, "d_hand": d_hand, "deck": ranks}
    if SERVER_MODE:
        p_val = _bj_score(p_hand)
        can_dd = " | 'double' (d)" if coins >= bet else ""
        print(f"Your hand: {', '.join(p_hand)} ({p_val}) | Dealer shows: {d_hand[0]}, ?")
        print(f"Type 'hit' (h) or 'stand' (s){can_dd}!")
        _save_dirty()
        return

    while _bj_game is not None:
        p_val = _bj_score(p_hand)
        can_dd = " / Double (d)" if (len(p_hand) == 2 and coins >= _bj_game["bet"]) else ""
        print(f"Your hand: {', '.join(p_hand)} ({p_val}) | Dealer shows: {d_hand[0]}, ?")
        try:
            move = input(f"Hit (h) / Stand (s){can_dd}? ").strip().lower()
        except (EOFError, KeyboardInterrupt):
            move = "s"
        if move in ("h", "hit", "s", "stand", "d", "double", "dd"):
            _bj_step(move)
        else:
            print("Type 'h' to hit, 's' to stand, or 'd' to double down.")

# GEMS: INV, USE, UNEQUIP, FUSE (WITH OVERCLOCK & BULK FUSE) ####################
def yxqinv() -> None:
    lines = ["Equipped:"]
    for gtype, icon, label, purpose in _GEM_META:
        eq = equipped_gems[gtype]
        if eq:
            tier = eq["tier"]
            colour = rarity_colours.get(tier, "")
            max_u = gem_stats[tier]["uses"]
            lines.append(f"{colour}{icon} {label}{RESET} ({purpose}): {colour}{tier}{RESET} ({eq['uses']}/{max_u} uses)")
        else:
            lines.append(f"{icon} {label} ({purpose}): None")
    lines.append("-----------------..")
    for gtype, icon, label, _purpose in _GEM_META:
        lines.append(f"{icon} {label} Gems:")
        inv = gem_inventory[gtype]
        found = False
        for tier, stats in gem_stats.items():
            count = inv[tier]
            if count > 0:
                found = True
                colour = rarity_colours.get(tier, "")
                lines.append(f"  {colour}{tier.capitalize():<10}{RESET}: {count:,} ({stats['uses']} uses)")
        if not found:
            lines.append(f"  {grey}None{RESET}")
    sys.stdout.write(
        render_frame("YxqI", lines)
        + "\nUse: 'yxq use <type> <tier>' | 'yxq unequip <type>' | 'yxq fuse <type> <tier> [qty|all]' | 'yxq shrine'\n"
    )

def _refund_equipped_gem(gtype: str) -> str:
    global _dirty_gems_eq
    eq = equipped_gems[gtype]
    if not eq:
        return ""
    tier = eq["tier"]
    uses = eq["uses"]
    max_u = gem_stats[tier]["uses"]
    equipped_gems[gtype] = None
    _dirty_gems_eq = True

    if uses >= max_u:
        gem_inventory[gtype][tier] += 1
        _dirty_gems_inv.add((gtype, tier))
        return f"Returned unused {tier} {gtype} gem to inventory."
    refund = max(1, round(gem_stats[tier]["value"] * (uses / max_u) * 0.5))
    _add_coins(refund, track_quest=False)
    return f"Salvaged remaining {uses}/{max_u} uses of {tier} {gtype} gem for {YELLOW}{refund:,} coins{RESET}."

def yxquse(args: str = "") -> None:
    global _dirty_gems_eq
    parts = args.strip().lower().split()

    if len(parts) < 2 or parts[0] not in GEM_TYPES:
        print("Use: 'yxq use <diamond|heart|star> <tier>' to equip a gem")
        return

    g_type, tier = parts[0], parts[1]
    if tier not in gem_stats:
        print(f"Invalid tier! Options: {', '.join(GEM_TIERS)}")
        return

    if gem_inventory[g_type][tier] <= 0:
        print(f"You don't have a {tier} {g_type} gem!")
        return

    if equipped_gems[g_type] is not None:
        print(_refund_equipped_gem(g_type))

    gem_inventory[g_type][tier] -= 1
    max_uses = gem_stats[tier]["uses"]
    equipped_gems[g_type] = {"tier": tier, "uses": max_uses}
    _dirty_gems_inv.add((g_type, tier))
    _dirty_gems_eq = True

    colour = rarity_colours.get(tier, "")
    print(f"Equipped {colour}{tier} {g_type}{RESET} gem ({max_uses}/{max_uses} uses)")
    _save_dirty()

def yxqunequip(args: str = "") -> None:
    g_type = args.strip().lower()
    if g_type not in GEM_TYPES:
        print("Use: 'yxq unequip <diamond|heart|star>'")
        return
    if equipped_gems[g_type] is None:
        print(f"No {g_type} gem is currently equipped.")
        return
    msg = _refund_equipped_gem(g_type)
    _save_dirty()
    print(msg)

def yxqfuse(args: str = "") -> None:
    parts = args.strip().lower().split()
    if len(parts) < 2 or parts[0] not in GEM_TYPES:
        print("Use: 'yxq fuse <diamond|heart|star> <tier> [count|all]' (3→1 up to Fabled; 10→1 Overclock to Hidden/Cosmic)")
        return

    g_type, tier = parts[0], parts[1]
    if tier not in gem_stats:
        print(f"Invalid tier! Options: {', '.join(GEM_TIERS[:-1])}")
        return
    idx = GEM_TIERS.index(tier)
    if idx >= len(GEM_TIERS) - 1:
        print("Cosmic is already the highest gem tier!")
        return

    ratio = 10 if tier in ("fabled", "hidden") else 3
    owned = gem_inventory[g_type][tier]
    max_fusions = owned // ratio
    if max_fusions <= 0:
        print(f"You need {ratio} {tier} {g_type} gems to fuse (you have {owned:,}).")
        return

    fusions = 1
    if len(parts) >= 3:
        if parts[2] == "all":
            fusions = max_fusions
        elif parts[2].isdigit() and int(parts[2]) > 0:
            fusions = min(max_fusions, int(parts[2]))
        else:
            print("Count must be a positive number or 'all'.")
            return

    next_tier = GEM_TIERS[idx + 1]
    used = fusions * ratio
    gem_inventory[g_type][tier] -= used
    gem_inventory[g_type][next_tier] += fusions
    _dirty_gems_inv.add((g_type, tier))
    _dirty_gems_inv.add((g_type, next_tier))
    _save_dirty()

    c1 = rarity_colours.get(tier, "")
    c2 = rarity_colours.get(next_tier, "")
    tag = " [OVERCLOCK]" if ratio == 10 else ""
    print(f"Fused{tag} {used:,}x {c1}{tier} {g_type}{RESET} ➝ {fusions:,}x {c2}{next_tier} {g_type}{RESET}!")
    _progress_quest("fuse_gems", fusions)

# IN-GAME GUIDE BOOK (NO HIDDEN MECHANICS, NO SPOILERS) #########################
_GUIDE_CHAPTERS = {
    "basics": (
        "Guide: Basics & Economy",
        (
            f"{BOLD}Hunting & Your Zoo:{RESET}",
            "  • Use 'yxq hunt' (h) to catch wild animals. Each catch adds to your Zoo",
            "    and permanently builds your species Mastery counter.",
            "  • Catching duplicates of an animal grants a passive stat bonus (+0.5% per",
            "    duplicate, capped at +25%) that makes your team stronger in combat.",
            f"{BOLD}Coins, Selling & Sacrificing:{RESET}",
            "  • 'yxq daily' awards daily coins that scale with consecutive login days.",
            "  • 'yxq sell <target>' converts spare duplicates into coins; 'yxq sac <target>'",
            "    converts duplicates directly into XP for those animals.",
            "  • Buy hunt cooldown, Bulk Hunt / Bulk Battle upgrades (up to 100),",
            "    lootboxes, and battle weapons in 'yxq shop'.",
            f"{BOLD}Quality-of-Life Automation:{RESET}",
            "  • In 'yxq settings', configure 'auto_sell' (automatically sells low-tier",
            "    duplicate catches) and 'auto_fuse' (automatically fuses spare gems).",
        ),
    ),
    "gems": (
        "Guide: Gems, Overclocking & Shrines",
        (
            f"{BOLD}Gem Types:{RESET}",
            "  • ♦ Diamond Gems: Increase how many animals you catch per hunt.",
            "  • ♥ Heart Gems:   Boost your luck for finding rarer animals.",
            "  • ★ Star Gems:    Multiply battle XP, coin payouts, and loot odds.",
            f"{BOLD}Fusion & Overclocking:{RESET}",
            "  • Fuse 3 identical gems into 1 gem of the next tier with 'yxq fuse'.",
            "  • High-tier Fabled gems can be Overclocked (10 → 1) into even stronger",
            "    endgame tiers for massive hunting and battle multipliers.",
            f"{BOLD}Permanent Shrines:{RESET}",
            "  • Overflowing with gems? Donate them via 'yxq shrine donate' to level up",
            "    permanent Diamond, Heart, and Star Shrines that work even with no gems equipped.",
        ),
    ),
    "combat": (
        "Guide: Combat & Roles",
        (
            f"{BOLD}How Battles Flow:{RESET}",
            "  • Battles pit your 3-animal team against 3 enemy animals (or a powerful Boss",
            "    every 10th victory). Every 3rd turn an animal acts, it unleashes its Role Skill!",
            f"{BOLD}The Five Roles:{RESET}",
            "  • Attacker:  High STR & 20% crit rate (1.5x); Power Strike deals heavy burst.",
            "  • Balanced:  Even stats; self-heals each turn and Harmony heals the whole team.",
            "  • Tank:      High HP & draws 2.5x aggro; Fortify Bash restores 15% max HP.",
            "  • Defender:  Takes 20% less damage; Shield Slam deals solid damage + self-heal.",
            "  • Speedster: 15% dodge chance & boosts your side's turn priority (+10% each);",
            "               Double Strike hits twice on its skill turn.",
            f"{BOLD}Difficulty & Hardcore Mutators:{RESET}",
            "  • Higher difficulty ('yxq set difficulty hard') and optional Hardcore Mutators",
            "    ('yxq mutators') make enemies tougher in exchange for huge Coin, XP, and Drop boosts.",
        ),
    ),
    "team": (
        "Guide: Team-Building Principles",
        (
            f"{BOLD}1. Understand Slot Positioning (Aggro):{RESET}",
            "  • Enemies target Slot 1 about 50% of the time, and Slots 2 & 3 about 25% each.",
            "  • Put your sturdiest or most evasive fighter in Slot 1, and protect fragile",
            "    damage-dealers in Slots 2 and 3. (Tanks draw extra aggro from any slot!)",
            f"{BOLD}2. Pick a Clear Strategy:{RESET}",
            "  • Tempo / Turn-Priority: Stacking Speedsters increases how often your team acts",
            "    first, letting you overwhelm enemies before they can retaliate.",
            "  • Frontline + Carry: Pairing a Tank or Defender in Slot 1 with high-damage",
            "    Attackers or Balanced healers creates reliable, steady wins.",
            "  • Sustain / Attrition: Combining Balanced healing, defensive gear, and",
            "    lifesteal shines in long fights and against high-HP Bosses.",
            f"{BOLD}3. Match Weapons to Roles:{RESET}",
            "  • Fast multi-hitters love on-hit effects (like Venom, Lifesteal, or Splash).",
            "  • High-crit fighters benefit most from crit-boosting or execute weapons.",
            "  • Frontliners get maximum value from Max HP, Dodge, or Thorns gear.",
            f"{BOLD}4. Invest in Growth:{RESET}",
            "  • Higher-rarity animals start with stronger base stats, and leveling + duplicate",
            "    bonuses (+25% max) + Mastery + Awakening multiply every stat point.",
            "  • Experiment with roles and Relics — different modes (Normal, Tower, Raids)",
            "    reward different combinations!",
        ),
    ),
    "gear": (
        "Guide: Weapons, Forge & Relics",
        (
            f"{BOLD}Base Weapons:{RESET}",
            "  • Buy weapons in 'yxq shop' or earn them as battle drops, then equip them to",
            "    team Slots 1–3 with 'yxq equip <slot> <weapon>'.",
            f"{BOLD}The Forge (Upgrading Gear):{RESET}",
            "  • Merge duplicate weapons + coins in 'yxq forge upgrade <weapon>' to enhance",
            "    a weapon up to +50. Each +1 adds +2% power (up to 2.0x effectiveness at +50!).",
            f"{BOLD}Crafting Relics & Absolute Weapons:{RESET}",
            "  • Fuse 50 copies each of two paired base weapons + 100,000 coins in 'yxq forge relic'",
            "    (supports crafting multiple at once) to create a dual-passive Relic.",
            "  • Conquer Abyss Tower Floor 100 to claim 1 of 3 exclusive Absolute Weapons,",
            "    stronger than any Relic with triple effects and +25% bonus scaling!",
        ),
    ),
    "endgame": (
        "Guide: Late-Game Systems",
        (
            f"{BOLD}Ascension ('yxq ascend'):{RESET}",
            "  • Reset your Zoo, Coins, and Levels to earn Astral Shards for permanent perks",
            "    (extra hunt catches, luck, team power, wealth, and keeping equipped gear).",
            f"{BOLD}Mastery & Research Lab ('yxq mastery', 'yxq lab'):{RESET}",
            "  • Lifetime catches unlock Bronze/Silver/Gold/Celestial Mastery (+stats & Zoo Pts).",
            "  • Spend surplus millions/trillions of coins in the infinite Research Lab.",
            f"{BOLD}Animal Awakening ('yxq awaken'):{RESET}",
            "  • At Lv.250+ with rarity-scaled duplicates and 10M coins, Awaken an animal for",
            "    higher level scaling, a stronger 3-turn skill, and a brand-new role passive.",
            f"{BOLD}Abyss Tower & World Raids ('yxq tower', 'yxq raid'):{RESET}",
            "  • Climb up to Tower Floor 100 for +0.5% permanent all-stat bonuses per 10 floors",
            "    (+5.0% max) and 1 of 3 exclusive Absolute Weapons upon clearing Floor 100.",
            "  • Battle persistent World Raid Bosses (100 attacks every 15 minutes) for tiered loot.",
        ),
    ),
}

def yxqguide(args: str = "") -> None:
    topic = args.strip().lower()
    if not topic:
        lines = [
            "Welcome to the Adventurer's Guide Book!",
            f"{grey}──────────────────────────────────────────────────────{RESET}",
            "  yxq guide basics   — Hunting, Zoo, Economy, & Automation",
            "  yxq guide gems     — Gem Types, Overclocking, & Shrines",
            "  yxq guide combat   — Battle Flow, Roles, & Mutators",
            "  yxq guide team     — How to Build a Strong Team",
            "  yxq guide gear     — Weapons, Forge Upgrading, & Relics",
            "  yxq guide endgame  — Ascension, Mastery, Lab, Awaken, Tower, Raids",
        ]
        frame("YxqGuide", lines)
        return

    chapter = _GUIDE_CHAPTERS.get(topic)
    if not chapter:
        print(f"Unknown guide chapter '{topic}'. Topics: {', '.join(_GUIDE_CHAPTERS)}")
        return
    title, lines = chapter
    frame(title, lines)

# QUESTS, ACHIEVEMENTS, SETTINGS, STATS #########################################
def yxqquests() -> None:
    _ensure_daily_quests()
    lines = [f"Date: {quests_date}"]
    lines.append(f"{grey}────────────────────────────────────────────{RESET}")
    for q in daily_quests:
        status = f"{GREEN}✓ DONE{RESET}" if q["claimed"] else f"{q['progress']}/{q['target']}"
        gtype, tier = q["reward_gem"].split(":", 1)
        g_col = rarity_colours.get(tier, "")
        q_label = _QUEST_LABELS.get((q["qtype"], q["target"]), f"{q['qtype']} ({q['target']:,})")
        lines.append(f"{q['slot']}. {q_label} [{status}]")
        lines.append(f"   Reward: {YELLOW}{q['reward_coins']:,} coins{RESET} + {g_col}{tier} {gtype}{RESET} gem")
    frame("Daily Quests", lines)

def yxqachievements() -> None:
    lines = [f"Unlocked: {len(unlocked_achievements)}/{len(ACHIEVEMENTS)}"]
    lines.append(f"{grey}──────────────────────────────────────────────────{RESET}")
    for ach_id, title, desc, r_coins, r_gem in ACHIEVEMENTS:
        done = ach_id in unlocked_achievements
        mark = f"{GREEN}★{RESET}" if done else f"{grey}☆{RESET}"
        gem_txt = ""
        if r_gem:
            gt, tr = r_gem.split(":", 1)
            gem_txt = f" + {rarity_colours.get(tr, '')}{tr} {gt}{RESET}"
        lines.append(f"{mark} {BOLD}{title:<18}{RESET} - {desc} ({YELLOW}{r_coins:,}c{RESET}{gem_txt})")
    frame("Achievements", lines)

def yxqsettings(args: str = "") -> None:
    global _dirty_settings
    parts = args.strip().lower().split()
    if not parts:
        lines = [
            f"battle_speed : {CYAN}{settings['battle_speed']}{RESET}  (normal | fast | instant)",
            f"difficulty   : {CYAN}{settings['difficulty']}{RESET}  (easy | normal | hard)",
            f"auto_equip   : {CYAN}{settings['auto_equip']}{RESET}  (on | off)",
            f"auto_sell    : {CYAN}{settings['auto_sell']}{RESET}  (off | common | uncommon | rare | epic)",
            f"auto_fuse    : {CYAN}{settings['auto_fuse']}{RESET}  (off | common..legendary)",
        ]
        frame("Settings", lines)
        print("Use: 'yxq set <key> <value>' (e.g. 'yxq set auto_sell rare')")
        return

    if len(parts) < 2:
        print(f"Use: 'yxq set <{'|'.join(_VALID_SETTINGS)}> <value>'")
        return

    key, val = parts[0], parts[1]
    if key not in _VALID_SETTINGS:
        print(f"Unknown setting '{key}'. Valid keys: {', '.join(_VALID_SETTINGS)}")
        return
    if val not in _VALID_SETTINGS[key]:
        print(f"Invalid value '{val}' for {key}. Options: {', '.join(_VALID_SETTINGS[key])}")
        return

    settings[key] = val
    _dirty_settings = True
    _save_dirty()
    print(f"Updated {BOLD}{key}{RESET} → {CYAN}{val}{RESET}")

def yxqstats() -> None:
    wlr = wins if losses == 0 else round(wins / losses, 2)
    discovered = sum(1 for a in all_animals if zoo[a] > 0)
    lines = (
        f"Profile:        {_current_profile}",
        f"Coins:          {coins:,}",
        f"Astral Shards:  {astral_shards:,} (Ascensions: {ascensions:,})",
        f"Daily streak:   {daily_streak}",
        f"Hunt cooldown:  {get_effective_cooldown()}s (Lv.{cooldown_level}/{MAX_COOLDOWN_LEVEL})",
        f"Bulk limits:    Hunt {get_max_bulk_hunt()}/cmd (Lv.{bulk_hunt_level}/{MAX_BULK_HUNT_LEVEL}) | Battle {get_max_bulk_battle()}/cmd (Lv.{bulk_battle_level}/{MAX_BULK_BATTLE_LEVEL})",
        f"Zoo discovered: {discovered}/{len(all_animals)}  |  Awakened: {len(awakened)}",
        f"Times hunted:   {hunts:,}",
        f"Times battled:  {battles:,}",
        f"Bosses slain:   {bosses_defeated:,}  |  Raids slain: {raids_defeated:,}",
        f"Abyss Tower:    Floor {tower_floor:,} (Best: {tower_best:,}/{MAX_TOWER_FLOOR})",
        f"Max streak:     {max_streak}",
        f"Streak:         {streak}",
        f"Wins / Losses:  {wins:,} / {losses:,} (W/L: {wlr})",
        f"Achievements:   {len(unlocked_achievements)}/{len(ACHIEVEMENTS)}",
    )
    frame("YxqS", lines)

# BACKUP & SAVE PROFILES ########################################################
def _sqlite_backup(dest_path: Path) -> None:
    save_game()
    dest_path.parent.mkdir(parents=True, exist_ok=True)
    src = _get_conn()
    dst = sqlite3.connect(str(dest_path))
    try:
        src.backup(dst)
    finally:
        dst.close()

def yxqbackup(args: str = "") -> None:
    name = args.strip()
    ts = datetime.now().strftime("%Y%m%d_%H%M%S")
    if name:
        if not _SAFE_NAME_RE.match(name):
            print("Backup name may only use letters, numbers, '_' and '-' (max 32 chars).")
            return
        filename = f"{name}.db"
    else:
        filename = f"{_current_profile}_{ts}.db"

    dest = _BACKUPS_DIR / filename
    _sqlite_backup(dest)
    print(f"Saved backup to {CYAN}{dest}{RESET}")

def _switch_profile(name: str, create_if_missing: bool = False) -> None:
    global DB_FILE, _current_profile
    if name == "default":
        target_path = Path("yxqbot.db")
    else:
        if not _SAFE_NAME_RE.match(name):
            print("Profile name may only use letters, numbers, '_' and '-' (max 32 chars).")
            return
        _PROFILES_DIR.mkdir(parents=True, exist_ok=True)
        target_path = _PROFILES_DIR / f"{name}.db"
        if not target_path.exists() and not create_if_missing:
            print(f"Profile '{name}' does not exist. Create it with 'yxq profile new {name}'.")
            return

    save_game()
    close_db()
    _reset_state()
    DB_FILE = str(target_path)
    _current_profile = name
    init_db()
    load_game()
    print(f"Switched to profile '{CYAN}{name}{RESET}' ({DB_FILE}).")

def yxqprofile(args: str = "") -> None:
    parts = args.strip().split()
    if not parts or parts[0].lower() == "list":
        profiles = ["default"]
        if _PROFILES_DIR.exists():
            profiles.extend(sorted(p.stem for p in _PROFILES_DIR.glob("*.db")))
        lines = [
            f"{GREEN}▶ {p} (active){RESET}" if p == _current_profile else f"  {p}"
            for p in profiles
        ]
        frame("Profiles", lines)
        print("Use: 'yxq profile new <name>' | 'yxq profile use <name>' | 'yxq profile delete <name>'")
        return

    action = parts[0].lower()
    if len(parts) < 2:
        print(f"Specify a profile name: 'yxq profile {action} <name>'")
        return
    name = parts[1].strip().lower()

    if action == "new":
        if name == "default":
            print("'default' already exists.")
            return
        if not _SAFE_NAME_RE.match(name):
            print("Profile name may only use letters, numbers, '_' and '-' (max 32 chars).")
            return
        if (_PROFILES_DIR / f"{name}.db").exists():
            print(f"Profile '{name}' already exists. Use 'yxq profile use {name}'.")
            return
        _switch_profile(name, create_if_missing=True)
    elif action == "use":
        _switch_profile(name, create_if_missing=False)
    elif action == "delete":
        if name == "default":
            print("Cannot delete the 'default' profile.")
            return
        if name == _current_profile:
            print("Switch to another profile before deleting the active one.")
            return
        if not _SAFE_NAME_RE.match(name):
            print("Invalid profile name.")
            return
        target = _PROFILES_DIR / f"{name}.db"
        if not target.exists():
            print(f"Profile '{name}' not found.")
            return
        for suffix in ("", "-wal", "-shm"):
            p = Path(f"{target}{suffix}")
            if p.exists():
                p.unlink()
        print(f"Deleted profile '{name}'.")
    elif action == "wipe":
        confirmed = (len(parts) >= 3 and parts[2].lower() == "confirm")
        if not confirmed:
            if SERVER_MODE:
                print("To wipe your account in multiplayer, type: yxq profile wipe confirm")
                return
            ans = input(f"Are you sure you want to wipe '{_current_profile}'? Type 'confirm' to proceed: ").strip().lower()
            if ans != "confirm":
                print("Profile wipe cancelled.")
                return
        _reset_state()
        _ensure_daily_quests()
        save_game()
        print(f"{RED}Profile '{_current_profile}' has been completely wiped.{RESET}")
    else:
        print("Unknown profile action. Use: list, new, use, wipe, delete.")

# ADMIN ACCOUNT & DATABASE MANAGEMENT ###########################################
def _candidate_account_dirs() -> list[Path]:
    raw_dirs = [
        Path(DB_FILE).resolve().parent,
        _PROFILES_DIR.resolve(),
        Path("profiles").resolve(),
        Path("accounts").resolve(),
        Path("players").resolve(),
        Path("saves").resolve(),
        Path("users").resolve(),
        Path("databases").resolve(),
        Path("data").resolve(),
    ]
    seen: set[Path] = set()
    out: list[Path] = []
    for d in raw_dirs:
        if d not in seen and d.is_dir():
            seen.add(d)
            out.append(d)
    return out

def _candidate_registry_roots() -> list[Path]:
    db_parent = Path(DB_FILE).resolve().parent
    raw_roots = [Path.cwd().resolve(), db_parent, db_parent.parent]
    seen: set[Path] = set()
    out: list[Path] = []
    for r in raw_roots:
        if r not in seen and r.is_dir():
            seen.add(r)
            out.append(r)
    return out

def _find_account_db_paths(account: str) -> list[Path]:
    acc_low = account.lower()
    matches: list[Path] = []
    seen: set[Path] = set()
    for d in _candidate_account_dirs():
        exact = d / f"{account}.db"
        if exact.is_file():
            rp = exact.resolve()
            if rp not in seen:
                seen.add(rp)
                matches.append(exact)
            continue
        for p in d.glob("*.db"):
            if p.stem.lower() == acc_low:
                rp = p.resolve()
                if rp not in seen:
                    seen.add(rp)
                    matches.append(p)
    return matches

def _update_json_registries(old_name: str, new_name: str | None) -> tuple[list[str], bool]:
    changed: list[str] = []
    conflict = False
    old_low = old_name.lower()
    new_low = new_name.lower() if new_name else None

    for root in _candidate_registry_roots():
        for fname in ("accounts.json", "users.json", "players.json"):
            fpath = root / fname
            if not fpath.is_file():
                continue
            try:
                data = json.loads(fpath.read_text(encoding="utf-8"))
            except (OSError, json.JSONDecodeError):
                continue
            if not isinstance(data, dict):
                continue

            matched_key = next((k for k in data if str(k).lower() == old_low), None)
            if matched_key is None:
                continue

            if new_name is not None:
                if any(str(k).lower() == new_low and k != matched_key for k in data):
                    conflict = True
                    return changed, conflict
                val = data.pop(matched_key)
                if isinstance(val, dict):
                    for field in ("username", "name", "account"):
                        if isinstance(val.get(field), str) and val[field].lower() == old_low:
                            val[field] = new_name
                    for field in ("db", "db_file", "database", "path"):
                        if isinstance(val.get(field), str):
                            val[field] = re.sub(
                                rf"{re.escape(matched_key)}\.db$",
                                f"{new_name}.db",
                                val[field],
                                flags=re.IGNORECASE,
                            )
                data[new_name] = val
                changed.append(f"{fpath} ({matched_key} ➝ {new_name})")
            else:
                del data[matched_key]
                changed.append(f"{fpath} (removed {matched_key})")

            tmp = fpath.with_suffix(fpath.suffix + ".tmp")
            tmp.write_text(json.dumps(data, indent=2), encoding="utf-8")
            os.replace(tmp, fpath)

    return changed, conflict

def _update_sqlite_registries(old_name: str, new_name: str | None) -> tuple[list[str], bool]:
    changed: list[str] = []
    conflict = False
    for root in _candidate_registry_roots():
        for fname in ("accounts.db", "users.db", "auth.db", "server.db"):
            fpath = root / fname
            if not fpath.is_file():
                continue
            try:
                conn = sqlite3.connect(str(fpath))
                cur = conn.cursor()
                tables = [r[0] for r in cur.execute("SELECT name FROM sqlite_master WHERE type='table'").fetchall()]
                for tbl in tables:
                    if tbl.lower() not in ("users", "accounts", "players"):
                        continue
                    cols = [r[1] for r in cur.execute(f"PRAGMA table_info({tbl})").fetchall()]
                    user_col = next((c for c in cols if c.lower() in ("username", "name", "account")), None)
                    if not user_col:
                        continue
                    row = cur.execute(
                        f"SELECT {user_col} FROM {tbl} WHERE LOWER({user_col}) = LOWER(?)",
                        (old_name,),
                    ).fetchone()
                    if not row:
                        continue
                    if new_name is not None:
                        exists = cur.execute(
                            f"SELECT 1 FROM {tbl} WHERE LOWER({user_col}) = LOWER(?) AND LOWER({user_col}) != LOWER(?)",
                            (new_name, old_name),
                        ).fetchone()
                        if exists:
                            conn.close()
                            return changed, True
                        with conn:
                            cur.execute(
                                f"UPDATE {tbl} SET {user_col} = ? WHERE LOWER({user_col}) = LOWER(?)",
                                (new_name, old_name),
                            )
                            for db_col in cols:
                                if db_col.lower() in ("db", "db_file", "database", "path"):
                                    cur.execute(
                                        f"UPDATE {tbl} SET {db_col} = REPLACE({db_col}, ?, ?) WHERE LOWER({user_col}) = LOWER(?)",
                                        (f"{row[0]}.db", f"{new_name}.db", new_name),
                                    )
                        changed.append(f"{fpath}:{tbl} ({row[0]} ➝ {new_name})")
                    else:
                        with conn:
                            cur.execute(
                                f"DELETE FROM {tbl} WHERE LOWER({user_col}) = LOWER(?)",
                                (old_name,),
                            )
                        changed.append(f"{fpath}:{tbl} (removed {row[0]})")
                conn.close()
            except sqlite3.Error:
                continue
    return changed, conflict

def _admin_delete_account(target: str) -> None:
    target = target.strip()
    if not target or not _SAFE_NAME_RE.match(target):
        print("Usage: 'admin delete <account>' (letters, numbers, '_' and '-', max 32 chars).")
        return
    if target.lower() == "default":
        print("Cannot delete the 'default' account.")
        return

    active_resolved = Path(DB_FILE).resolve()
    db_matches = _find_account_db_paths(target)
    if any(p.resolve() == active_resolved for p in db_matches) or target.lower() == _current_profile.lower():
        print("Cannot delete the currently active account! Switch to another account first.")
        return

    removed_dbs: list[str] = []
    for db_path in db_matches:
        for suffix in ("", "-wal", "-shm", "-journal"):
            p = Path(f"{db_path}{suffix}")
            if p.exists():
                p.unlink()
        removed_dbs.append(str(db_path))

    reg_json, _ = _update_json_registries(target, None)
    reg_sql, _ = _update_sqlite_registries(target, None)

    if not removed_dbs and not reg_json and not reg_sql:
        print(f"Account/database '{target}' not found.")
        return

    lines = [f"Deleted account: {RED}{BOLD}{target}{RESET}"]
    for p in removed_dbs:
        lines.append(f"  Database removed : {p}")
    for r in reg_json + reg_sql:
        lines.append(f"  Registry updated : {r}")
    frame("Admin - Delete Account", lines)

def _admin_rename_account(old_name: str, new_name: str) -> None:
    global DB_FILE, _current_profile
    old_name = old_name.strip()
    new_name = new_name.strip()
    if not old_name or not new_name or not _SAFE_NAME_RE.match(old_name) or not _SAFE_NAME_RE.match(new_name):
        print("Usage: 'admin rename <old_account> <new_account>' (letters, numbers, '_' and '-', max 32 chars).")
        return
    if old_name.lower() == "default" or new_name.lower() == "default":
        print("Cannot rename to or from 'default'.")
        return
    if old_name.lower() == new_name.lower():
        print("Old and new account names must be different.")
        return

    db_matches = _find_account_db_paths(old_name)
    for db_path in db_matches:
        dest = db_path.with_name(f"{new_name}.db")
        if dest.exists():
            print(f"Cannot rename: target database '{dest}' already exists!")
            return

    reg_json, json_conflict = _update_json_registries(old_name, new_name)
    if json_conflict:
        print(f"Cannot rename: account '{new_name}' already exists in account registry!")
        return
    reg_sql, sql_conflict = _update_sqlite_registries(old_name, new_name)
    if sql_conflict:
        print(f"Cannot rename: account '{new_name}' already exists in database registry!")
        return

    active_resolved = Path(DB_FILE).resolve()
    renamed_dbs: list[str] = []
    active_renamed_to: Path | None = None

    for db_path in db_matches:
        is_active = db_path.resolve() == active_resolved
        if is_active:
            save_game()
            close_db()
        dest = db_path.with_name(f"{new_name}.db")
        for suffix in ("", "-wal", "-shm", "-journal"):
            src_p = Path(f"{db_path}{suffix}")
            dst_p = Path(f"{dest}{suffix}")
            if src_p.exists():
                shutil.move(str(src_p), str(dst_p))
        renamed_dbs.append(f"{db_path} ➝ {dest}")
        if is_active:
            active_renamed_to = dest

    if active_renamed_to is not None:
        DB_FILE = str(active_renamed_to)
        _current_profile = new_name
        init_db()
        load_game()

    if not renamed_dbs and not reg_json and not reg_sql:
        print(f"Account/database '{old_name}' not found.")
        return

    lines = [f"Renamed account: {CYAN}{old_name}{RESET} ➝ {GREEN}{BOLD}{new_name}{RESET}"]
    for p in renamed_dbs:
        lines.append(f"  Database renamed : {p}")
    for r in reg_json + reg_sql:
        lines.append(f"  Registry updated : {r}")
    frame("Admin - Rename Account", lines)

# VERSION #######################################################################
def yxqversion() -> None:
    print(f"YxqBot {CYAN}{BOLD}{BOT_VERSION}{RESET}")

# HELP ##########################################################################
def yxqhelp() -> None:
    lines = [
        f"{BOLD}Core Commands:{RESET}",
        "  yxq hunt (h) [1-100]           : Hunt for creatures (upgrade limit in shop)",
        "  yxq zoo (z) [d|rarity|variants]: View zoo, all-time (d), rarity, or variants",
        "  yxq dex (d) <animal|role>      : View animal stats or list a role",
        "  yxq team (tm) [auto|clear|...] : Manage your battle team",
        "  yxq battle (b) [1-100]         : Battle teams (Boss every 10th win!)",
        "  yxq guide [topic]              : Open the in-game Guide Book",
        "  yxq stats (s)                  : View full player statistics",
        f"{BOLD}Gems, Gear & Forge:{RESET}",
        "  yxq inv (i) / use / unequip    : Manage gems (up to Cosmic tier!)",
        "  yxq fuse <type> <tier> [n|all] : Fuse gems (3→1, or 10→1 Overclock)",
        "  yxq shrine [donate ...]        : Permanent passive Gem Shrines",
        "  yxq weapons (w) / equip        : View & equip weapons, Relics, & Absolutes",
        "  yxq forge [upgrade|relic ...]  : Upgrade gear (+50) & craft Relics",
        f"{BOLD}Economy & Mini-games:{RESET}",
        "  yxq cash / daily               : Check coins/shards / claim daily",
        "  yxq sell / sac <target> [qty]  : Sell for coins / sacrifice for XP",
        "  yxq shop / buy <item> [qty]    : Buy upgrades, lootboxes, & weapons",
        "  yxq cf / slots / bj <bet>      : Coinflip, Slots, & Blackjack",
        f"{BOLD}Late-Game Progression:{RESET}",
        "  yxq ascend [confirm|buy ...]   : Prestige for Astral Shards & perks",
        "  yxq mastery / variants         : View Mastery ranks & Variant Zoo",
        "  yxq lab [buy <research>]       : Infinite Research Lab coin sink",
        "  yxq awaken [animal]            : Awaken Lv.250+ animals",
        "  yxq tower [fight|auto N]       : Climb the Abyss Tower (Floor 1–100)",
        "  yxq raid [fight] [count]       : Battle World Raid Bosses (100/15m)",
        "  yxq mutators / mutator <name>  : Toggle Hardcore battle mutators",
        f"{BOLD}System:{RESET}",
        "  yxq quests (q) / ach           : View daily quests & achievements",
        "  yxq settings / set <k> <v>     : Speed, difficulty, auto-equip/sell/fuse",
        "  yxq backup / profile           : SQLite backups & save profiles",
        "  version (v)                    : Show current YxqBot version",
        "  exit                           : Save and quit",
    ]
    if admin:
        lines.extend((
            f"{BOLD}Admin Account Management:{RESET}",
            "  admin delete <account>         : Delete an account and its database",
            "  admin rename <old> <new>       : Rename an account and its database",
        ))
    frame("Help", lines)

# COMMAND DISPATCH ##############################################################
_EXACT_COMMANDS = {
    "yxq battle":       yxqb,
    "yxqbattle":        yxqb,
    "yxqb":             yxqb,
    "b":                yxqb,
    "yxq inventory":    yxqinv,
    "yxqinventory":     yxqinv,
    "yxq inv":          yxqinv,
    "yxqinv":           yxqinv,
    "yxqi":             yxqinv,
    "i":                yxqinv,
    "yxq stats":        yxqstats,
    "yxqstats":         yxqstats,
    "yxqs":             yxqstats,
    "s":                yxqstats,
    "yxq ?":            yxqhelp,
    "yxq?":             yxqhelp,
    "?":                yxqhelp,
    "yxq help":         yxqhelp,
    "yxqhelp":          yxqhelp,
    "help":             yxqhelp,
    "yxq cash":         yxqcash,
    "yxqcash":          yxqcash,
    "yxq bal":          yxqcash,
    "bal":              yxqcash,
    "cash":             yxqcash,
    "yxq daily":        yxqdaily,
    "yxqdaily":         yxqdaily,
    "daily":            yxqdaily,
    "yxq shop":         yxqshop,
    "yxqshop":          yxqshop,
    "shop":             yxqshop,
    "yxq weapons":      yxqweapons,
    "yxq weapon":       yxqweapons,
    "yxqw":             yxqweapons,
    "weapons":          yxqweapons,
    "w":                yxqweapons,
    "yxq quests":       yxqquests,
    "yxq quest":        yxqquests,
    "yxqq":             yxqquests,
    "quests":           yxqquests,
    "q":                yxqquests,
    "yxq achievements": yxqachievements,
    "yxq ach":          yxqachievements,
    "yxqach":           yxqachievements,
    "ach":              yxqachievements,
    "yxq mastery":      yxqmastery,
    "yxqmastery":       yxqmastery,
    "mastery":          yxqmastery,
    "yxq variants":     yxqvariants,
    "yxqvariants":      yxqvariants,
    "variants":         yxqvariants,
    "version":          yxqversion,
    "v":                yxqversion,
}

_HUNT_COMMANDS = frozenset(("yxq hunt", "yxqhunt", "yxqh", "h"))
_BULK_HUNT_COUNTS = {"10k": 10_000, "100k": 100_000, "1m": 1_000_000, "10m": 10_000_000}
_BULK_BATTLE_COUNTS = {"b10k": 10_000, "b100k": 100_000, "b1m": 1_000_000}

_PREFIX_HANDLERS = (
    (("yxq zoo", "yxqzoo", "yxqz", "z"),                                    yxqz),
    (("yxq team", "yxqteam", "yxqtm", "tm"),                                yxqtm),
    (("yxq use", "yxquse", "yxqu", "u"),                                    yxquse),
    (("yxq unequip", "yxqunequip", "unequip"),                              yxqunequip),
    (("yxq fuse", "yxqfuse", "fuse", "yxq craft", "craft"),                 yxqfuse),
    (("yxq buy", "yxqbuy", "buy"),                                          yxqbuy),
    (("yxq equip", "yxqequip", "equip"),                                    yxqequip),
    (("yxq forge", "yxqforge", "forge"),                                    yxqforge),
    (("yxq shrine", "yxqshrine", "shrine"),                                 yxqshrine),
    (("yxq ascend", "yxqascend", "ascend", "yxq rebirth", "rebirth"),       yxqascend),
    (("yxq lab", "yxqlab", "lab", "yxq research", "research"),              yxqlab),
    (("yxq awaken", "yxqawaken", "awaken"),                                 yxqawaken),
    (("yxq tower", "yxqtower", "tower", "yxq abyss", "abyss"),              yxqtower),
    (("yxq raid", "yxqraid", "raid"),                                       yxqraid),
    (("yxq mutators", "yxqmutators", "mutators", "yxq mutator", "mutator"), yxqmutators),
    (("yxq guide", "yxqguide", "guide"),                                    yxqguide),
    (("yxq cf", "yxqcf", "cf"),                                             yxqcf),
    (("yxq slots", "yxqslots", "slots"),                                    yxqslots),
    (("yxq bj", "yxqbj", "bj"),                                             yxqbj),
    (("yxq settings", "yxqsettings", "settings", "yxq set", "set"),         yxqsettings),
    (("yxq backup", "yxqbackup", "backup"),                                 yxqbackup),
    (("yxq profile", "yxqprofile", "profile"),                              yxqprofile),
)
_DEX_PREFIXES = ("yxq dex", "yxqdex", "yxqd", "d")
_SELL_PREFIXES = ("yxq sell", "yxqsell", "sell")
_SAC_PREFIXES = ("yxq sacrifice", "yxqsacrifice", "yxq sac", "yxqsac", "sac")

def _extract_prefix_arg(q: str, prefixes: tuple[str, ...]) -> str | None:
    for prefix in prefixes:
        if q == prefix:
            return ""
        if q.startswith(prefix) and q[len(prefix)] == " ":
            return q[len(prefix) + 1:]
    return None

_BATTLE_COMMANDS = frozenset(("yxq battle", "yxqbattle", "yxqb", "b"))


def commands(raw_q: str) -> None:
    global admin, semi_admin, team, streak, losses, wins, battles, max_streak
    raw_q = raw_q.strip()
    parts = raw_q.split(maxsplit=1)
    cmd_word = parts[0].lower()
    cmd_arg = parts[1] if len(parts) > 1 else ""
    q = raw_q.lower()

    if cmd_word == "admin" and admin and cmd_arg:
        sub_parts = cmd_arg.split()
        sub = sub_parts[0].lower()
        if sub in ("delete", "del", "remove"):
            if len(sub_parts) < 2:
                print("Usage: 'admin delete <account>'")
            else:
                _admin_delete_account(sub_parts[1])
            return
        if sub in ("rename", "ren"):
            if len(sub_parts) < 3:
                print("Usage: 'admin rename <old_account> <new_account>'")
            else:
                _admin_rename_account(sub_parts[1], sub_parts[2])
            return

    if cmd_word in ("deleteaccount", "delaccount", "delacc") and admin:
        if not cmd_arg.strip():
            print("Usage: 'deleteaccount <account>'")
        else:
            _admin_delete_account(cmd_arg.split()[0])
        return

    if cmd_word in ("renameaccount", "renaccount", "renacc") and admin:
        ren_parts = cmd_arg.split()
        if len(ren_parts) < 2:
            print("Usage: 'renameaccount <old_account> <new_account>'")
        else:
            _admin_rename_account(ren_parts[0], ren_parts[1])
        return

    if cmd_word in ("admin", "adminoff", "semiadmin", "semiadminoff"):
        if not _verify_admin_password(cmd_arg):
            return
        if cmd_word == "admin":
            admin = True
            semi_admin = True
            print(f"{GREEN}Admin mode enabled.{RESET}")
        elif cmd_word == "adminoff":
            admin = False
            semi_admin = False
            print(f"{YELLOW}Admin mode disabled.{RESET}")
        elif cmd_word == "semiadmin":
            semi_admin = True
            print(f"{GREEN}Semi-admin mode enabled.{RESET}")
        elif cmd_word == "semiadminoff":
            semi_admin = False
            print(f"{YELLOW}Semi-admin mode disabled.{RESET}")
        return

    if _bj_game is not None:
        if q in ("h", "hit", "s", "stand", "d", "double", "dd"):
            _bj_step(q)
            return
        if q in ("yxq bj", "yxqbj", "bj") or q.startswith(("yxq bj ", "yxqbj ", "bj ")):
            p_val = _bj_score(_bj_game["p_hand"])
            print(
                f"You already have a Blackjack hand in progress! "
                f"Hand: {', '.join(_bj_game['p_hand'])} ({p_val}) | Dealer shows: {_bj_game['d_hand'][0]}, ?\n"
                f"Type 'hit' (h), 'stand' (s), or 'double' (d)."
            )
            return

    if q in _HUNT_COMMANDS:
        yxqh(ignore_cooldown=admin)
        return

    hunt_arg = _extract_prefix_arg(q, ("yxq hunt", "yxqhunt", "yxqh", "h"))
    if hunt_arg is not None and hunt_arg.strip().isdigit():
        _player_multi_hunt(int(hunt_arg.strip()))
        return

    battle_arg = _extract_prefix_arg(q, ("yxq battle", "yxqbattle", "yxqb", "b"))
    if battle_arg is not None and battle_arg.strip().isdigit():
        _player_multi_battle(int(battle_arg.strip()))
        return

    handler = _EXACT_COMMANDS.get(q)
    if handler is not None:
        handler()
        return

    arg = _extract_prefix_arg(q, _DEX_PREFIXES)
    if arg is not None:
        if not arg.strip():
            print("Please specify an animal or role (e.g. 'yxqd bee' or 'yxqd tank')")
        else:
            yxqd(arg)
        return

    arg = _extract_prefix_arg(q, _SELL_PREFIXES)
    if arg is not None:
        _sell_or_sacrifice(arg, "sell")
        return

    arg = _extract_prefix_arg(q, _SAC_PREFIXES)
    if arg is not None:
        _sell_or_sacrifice(arg, "sacrifice")
        return

    for prefixes, fn in _PREFIX_HANDLERS:
        arg = _extract_prefix_arg(q, prefixes)
        if arg is not None:
            fn(arg)
            return

    if _extract_prefix_arg(q, ("yxq pvp", "yxqpvp", "pvp", "yxq duel", "yxqduel", "duel")) is not None:
        print("PvP battles against other online players are available in multiplayer mode!")
        return

    # Admin / Cheats (requires authenticated admin / semi_admin)
    if q == "8" and admin:
        global coins, cooldown_level, bulk_hunt_level, bulk_battle_level
        global astral_shards, ascensions, tower_floor, tower_best, tower_absolute_claimed, raids_defeated
        # All animals 5,000,000 times (Celestial [C] rank), Level 1,000, all variants, and all awakened
        for animal in zoo:
            zoo[animal] = max(zoo[animal], 5_000_000)
            lifetime_caught[animal] = max(lifetime_caught[animal], 5_000_000)
            animal_levels[animal]["level"] = max(animal_levels[animal]["level"], 1_000)
            variants[animal]["shiny"] = max(variants[animal]["shiny"], 100)
            variants[animal]["corrupted"] = max(variants[animal]["corrupted"], 100)
            variants[animal]["cosmic"] = max(variants[animal]["cosmic"], 100)
            awakened.add(animal)

        # All weapons, relics, and absolute weapons (100 copies each, forged to max +50)
        for wid in WEAPONS:
            weapons_inventory[wid] = max(weapons_inventory[wid], 100)
            weapon_levels[wid] = MAX_WEAPON_LEVEL

        # Max gem inventory across all types and tiers + high shrine levels
        for gtype in GEM_TYPES:
            for tier in GEM_TIERS:
                gem_inventory[gtype][tier] = max(gem_inventory[gtype][tier], 1_000)
            shrine_points[gtype] = max(shrine_points[gtype], 10_000_000)

        # 1 quadrillion coins & max shop upgrades
        coins = max(coins, 1_000_000_000_000_000)
        cooldown_level = MAX_COOLDOWN_LEVEL
        bulk_hunt_level = MAX_BULK_HUNT_LEVEL
        bulk_battle_level = MAX_BULK_BATTLE_LEVEL

        # All Research Lab tiers set to 10
        for lab_key in RESEARCH_LAB:
            research_lab[lab_key] = max(research_lab[lab_key], 10)

        # Astral shards & Ascension perks unlocked/maxed
        ascensions = max(ascensions, 10)
        astral_shards = max(astral_shards, 1_000_000)
        for perk_key, pdata in ASCENSION_PERKS.items():
            cap = pdata["max"] if pdata["max"] is not None else 25
            ascension_perks[perk_key] = max(ascension_perks[perk_key], cap)

        # Tower & Raid milestones unlocked
        tower_floor = MAX_TOWER_FLOOR + 1
        tower_best = MAX_TOWER_FLOOR
        tower_absolute_claimed = True
        raids_defeated = max(raids_defeated, 10)

        # Unlock all achievements
        now_ts = datetime.now().strftime("%Y-%m-%d %H:%M")
        for ach_id, *_ in ACHIEVEMENTS:
            unlocked_achievements.setdefault(ach_id, now_ts)

        save_game()
        print(f"{GREEN}{BOLD}GOD MODE UNLOCKED:{RESET} All animals (5M [C] Celestial, Lv.1000, Awakened & Variants), all +50 Weapons/Relics/Absolutes, all Gems/Shrines, Lab Tier 10, 1 Quadrillion coins, max Shop & Ascension perks, and all Achievements!")
    elif q in _BULK_HUNT_COUNTS and semi_admin:
        _bulk_hunt(_BULK_HUNT_COUNTS[q])
    elif q in _BULK_BATTLE_COUNTS and semi_admin:
        _bulk_battle(_BULK_BATTLE_COUNTS[q])
    elif q == "c" and admin:
        for animal in zoo:
            zoo[animal] = 0
            data = animal_levels[animal]
            data["level"] = 0
            data["xp"] = 0
        team = [None, None, None]
        save_game()
    elif q == "cb" and semi_admin:
        losses = wins = battles = streak = max_streak = 0
        for data in animal_levels.values():
            data["level"] = 0
            data["xp"] = 0
        save_game()
    else:
        print("Unknown command. Type 'yxq help' for available commands.")

# TERMINAL INPUT (HISTORY & TAB-COMPLETION) #####################################
def _build_completion_words() -> list[str]:
    words = {
        "yxq", "hunt", "zoo", "dex", "team", "battle", "inv", "inventory",
        "use", "unequip", "fuse", "stats", "sell", "sac", "sacrifice",
        "daily", "shop", "buy", "cash", "weapons", "equip", "forge", "upgrade",
        "relic", "shrine", "donate", "ascend", "confirm", "mastery", "variants",
        "lab", "research", "awaken", "tower", "fight", "raid", "mutators",
        "mutator", "guide", "cf", "slots", "bj", "quests", "ach", "achievements",
        "settings", "set", "backup", "profile", "version", "help", "exit", "auto",
        "clear", "all", "heads", "tails", "cooldown", "bulk_hunt", "bulk_battle",
        "lootbox", "premium_box", "list", "new", "delete", "rename", "normal",
        "fast", "instant", "easy", "hard", "on", "off",
    }
    words.update(_ANIMAL_LOWER.keys())
    words.update(options)
    words.update(_ROLE_LOWER.keys())
    words.update(GEM_TYPES)
    words.update(GEM_TIERS)
    words.update(_WEAPON_LOOKUP.keys())
    words.update(_VALID_SETTINGS.keys())
    words.update(ASCENSION_PERKS.keys())
    words.update(RESEARCH_LAB.keys())
    words.update(MUTATORS.keys())
    words.update(_GUIDE_CHAPTERS.keys())
    return sorted(words)

def _create_prompt_reader():
    words = _build_completion_words()
    if _HAS_PROMPT_TOOLKIT and sys.stdin.isatty():
        session = PromptSession(
            history=InMemoryHistory(),
            completer=WordCompleter(words, ignore_case=True),
            complete_while_typing=False,
        )
        return lambda: session.prompt("➢ ")

    if _HAS_READLINE and sys.stdin.isatty():
        def _completer(text: str, state: int):
            low = text.lower()
            matches = [w for w in words if w.startswith(low)]
            return matches[state] if state < len(matches) else None

        readline.set_completer(_completer)
        readline.parse_and_bind("tab: complete")

    return lambda: input("➢ ")

def main() -> None:
    _reset_state()
    init_db()
    load_game()
    read_input = _create_prompt_reader()

    print("Enter your command or type 'yxq help' (or 'yxq guide') to get started.")
    try:
        while True:
            raw_q = read_input().strip()
            if not raw_q:
                continue
            if raw_q.lower() == "exit":
                save_game()
                print("Goodbye!")
                break
            commands(raw_q)
    except (KeyboardInterrupt, EOFError):
        save_game()
        print("\nGoodbye!")
    finally:
        close_db()

_reset_state()

if __name__ == "__main__":
    main()