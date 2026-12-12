"""Cards for sets, order theory, bounds, intervals and balls, and relations.

Each card that states a project definition or theorem names its Lean
declaration, and this script checks that the declaration is in the file named.
The card text lives in the five `cards_*.py` files beside this one.

A row is `key | front | back | declaration | note`. The last two fields are
optional; write `-` for no declaration. A key may begin with a marker for the
kind of card: `d:` definition, `n:` notation, `c:` concept, `h:` hypothesis,
`ex:` example, `cx:` counterexample. With no marker the card is a theorem,
or a definition when its front begins with "Define".
"""
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
REPO = ROOT.parents[2]
sys.path.insert(0, str(ROOT))

LEAN_NOTE = ("The statement of the project's Lean declaration, written in ordinary "
             "notation. A card is not a proof, and the declaration may still hold a "
             "learner proof hole.")
PLAIN_NOTE = "Reference card. No single Lean declaration of the project states this."
KINDS = {'d': 'definition', 'n': 'notation', 'c': 'concept', 'h': 'hypothesis',
         'ex': 'example', 'cx': 'counterexample'}
DECL = r'^\s*(?:protected\s+|noncomputable\s+|scoped\s+)*(?:def|abbrev|theorem|lemma|proposition|corollary|class|structure)\s+'

groups = []
sources = {}
missing = []


def group(subject, slug, title):
    groups.append(dict(subject=subject, slug=slug, title=title,
                       stage=300 + len(groups), cards=[]))


def declared(lean, name):
    """True when `lean` declares `name`, written in full or by a dotted suffix."""
    if lean not in sources:
        sources[lean] = (REPO / lean).read_text(encoding='utf-8')
    parts = name.split('.')
    return any(re.search(DECL + re.escape('.'.join(parts[i:])) + r'(?![\w.\'])',
                         sources[lean], re.M) for i in range(len(parts)))


def rows(text, lean=None):
    g = groups[-1]
    for line in text.strip().splitlines():
        parts = [p.strip() for p in line.split(' | ')]
        assert 3 <= len(parts) <= 5, line
        key, front, back = parts[:3]
        decl = parts[3] if len(parts) > 3 and parts[3] not in ('', '-') else None
        note = parts[4] if len(parts) > 4 else ''
        kind = 'definition' if front.startswith('Define') else 'theorem'
        if ':' in key:
            marker, key = key.split(':')
            kind = KINDS[marker]
        assert re.fullmatch(r'[a-z0-9-]+', key), key
        source = dict(note=LEAN_NOTE if decl else PLAIN_NOTE)
        if lean:
            assert (REPO / lean).is_file(), lean
            source['lean'] = lean
        if decl:
            assert lean, line
            source['declaration'] = decl
            if not declared(lean, decl):
                missing.append(f'{decl} is not declared in {lean}')
        explanation = ' '.join(x for x in ['Lean name: ' + decl + '.' if decl else '', note] if x)
        short = g['slug'].removeprefix(g['subject'] + '-')
        card = dict(id=f"aim.{g['subject']}.{short}.{key}", stage=g['stage'],
                    topic=g['title'], subject=g['subject'], type=kind,
                    difficulty='foundation', front=front, back=back)
        if explanation:
            card['explanation'] = explanation
        card.update(source=source, prerequisites=[], tags=[g['subject'], g['slug']])
        g['cards'].append(card)


import cards_sets, cards_order, cards_bounds, cards_intervals, cards_relations  # noqa: E402

for module in (cards_sets, cards_order, cards_bounds, cards_intervals, cards_relations):
    module.build(group, rows)

assert not missing, '\n'.join(missing)


def write(name, obj):
    (ROOT / name).write_text(json.dumps(obj, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')


cards = []
stages = []
levels = []
for g in groups:
    ids = [c['id'] for c in g['cards']]
    assert len(ids) == len(set(ids)), g['slug']
    for c in g['cards']:
        for field in ('front', 'back', 'explanation'):
            assert c.get(field, '').count('$') % 2 == 0, c['id'] + ' ' + field
    write(g['slug'] + '.json', g['cards'])
    stages.append(dict(stage=g['stage'], subject=g['subject'], title=g['title'],
                       file=g['slug'] + '.json', card_ids=ids))
    levels.append(dict(id='sets-order-' + g['slug'], title=g['title'], requires=[], card_ids=ids))
    cards.extend(g['cards'])
assert len(cards) == len({c['id'] for c in cards})
write('manifest.json', dict(version=1, title='Sets, order, bounds, intervals and balls, relations',
                            stages=stages,
                            cards=[{k: c[k] for k in ['id', 'stage', 'topic', 'type']} for c in cards]))
write('unlock-levels.json', dict(version=1, policy='manual-unlock',
                                 default_unlocked=[l['id'] for l in levels], levels=levels))
by_subject = {}
for c in cards:
    by_subject[c['subject']] = by_subject.get(c['subject'], 0) + 1
named = sum(1 for c in cards if 'declaration' in c['source'])
print(f'Generated {len(cards)} cards in {len(groups)} topics; {named} name a Lean declaration.')
print(', '.join(f'{k} {v}' for k, v in by_subject.items()))
