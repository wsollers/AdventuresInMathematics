import test from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import {selectCards, levelCardIds} from '../scheduler.mjs';

const root = path.resolve(import.meta.dirname, '../../content/calculus');
const read = file => JSON.parse(fs.readFileSync(path.join(root, file), 'utf8'));
const manifest = read('manifest.json');
const unlocks = read('unlock-levels.json');
const cards = manifest.stages.flatMap(s => read(s.file));

test('calculus topics have consistent IDs, levels and independently reviewable cards', () => {
  assert.equal(manifest.stages.length, 28);
  assert.equal(cards.length, 607);
  assert.equal(new Set(cards.map(c => c.id)).size, cards.length);
  assert.deepEqual(cards.map(c => c.id), manifest.cards.map(c => c.id));
  for (const stage of manifest.stages) {
    const group = read(stage.file);
    assert.deepEqual(group.map(c => c.id), stage.card_ids);
    assert.ok(group.every(c => c.stage === stage.stage && c.topic === stage.title));
  }
  for (const card of cards) {
    assert.match(card.id, /^aim\.calculus\.[a-z-]+\.[a-z0-9-]+$/);
    assert.ok(card.front.trim() && card.back.trim());
    assert.deepEqual(card.prerequisites, []);
    assert.ok(!card.source.lean, 'reference cards must not claim a Lean source');
    for (const field of ['front', 'back', 'explanation']) {
      assert.equal((card[field].match(/\$/g) || []).length % 2, 0, card.id);
      assert.ok(!/[\x00-\x08\x0b\x0c\x0e-\x1f]/.test(card[field]), card.id);
    }
  }
  const available = levelCardIds(unlocks.levels, new Set(unlocks.default_unlocked));
  assert.equal(available.size, cards.length);
  assert.equal(selectCards(cards, {}, {available}).length, cards.length);
});

test('angle conversions have separate cards in both directions', () => {
  const angles = cards.filter(c => c.topic === 'Degrees and radians');
  const forward = angles.filter(c => /\.deg-/.test(c.id));
  const reverse = angles.filter(c => /\.rad-/.test(c.id));
  assert.equal(forward.length, 25);
  assert.equal(reverse.length, 25);
  for (const card of forward) {
    const partner = reverse.find(c => c.id === card.id.replace('.deg-', '.rad-'));
    assert.ok(partner);
    assert.equal(card.back.match(/\$(.*?)\$/)[1], partner.front.match(/\$(.*?)\$/)[1]);
    assert.equal(card.front.match(/\$(.*?)\$/)[1], partner.back.match(/\$(.*?)\$/)[1]);
  }
});

test('Calculus I syllabus anchors are present, typed and immediately reviewable', () => {
  const required = {
    'limit-theory':['finite-limit','right-limit','left-limit','two-sided','unique','positive-infinity','at-positive-infinity'],
    'limit-rules':['quotient','squeeze','composition'],
    'continuity-theory':['at-point','interval','ivt','evt','uniform','heine-cantor'],
    'derivative-definitions':['increment','point-limit','one-sided','linearization'],
    'differentiation-theory':['product','quotient','chain','inverse','implicit','logarithmic'],
    'derivative-theorems':['fermat','rolle','mvt','cauchy-mvt','darboux'],
    'higher-derivatives':['nth','cn','leibniz'],
    'extrema-tests':['monotone','increasing','decreasing','global-max','local-extremum','critical','first-max','first-min','second-min','second-max','closed-interval'],
    'concavity':['convex','concave','inflection','inflection-test'],
    'lhopital':['zero-form','infinity-form','infinite-endpoint','powers'],
    'taylor-theory':['polynomial','maclaurin','lagrange','error-bound','integral-remainder','peano','remainder-criterion','higher-min','higher-max','higher-odd'],
    'derivative-applications':['related-rates','optimization','newton','bisection'],
    'integral-definitions':['riemann','antiderivative','darboux'],
    'integral-theorems':['ftc-one','ftc-two','ftc-local','mean-value','substitution']
  };
  const theory = cards.filter(c => c.stage >= 100);
  assert.equal(theory.length,239);
  const byId = new Map(theory.map(c => [c.id,c]));
  for (const [topic, keys] of Object.entries(required)) {
    for (const key of keys) {
      const id = `aim.calculus.${topic}.${key}`;
      const card = byId.get(id);
      assert.ok(card,`missing syllabus anchor ${id}`);
      assert.ok(['definition','theorem'].includes(card.type),id);
      assert.match(card.source.url,/^https:\/\/(openstax\.org|www\.jirka\.org)\//,id);
    }
  }
  const available = levelCardIds(unlocks.levels,new Set(unlocks.default_unlocked));
  assert.equal(selectCards(theory,{}, {mode:'new',available}).length,239);
  assert.equal(selectCards(theory,{}, {mode:'practice',available}).length,239);
});

test('worked derivative-rule and optimization applications are included', () => {
  const rules = read('derivative-rule-applications.json');
  const applications = read('derivative-applications.json');
  for (const key of ['product','quotient','chain-power','nested-chain','inverse','implicit-circle','implicit-second','variable-power','log-product','second-chain','leibniz']) {
    assert.ok(rules.some(c => c.id.endsWith('.'+key) && c.type === 'example'), key);
  }
  for (const key of ['rectangle','box','closed-cylinder','distance-square','profit','sign-chart','absolute-extrema']) {
    assert.ok(applications.some(c => c.id.endsWith('.'+key) && c.type === 'example'), key);
  }
});
