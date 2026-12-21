// Run after building the demo, in either checkout.
import { readFile } from 'node:fs/promises';
import assert from 'node:assert/strict';
import { test } from 'node:test';
import { leanModules, papers } from './atlas.mjs';

const atlas = JSON.parse(await readFile(new URL('../dist/data/public.json', import.meta.url)));
const first = 'C2-T3.1@1';

test('23 versioned proof steps have distinct declarations and do not grant a verdict', async () => {
    const modules = await leanModules(atlas);
    assert.deepEqual(modules, atlas.leanModules);
    const mapped = [];
    for (const id of papers) {
        const { source, steps } = modules[id];
        assert.equal(new Set(Object.values(steps).map(s => s.name)).size, Object.keys(steps).length);
        for (const [key, step] of Object.entries(steps)) {
            mapped.push(key);
            const code = source.slice(step.start, step.stop);
            assert(code.startsWith('theorem ' + step.name + ' '));
            assert(code.endsWith('#print axioms ' + step.name));
            assert.equal(code.match(/^theorem /gm).length, 1);
            for (const text of [step.summary, step.pending, step.summaryZh, step.pendingZh]) {
                assert(text.trim());
            }
        }
    }
    assert.equal(mapped.length, 23);
    const expected = atlas.claims.filter(c => papers.includes(c.paperId) && c.claimKind === 'theorem');
    assert.deepEqual(mapped.sort(), expected.map(c => c.id).sort());
    assert(!atlas.evidence.some(e => e.kind === 'formal' && mapped.includes(e.claimId)));
    assert(!mapped.includes('N3-interior-demo@1'));
    assert(!JSON.stringify(modules).includes('PRIVATE_CANARY'));
});

test('reject missing public records, renumbered claims, different versions and source substitutions', async () => {
    const claims = atlas.claims;
    await assert.rejects(leanModules({ ...atlas, claims: claims.filter(c => c.id !== first) }), /missing public claim/);
    for (const patch of [{ version: 2 }, { paperId: 'N2' }, { number: 'Theorem 4.1' },
        { sourceUrl: 'https://example.org' }, { sourceVersion: '2013 published edition' }, { claimKind: 'lemma' }]) {
        const changed = claims.map(c => c.id === first ? { ...c, ...patch } : c);
        await assert.rejects(leanModules({ ...atlas, claims: changed }), /Wrong edition/);
    }
    const papers = atlas.papers.map(p => p.id === 'N3' ? { ...p, sourceSha256: '0'.repeat(64) } : p);
    await assert.rejects(leanModules({ ...atlas, papers }), /Wrong edition description/);
});
