import { readFile, lstat } from 'node:fs/promises';
import { createHash } from 'node:crypto';
import assert from 'node:assert/strict';
import { notes } from './notes.mjs';

const editions = {
    C2: [2011, 'https://ora.ox.ac.uk/objects/uuid%3A5d9607c1-46cb-48a5-b448-e3079cd04fec/files/mece8c9c0317b56e1cb9f4763c3c8344b'],
    N2: [2014, 'https://archive.ymsc.tsinghua.edu.cn/pacm_download/192/8699-td14sinum.pdf'],
    S02: [2016, 'https://www.columbia.edu/~qd2125/Res/dy16sinum.pdf'],
    N3: [2017, 'https://www.columbia.edu/~qd2125/Res/ttd17amc.pdf'],
    S12: [2020, 'https://arxiv.org/pdf/2001.00649v2'],
};
export const papers = Object.keys(editions);
export const axioms = ['propext', 'Classical.choice', 'Quot.sound'];
export const toolchain = 'leanprover/lean4:v4.22.0-rc3';
export const mathlib = '68bc12adcc1f725a42c969d4cd2d46af1c71f7c8';

async function read(name) {
    const url = new URL(name, import.meta.url);
    assert((await lstat(url)).isFile(), name);
    return (await readFile(url, 'utf8')).replaceAll('\r\n', '\n');
}

export async function readModule(id) {
    assert(papers.includes(id));
    assert((await lstat(new URL('Nonlocal', import.meta.url))).isDirectory());
    const source = await read('Nonlocal/' + id + '.lean');
    const sha256 = createHash('sha256').update(source).digest('hex');
    const steps = {};
    const chunks = source.split(/^-- claim: /m).slice(1);
    for (const chunk of chunks) {
        const claimId = chunk.split('\n')[0];
        assert(claimId.startsWith(id + '-') && Object.hasOwn(notes, claimId), claimId);
        assert(!steps[claimId], 'Duplicate ' + claimId);
        const match = chunk.match(/\ntheorem (\w+) [\s\S]*?\n#print axioms \1\b/);
        assert(match, 'Missing declaration or axiom audit for ' + claimId);
        const [summary, pending, summaryZh, pendingZh] = notes[claimId];
        const start = source.indexOf('-- claim: ' + claimId + '\n') + ('-- claim: ' + chunk.slice(0, match.index + 1)).length;
        const stop = start + match[0].trim().length;
        steps[claimId] = { name: match[1], start, stop, summary, pending, summaryZh, pendingZh };
    }
    assert.deepEqual(Object.keys(steps).sort(), Object.keys(notes).filter(k => k.startsWith(id + '-')).sort());
    return { source, sha256, steps };
}

// Only the five fixed modules are eligible. An audit of a lemma never changes
// a source claim, review, correction, verdict or formal evidence record.
export async function leanModules(atlas) {
    const audit = JSON.parse(await read('audit.json'));
    assert.equal((await read('lean-toolchain')).trim(), toolchain);
    assert((await read('lakefile.toml')).includes('rev = "' + mathlib + '"'));
    assert.equal(audit.toolchain, toolchain);
    assert.equal(audit.mathlib, mathlib);
    const result = {};
    for (const id of papers) {
        const [year, url] = editions[id];
        const paper = atlas.papers.find(p => p.id === id);
        assert(paper?.tier === 'core' && paper.versionYear === year, 'Source paper mismatch: ' + id);
        const mod = await readModule(id);
        const record = audit.modules[id];
        assert.equal(record.sha256, mod.sha256, 'Recheck modified Lean source: ' + id);
        for (const [key, step] of Object.entries(mod.steps)) {
            const c = atlas.claims.find(c => c.id === key);
            const number = key.split('@')[0].slice(id.length + 1).replace(/^(theorem-|[tT])/, '').replaceAll('-', '.');
            assert(c?.paperId === id && c.claimKind === 'theorem' && c.number === 'Theorem ' + number && c.sourceUrl === url &&
                key.endsWith('@' + c.version), 'Wrong edition or missing public claim: ' + key);
            assert.deepEqual(record.declarations[step.name], axioms, key);
        }
        result[id] = { ...mod, toolchain, mathlib, axioms };
    }
    return result;
}
