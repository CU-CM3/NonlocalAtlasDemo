import test from 'node:test'
import assert from 'node:assert/strict'
import { read } from '../scripts/modules.mjs'
import { modulePath, hash, bindTarget, verifyTargets, entryNames, completeReview, proofIndex, declarationScope } from '../scripts/records.mjs'
import { verifyReport, closure, counts, sourceHashes, collect, verifyCoverage } from '../scripts/report.mjs'

const audit = JSON.parse(read('audit.json'))
const targets = JSON.parse(read('targets.json'))
const first = audit.declarations.find(d => d.claim)
const id = 'P1-result-1@1'

function source() {
  return {
    papers: [{
      id: 'P1', title: 'A test statement', doi: '10.0000/test',
      versionLabel: 'Edition 1', versionYear: 2021, versionUrl: 'https://example.org/v1',
    }],
    claims: [{
      paperId: 'P1', id, version: 1, number: 'Lemma 5', title: 'Sample',
      statement: 'f x ≥ 0', assumptions: ['0 ≤ x'], notation: 'f = id', scope: 'ℝ',
      locator: 'p. 1', sourceUrl: 'https://example.org/v1', sourceVersion: 'Edition 1',
      extractionStatus: 'full_text_statement', claimKind: 'lemma',
    }],
  }
}

function edited(mutate) {
  const report = structuredClone(audit)
  delete report.digest
  mutate(report, report.declarations.find(d => d.name === first.name))
  return { ...report, digest: hash(JSON.stringify(report)) }
}

test('Siblings cannot silently shadow one another with a duplicate source constant', () => {
  const [a, b] = ['NonLocalLib.Kernel.A', 'NonLocalLib.Kernel.B']
  const declarations = [a, b].map(module => ({ name: 'NonLocalLib.Kernel.same', module }))
  const raw = { modules: [{ name: a }, { name: b }], lean: '4.37.1', leanCommit: audit.leanCommit, declarations }
  assert.throws(() => collect(raw, { [a]: '', [b]: '' }, {}),
    /Duplicate constant NonLocalLib\.Kernel\.same in NonLocalLib\.Kernel\.A and NonLocalLib\.Kernel\.B/)
})

test('Theorem-like prose inside a Lean doc comment does not consume a declaration', () => {
  const name = 'NonLocalLib.Application.E5.resolventLimit'
  const row = audit.declarations.find(d => d.name === name)
  assert.equal(row?.claim, 'E5-t7-1@1')
  const module = 'NonLocalLib.Kernel.Check'
  const raw = { modules: [{ name: module, imports: [] }], lean: '4.37.1',
    leanCommit: audit.leanCommit, mathlib: [], declarations: [{
      name: module + '.actual', module, kind: 'theorem', lines: [1, 5], public: true,
      requires: [], axioms: [], signature: 'True',
    }] }
  const sample = '/-- Study the result.\ntheorem spurious in prose.\n/- Nested note. -/\n-/\ntheorem actual : True := trivial'
  assert.equal(collect(raw, { [module]: sample }, {}).declarations.length, 1)
  raw.declarations[0].name = module + '.spurious'
  assert.equal(collect(raw, { [module]: sample }, {}).declarations.length, 0)
})

test('The checked receipt and the sources agree', () => {
  assert.equal(verifyReport(audit, targets), true)
  assert.deepEqual(audit.files, sourceHashes())
  assert.deepEqual(counts(audit, targets), audit.counts)
  assert(audit.counts.usedKernelTheorems > 0)
  assert(audit.counts.mappedTheorems >= audit.counts.targets)
  assert(audit.counts.targets > audit.counts.papers)
  for (const paper of ['N2', 'C2', 'N3', 'S02', 'S12']) {
    const starts = audit.declarations.filter(d => d.claim && targets[d.claim]?.paperId === paper)
    const deps = closure(audit.declarations, starts.map(d => d.name))
    assert(deps.some(n => n.startsWith('NonLocalLib.Kernel.')), paper + ' does not use the library')
  }
})

test('Lean reports the instantiated section variables and the local hypotheses', () => {
  for (const d of audit.declarations) assert(d.signature?.trim(), d.name)
  const d = audit.declarations.find(row => row.name === 'NonLocalLib.Application.E3.signedEnergy')
  for (const term of ['MeasurableSpace X', 'MeasureTheory.SFinite μ', '1 < p',
    'EffectiveWeight.Law Φ p L', 'SignedTest.FiniteTest']) assert(d.signature.includes(term), term)
  const localUrl = new URL('file:/fixture.lean').href
  for (const value of ['', undefined, localUrl]) {
    const report = edited((_, row) => { row.signature = value })
    assert.throws(() => verifyReport(report, targets))
  }
})

test('Declaration ranges point to an exact marker and a theorem with a scope note', () => {
  for (const d of audit.declarations.filter(d => d.claim)) {
    const lines = read(modulePath(d.module)).split('\n')
    assert.equal(lines[d.start - 2], '-- claim: ' + d.claim)
    const proof = lines.slice(d.start - 1, d.end).join('\n')
    assert.match(proof, /^\/--[\s\S]+?-\/\s*(?:@\[.*\]\s*)?(?:theorem|lemma)\s/)
    assert.match(proof, /:=/)
    assert.equal(d.kind, 'theorem')
  }
})

test('Changing the edition, locator, conditions, scope or meaning invalidates the match', () => {
  const expected = { [id]: bindTarget(source(), id) }
  for (const field of ['title', 'statement', 'notation', 'assumptions', 'number', 'locator',
    'sourceVersion', 'scope', 'sourceUrl', 'extractionStatus', 'claimKind']) {
    const a = source()
    const c = a.claims[0]
    c[field] = field === 'assumptions' ? ['0 < x'] : c[field] + 'x'
    assert.throws(() => verifyTargets(a, expected, [id]), /changed for/)
  }
  const a = source()
  a.papers[0].versionLabel = 'Edition 2'
  assert.throws(() => verifyTargets(a, expected, [id]), /changed for/)
  const b = source()
  Object.assign(b.claims[0], { workflow: 'finished', priority: 99, verdict: 'refuted' })
  verifyTargets(b, expected, [id])
})

test('Wrong versions, duplicates, post-cutoff sources and insecure links fail closed', () => {
  const a = source()
  a.claims[0].version = 2
  assert.throws(() => bindTarget(a, id), /Version mismatch/)
  const b = source()
  b.claims.push(b.claims[0])
  assert.throws(() => bindTarget(b, id), /one record/)
  const c = source()
  c.papers[0].versionYear = 2024
  assert.throws(() => bindTarget(c, id), /cutoff/)
  const d = source()
  d.claims[0].sourceUrl = 'http://example.org'
  assert.throws(() => bindTarget(d, id))
  assert.throws(() => verifyTargets(source(), {}, [id]), /Unbound/)
})

test('Whitelist releases exclude counterexamples and distinguish examples from steps', () => {
  assert.equal(Object.values(targets).some(t => t.kind === 'counterexample'), false)
  assert.equal(audit.declarations.some(d => d.scope === 'counterexample'), false)
  assert.equal(targets['N3-interior-demo@1'].kind, 'experiment')
  const a = source()
  // The test fixture represents a new, unreviewed full-text entry.
  assert.equal(bindTarget(a, id).kind, 'model')
  // Exercise a checked step even when an earlier step gains a whole proof.
  const editions = JSON.parse(read('editions.json'))
  const key = Object.keys(targets).find(k => targets[k].kind === 'step' &&
    k.endsWith('@1') && !targets[k.replace('@1', '@2')])
  assert(key)
  const paperId = targets[key].paperId
  const edition = editions[paperId]
  const sample = source()
  Object.assign(sample.papers[0], { id: paperId, sourceSha256: edition.atlasSha256 })
  Object.assign(sample.claims[0], { id: key, paperId,
    sourceUrl: edition.sourceUrl, sourceVersion: edition.sourceVersion })
  assert.equal(bindTarget(sample, key).kind, 'step')
  sample.claims[0].extractionStatus = 'abstract'
  assert.equal(bindTarget(sample, key).kind, 'model')
  sample.claims[0].extractionStatus = 'full_text_statement'
  sample.claims[0].id = key.replace('@1', '@2')
  sample.claims[0].version = 2
  assert.equal(bindTarget(sample, sample.claims[0].id).kind, 'model')
  const lemma = 'S02-lemma-1@1'
  assert.equal(completeReview(lemma).name, 'NonLocalLib.Application.S02.finite_inverse')
  assert.equal(targets[lemma].kind, 'full')
  assert.equal(targets['S02-lemma-1@2'], undefined)
  a.claims[0].extractionStatus = 'abstract'
  assert.equal(bindTarget(a, id).kind, 'model')
  for (const k of ['A7', 'G8', 'S10', 'I4']) {
    const b = source()
    b.claims[0].paperId = b.papers[0].id = k
    b.claims[0].id = id.replace('P1', k)
    assert.equal(bindTarget(b, b.claims[0].id).kind, 'model')
  }
  for (const t of Object.values(targets)) assert(['full','step','model','experiment','counterexample'].includes(t.kind))
})

test('Revisions need an exact new ID, added assumptions and a note explaining the change', () => {
  const c2 = JSON.parse(read('editions.json')).C2
  const key = 'C2-P7.2@2'
  const a = source()
  Object.assign(a.papers[0], { id: 'C2', sourceSha256: c2.atlasSha256 })
  const c = a.claims[0]
  Object.assign(c, { id: key, version: 2, paperId: 'C2', section: 'theory',
    extractionStatus: 'repaired_statement', sourceUrl: c2.sourceUrl, sourceVersion: c2.sourceVersion })
  assert.throws(() => bindTarget(a, key), /identify the change/)
  c.reviewNotes = ['Zero interaction at the empty set.']
  const record = bindTarget(a, key)
  assert.equal(record.kind, targets[key].kind)
  c.extractionStatus = 'full_text_statement'
  assert.notEqual(bindTarget(a, key).fingerprint, record.fingerprint)
  const previousVersion = c.version - 1
  c.id = key.slice(0, key.lastIndexOf('@') + 1) + previousVersion
  c.version = previousVersion
  assert.equal(bindTarget(a, c.id).kind, 'model')
  assert(!targets[c.id])
})

test('Full coverage is bound to the exact statement, compiled type and transitive source files', () => {
  verifyCoverage(audit, targets)
  const full = Object.keys(targets).filter(key => targets[key].kind === 'full')
  assert(full.length)
  const key = full[0]
  const proof = audit.declarations.find(d => d.claim === key && d.name === completeReview(key).name)
  const fraud = structuredClone(targets)
  const other = Object.keys(fraud).find(k => fraud[k].kind === 'step')
  fraud[other].kind = 'full'
  assert.throws(() => verifyCoverage(audit, fraud), /matching coverage review/)
  const ancestor = audit.imports[proof.module].find(n => audit.imports[n])
  assert(ancestor)
  for (const edit of [
    (r,d) => { d.signature += ' altered' },
    (r,d) => { d.name += 'Elsewhere' },
    r => { r.files[modulePath(ancestor)] = '0'.repeat(64) },
    r => { r.files['lake-manifest.json'] = '0'.repeat(64) },
  ]) {
    const copy = structuredClone(audit)
    edit(copy, copy.declarations.find(d => d.name === proof.name))
    assert.throws(() => verifyCoverage(copy, targets), /Reviewed proof changed|different declaration/)
  }
})

test('A real symbol calculation and a reduced model keep distinct scopes', () => {
  const claim = 'N9-result-7@1'
  const step = 'NonLocalLib.Application.N9.LocalLimit.WeakKernels.figureCrossings'
  const model = 'NonLocalLib.Application.N9Zeros.crossing'
  const names = audit.declarations.filter(d => d.claim === claim).map(d => d.name)
  assert(names.includes(step) && names.includes(model))
  const row = proofIndex(claim, [model, step])
  assert.deepEqual(row, {kind: 'step', names: [step, model], steps: [step]})
  assert.equal(declarationScope(claim, step), 'step')
  assert.equal(declarationScope(claim, model), 'model')
  assert.equal(declarationScope(claim, 'NonLocalLib.Application.New.unknown'), 'model')
  assert.throws(() => proofIndex(claim, [model]), /Missing named step/)
})

test('Only the named primary theorem can carry a full proof among supporting steps', () => {
  const id = 'N3-t3-3@1'
  const names = audit.declarations.filter(d => d.claim === id).map(d => d.name)
  const primary = 'NonLocalLib.Application.N3.intervalInverse'
  const secondary = 'NonLocalLib.Application.N3.inverseBound'
  assert(names.includes(primary) && names.includes(secondary))
  const row = proofIndex(id, [secondary, primary])
  assert.deepEqual(row, {kind: 'full', primary, names: [primary, secondary]})
  assert.equal(declarationScope(id, primary), 'full')
  assert.equal(declarationScope(id, secondary), 'step')
  assert.throws(() => proofIndex(id, [secondary]), /Missing complete proof/)
  assert.throws(() => proofIndex(id, [primary, primary]), /distinct proofs/)
  for (const change of ['removed', 'duplicated', 'moved']) {
    const r = structuredClone(audit)
    const p = r.declarations.find(d => d.name === primary)
    if (change === 'removed') r.declarations = r.declarations.filter(d => d !== p)
    if (change === 'duplicated') r.declarations.push(p)
    if (change === 'moved') p.claim = 'N3-t3-5@1'
    assert.throws(() => verifyCoverage(r, targets), /different declaration/)
  }
})

test('Even a recomputed digest cannot upgrade scope or hide an invalid source range or axiom', () => {
  const stale = structuredClone(audit)
  stale.counts.targets++
  assert.throws(() => verifyReport(stale, targets), /digest/)
  const changed = structuredClone(targets)
  changed[first.claim].kind = changed[first.claim].kind === 'full' ? 'step' : 'full'
  assert.throws(() => verifyReport(audit, changed), /Targets differ/)
  const edits = [
    r => { r.files['lake-manifest.json'] = '0'.repeat(64) },
    r => { r.leanCommit = '0'.repeat(40) },
    r => { r.imports['NonLocalLib.Kernel'].push('NonLocalLib.Application.P1') },
    r => { r.imports['NonLocalLib.Kernel'].push('Mathlib') },
    (r, d) => { d.axioms.push('sorryAx') },
    (r, d) => { d.start = 0 },
    (r, d) => { d.start += 0.1 },
    (r, d) => { d.end = 1e8 },
    (r, d) => { d.requires.push('Invented.theorem') },
    (r, d) => { d.name = 'NonLocalLib.Application.P100.' + d.name.split('.').at(-1) },
    (r, d) => { delete d.claim },
  ]
  for (const edit of edits) assert.throws(() => verifyReport(edited(edit), targets), edit.toString())
})

test('Package selection only admits named Lean modules', () => {
  for (const n of ['A', 'NonLocalLib.Kernel...x', 'NonLocalLib.Application.123', '../foo', 'NonLocalLib.Application./x',
    'NonLocalLib.Kernel.x.lean', 'NonLocalLib.Application.Private.notes']) assert.throws(() => modulePath(n))
  assert(entryNames().every(n => Object.hasOwn(audit.files, modulePath(n))))
  assert.throws(() => closure(audit.declarations, ['Missing.theorem']), /Unknown declaration/)
})

test('The cited edition has its own cutoff, scope, bytes and source URL', () => {
  const a = source()
  for (const label of ['arXiv:2101.12345v4, revised 2024', 'revision history 2019–2024',
    'arXiv:2402.00246v1', 'v2024a']) {
    a.claims[0].sourceVersion = label
    assert.throws(() => bindTarget(a, id), /Cited edition cutoff/)
  }
  a.claims[0].sourceVersion = 'Journal edition (2019), pp. 2025–2034'
  assert.equal(bindTarget(a, id).kind, 'model')
  const editions = JSON.parse(read('editions.json'))
  for (const [paper, year] of [['I1', 2015], ['C7', 2018], ['T2', 2016]]) {
    assert.equal(editions[paper].year, year)
    assert(editions[paper].steps.length)
  }
  for (const target of ['P5-result-2@1', 'P5-result-4@1']) assert.equal(targets[target].kind, 'model')
  const r = editions.N3
  // A complete proof can precede partial steps in the same edition.
  const key = r.steps.find(x => x.endsWith('@1') && !r.full?.[x])
  const primary = r.steps.find(x => x.endsWith('@1') && r.full?.[x])
  assert(key && primary)
  const sample = source()
  Object.assign(sample.papers[0], { id: 'N3', sourceSha256: r.atlasSha256 })
  Object.assign(sample.claims[0], { id: key, paperId: 'N3', sourceUrl: r.sourceUrl, sourceVersion: r.sourceVersion })
  assert.equal(bindTarget(sample, key).kind, 'step')
  const full = structuredClone(sample)
  full.claims[0].id = primary
  full.claims[0].section = 'numerics'
  assert.throws(() => bindTarget(full, primary), /mathematical result/)
  full.claims[0].section = 'theory'
  assert.equal(bindTarget(full, primary).kind, 'full')
  sample.papers[0].sourceSha256 = '0'.repeat(64)
  assert.throws(() => bindTarget(sample, key), /digest changed/)
  sample.claims[0].sourceUrl = 'https://example.org/another'
  assert.throws(() => bindTarget(sample, key), /URL changed/)
})

test('Kernel and application names resolve under one library without path aliases', () => {
  assert.equal(modulePath('NonLocalLib'), 'NonLocalLib.lean')
  assert.equal(modulePath('NonLocalLib.Kernel.Profile'), 'NonLocalLib/Kernel/Profile.lean')
  assert.equal(modulePath('NonLocalLib.Application.N14'), 'NonLocalLib/Application/N14.lean')
  for (const old of ['NonlocalKernel', 'Applications.N14', 'NonLocalLib.Applications.N14', 'NonLocalLib.Kernel.A.B'])
    assert.throws(() => modulePath(old))
  assert.deepEqual(audit.imports.NonLocalLib, ['NonLocalLib.Kernel'])
  assert.throws(() => verifyReport(edited(r => { r.imports.NonLocalLib.push('NonLocalLib.Application.N14') }), targets), /Reverse dependency/)
})

test('A separate related model keeps its scope even beside a complete revised proof', () => {
  const id = 'S05-result-2@2'
  const primary = 'NonLocalLib.Application.S05.Reconstruction.dirichlet'
  const other = 'NonLocalLib.Application.S05.stability'
  const names = audit.declarations.filter(d => d.claim === id).map(d => d.name)
  assert(names.includes(primary) && names.includes(other))
  const idx = proofIndex(id, names)
  assert.equal(idx.primary, primary)
  assert.equal(idx.kind, 'full')
  assert.deepEqual(idx.models, [other])
  assert.equal(idx.names[0], primary)
  assert.equal(idx.names.at(-1), other)
  assert.equal(declarationScope(id, primary), 'full')
  assert.equal(declarationScope(id, other), 'model')
  assert.throws(() => proofIndex(id, [primary]), /Missing related model/)
  assert.throws(() => proofIndex(id, [other]), /Missing complete proof/)
})

test('A retained numerical step and new theory cannot exchange editions', () => {
  const primary = JSON.parse(read('editions.json')).N12
  const retained = primary.supportingEditions.find(x => x.steps.includes('N12-result-5@1'))
  assert(retained)
  assert.notEqual(primary.sourceUrl, retained.sourceUrl)
  const sample = source()
  Object.assign(sample.papers[0], { id: 'N12', versionYear: 2016, sourceSha256: null })
  const claim = sample.claims[0]
  Object.assign(claim, { id: 'N12-result-5@1', paperId: 'N12', section: 'numerical',
    sourceUrl: retained.sourceUrl, sourceVersion: retained.sourceVersion })
  assert.equal(bindTarget(sample, claim.id).kind, 'step')
  assert.equal(completeReview(claim.id), null)
  claim.sourceUrl = primary.sourceUrl
  assert.throws(() => bindTarget(sample, claim.id), /Cited URL changed/)
  Object.assign(claim, { id: 'N12-result-3@2', version: 2, section: 'theory',
    extractionStatus: 'repaired_statement', reviewNotes: ['A separately dated edition.'] })
  assert.throws(() => bindTarget(sample, claim.id), /Cited edition changed/)
  claim.sourceVersion = primary.sourceVersion
  assert.equal(bindTarget(sample, claim.id).kind, 'full')
  assert.equal(completeReview(claim.id).source, primary.sha256)
})
