import assert from 'node:assert/strict'
import { entryNames, modulePath, hash, unique, claimPattern, boundIds, verifyTargets, checkRegistrations, completeReview, proofIndex } from './records.mjs'
import { read } from './modules.mjs'

export const standard = ['Classical.choice', 'Quot.sound', 'propext']
export const tools = ['scripts/Inspect.lean', 'scripts/modules.mjs', 'scripts/records.mjs',
  'scripts/report.mjs', 'scripts/audit.mjs']
export const inputs = () => [
  'lean-toolchain', 'lakefile.toml', 'lake-manifest.json', 'targets.json', 'editions.json', ...tools,
  ...entryNames().map(modulePath),
].sort()
export const sourceHashes = () => Object.fromEntries(inputs().map(p => [p, hash(read(p))]))

export function pin() {
  const lake = read('lakefile.toml')
  const toolchain = read('lean-toolchain').trim()
  const manifest = JSON.parse(read('lake-manifest.json'))
  const mathlib = manifest.packages.find(p => p.name === 'mathlib')
  assert.equal(manifest.name, 'NonLocalLib')
  assert.equal(toolchain, 'leanprover/lean4:v4.37.1')
  assert.equal(mathlib.inputRev, 'v4.37.1')
  assert.equal(mathlib.rev, '58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf')
  assert(lake.includes('rev = "' + mathlib.inputRev + '"'))
  assert.match(lake, /autoImplicit\s*=\s*false/)
  assert.equal(manifest.packages.length, 9)
  for (const p of manifest.packages) {
    assert.equal(p.type, 'git')
    assert.match(p.name, /^[A-Za-z0-9_-]+$/)
    assert.match(p.rev, /^[0-9a-f]{40}$/)
    assert.match(p.url, /^https:\/\/github\.com\/[A-Za-z0-9_-]+\/[a-zA-Z0-9_.-]+$/)
  }
  return { toolchain, mathlib: mathlib.rev, version: lake.match(/^version = "(.+)"$/m)[1] }
}

export function sources() {
  return Object.fromEntries(entryNames().map(n => {
    const source = read(modulePath(n))
    // A supplemental source check. Transitive axiom checks use compiled terms.
    assert.doesNotMatch(source, /(^|\s)(sorry|admit|native_decide|axiom|unsafe|run_cmd|implemented_by|extern|partial_fixpoint)\b/m, n)
    assert.doesNotMatch(source, /(^|\s)import\s+(?:all\s+)?Mathlib\s*$/m, n + ': broad import')
    assert.doesNotMatch(source, /(?:[a-zA-Z]:[\\/](?:Users|Documents)|\/(?:home|Users)\/|file:\/\/|BEGIN .*PRIVATE KEY)/i)
    return [n, source]
  }))
}

function bindNamespace(d, target) {
  assert.match(target.paperId, /^[A-Z]+[0-9]+$/)
  // P1 cannot take a P10 lemma. A named companion module such as
  // NonLocalLib.Application.N3Interior may supply its own sub-namespace.
  const pattern = new RegExp('^NonLocalLib\\.Application\\.' + target.paperId + '(?:[A-Z][A-Za-z0-9_]*)?\\.')
  assert.match(d.name, pattern, 'Wrong application namespace for ' + d.name)
  assert.match(d.module + '.', pattern, 'Wrong application module for ' + d.name)
}

function declared(row, lines) {
  if (!row.public || !row.lines) return false
  const tag = { theorem: 'theorem|lemma', definition: 'def|abbrev', inductive: 'structure|inductive|class' }[row.kind]
  if (!tag) return false
  // Lean includes a leading doc comment in the declaration range. A line of
  // prose starting with "theorem" inside it is not a declaration.
  let code = lines.slice(row.lines[0] - 1, row.lines[1]).join('\n').trimStart()
  if (code.startsWith('/--')) {
    let depth = 1
    let cursor = 3
    while (depth && cursor < code.length) {
      const token = code.slice(cursor, cursor + 2)
      if (token === '/-' || token === '-/') {
        depth += token === '/-' ? 1 : -1
        cursor += 2
      } else cursor++
    }
    if (depth) return false
    code = code.slice(cursor).trimStart()
  }
  const m = code.match(new RegExp('^(?:@\\[.*?\\]\\s*)?(?:noncomputable |protected )?(?:' + tag + ')\\s+([^\\s(:{\\[]+)', 'm'))
  return m && row.name.endsWith('.' + m[1].split('.').at(-1))
}

export function collect(raw, src, targets) {
  const lines = Object.fromEntries(Object.entries(src).map(([n,s]) => [n, s.split('\n')]))
  const names = Object.keys(src).sort()
  assert.deepEqual(raw.modules.map(x => x.name).sort(), names, 'Lean imported a different module set')
  assert.equal(raw.lean, pin().toolchain.split(':v')[1])
  assert.match(raw.leanCommit, /^[0-9a-f]{40}$/)
  const byName = new Map()
  for (const d of raw.declarations) {
    const other = byName.get(d.name)
    if (other) assert.fail('Duplicate constant ' + d.name + ' in ' + other.module + ' and ' + d.module)
    byName.set(d.name, d)
  }
  const visible = new Set()
  for (const d of byName.values()) {
    assert(d.kind !== 'axiom' && d.axioms.every(a => standard.includes(a)), 'Nonstandard axiom ' + d.name)
    assert(d.requires.every(n => byName.has(n)), 'Unresolved local dependency of ' + d.name)
    if (declared(d, lines[d.module])) visible.add(d.name)
  }
  // Only bypass internal constants, never skip a visible intermediate lemma.
  function direct(d) {
    const deps = new Set()
    const seen = new Set([d.name])
    const stack = [...d.requires]
    while (stack.length) {
      const w = stack.pop()
      if (seen.has(w)) continue
      seen.add(w)
      if (visible.has(w)) deps.add(w)
      else stack.push(...byName.get(w).requires)
    }
    return [...deps].sort()
  }
  const declarations = [...visible].sort().map(name => {
    const d = byName.get(name)
    const [start, end] = d.lines
    const text = lines[d.module]
    assert(start > 0 && start <= end && end <= text.length)
    const r = { name, module: d.module, kind: d.kind, start, end, signature: d.signature,
      axioms: unique(d.axioms), requires: direct(d) }
    const id = [...(text[start - 2] ?? '').matchAll(claimPattern)][0]?.[1]
    if (id) {
      assert.equal(d.kind, 'theorem')
      assert(d.module.startsWith('NonLocalLib.Application.'))
      assert(targets[id], 'Unregistered claim ' + id)
      bindNamespace(d, targets[id])
      const proof = text.slice(start - 1, end).join('\n')
      assert.match(proof, /^\/--[\s\S]*?-\/\s*(?:@\[[^\n]*\]\s*)?(theorem|lemma)\s/)
      assert(text.slice(end).includes('#print axioms ' + d.name.split('.').at(-1)),
        'Missing axiom display for ' + name)
      r.claim = id
    }
    return r
  })
  const mapped = declarations.filter(x => x.claim)
  const labels = Object.values(src).flatMap(s => [...s.matchAll(claimPattern)].map(m => m[1]))
  assert.deepEqual(mapped.map(x => x.claim).sort(), labels.sort(), 'Every claim marker must bind a compiled public theorem')
  assert.deepEqual(unique(labels), Object.keys(targets).sort(), 'Claim ids differ from targets.json')
  const imports = Object.fromEntries(raw.modules.sort((a,b) => a.name < b.name ? -1 : 1)
    .map(x => [x.name, unique(x.imports.filter(n => n !== 'Init'))]))
  for (const n of names.filter(n => n === 'NonLocalLib' || n.startsWith('NonLocalLib.Kernel'))) {
    assert(!imports[n].some(i => i.startsWith('NonLocalLib.Application')), 'Kernel imports a paper in ' + n)
  }
  return { ...pin(), leanCommit: raw.leanCommit, constants: raw.declarations.length,
    mathlibModulesUsed: unique(raw.mathlib), imports, declarations }
}

export function closure(declarations, starts) {
  const lookup = new Map(declarations.map(d => [d.name, d]))
  const visited = new Set()
  const stack = [...starts]
  while (stack.length) {
    const name = stack.pop()
    if (visited.has(name)) continue
    const d = lookup.get(name)
    assert(d, 'Unknown declaration ' + name)
    visited.add(name)
    stack.push(...d.requires)
  }
  return [...visited].sort()
}

export function counts(report, targets) {
  const theorems = report.declarations.filter(r => r.kind === 'theorem')
  const mapped = theorems.filter(r => r.claim)
  const kernel = theorems.filter(r => r.module.startsWith('NonLocalLib.Kernel.'))
  const used = new Set(closure(report.declarations, mapped.map(r => r.name)))
  return {
    kernelTheorems: kernel.length,
    usedKernelTheorems: kernel.filter(r => used.has(r.name)).length,
    applicationTheorems: theorems.length - kernel.length,
    mappedTheorems: mapped.length,
    targets: Object.keys(targets).length,
    papers: unique(Object.values(targets).map(t => t.paperId)).length,
  }
}

// Pin the compiled type, assumptions and every local source reachable by
// imports, in addition to the Lean and Mathlib revisions. This intentionally
// excludes unrelated applications and the circular hash of the review itself.
export function coverageDigest(report, d) {
  const queue = [d.module]
  const seen = new Set()
  while (queue.length) {
    const name = queue.pop()
    if (seen.has(name)) continue
    seen.add(name)
    const imports = report.imports[name]
    assert(imports && report.files[modulePath(name)], 'Missing reviewed source ' + name)
    for (const edge of imports)
      if (Object.hasOwn(report.imports, edge)) queue.push(edge)
  }
  const inputs = [...seen].sort().map(name =>
    [name, report.files[modulePath(name)], report.imports[name]])
  return hash(JSON.stringify([report.leanCommit, report.mathlib, report.files['lake-manifest.json'],
    d.name, d.signature, d.axioms, d.claim, inputs]))
}

export function verifyCoverage(report, targets) {
  for (const [id, target] of Object.entries(targets)) {
    const review = completeReview(id)
    if (target.kind !== 'full') {
      assert(!review, 'Missing reviewed binding ' + id)
      continue
    }
    assert(review && review.target === target.fingerprint, 'No matching coverage review ' + id)
    const rows = report.declarations.filter(d => d.claim === id && d.name === review.name)
    assert(rows.length === 1 && rows[0].kind === 'theorem',
      'Full proof uses a different declaration ' + id)
    assert.equal(coverageDigest(report, rows[0]), review.proof, 'Reviewed proof changed ' + id)
  }
}

// Cheap deterministic verification for a web build. Replaying the proofs
// independently still requires running scripts/audit.mjs with Lean installed.
export function verifyReport(report, targets, atlas) {
  assert.equal(report.schema, 1)
  assert.equal(report.leanCommit, '6be762c4573d467cf3159beda61a8e74cc269a36')
  assert.deepEqual(targets, JSON.parse(read('targets.json')), 'Targets differ from the locked records')
  checkRegistrations(targets)
  assert.deepEqual(Object.keys(report.imports).sort(), entryNames().sort())
  assert(Number.isSafeInteger(report.constants) && report.constants >= report.declarations.length)
  for (const [name, imports] of Object.entries(report.imports)) {
    assert(!imports.includes('Mathlib'), 'Unscoped import in ' + name)
    if (name === 'NonLocalLib' || name.startsWith('NonLocalLib.Kernel')) {
      assert(!imports.some(i => i.startsWith('NonLocalLib.Application')), 'Reverse dependency in ' + name)
    }
  }
  const env = pin()
  for (const [k, v] of Object.entries(env)) assert.equal(report[k], v)
  assert.deepEqual(report.files, sourceHashes(), 'Stale source or dependency pin. Replay the Lean audit.')
  const { digest, ...body } = report
  assert.equal(digest, hash(JSON.stringify(body)), 'Receipt digest mismatch')
  assert.deepEqual(report.counts, counts(report, targets))
  const seen = new Set()
  const src = sources()
  const proofs = []
  for (const d of report.declarations) {
    assert(!seen.has(d.name) && d.axioms.every(a => standard.includes(a)), 'Invalid record ' + d.name)
    seen.add(d.name)
    assert(typeof d.signature === 'string' && d.signature.trim(), 'Missing Lean type for ' + d.name)
    assert.doesNotMatch(d.signature, /[\u0000-\u0008\u000b-\u001f]|file:\/\/|[a-zA-Z]:[\\/](?:Users|Documents)|\/(?:home|Users)\//i)
    const lines = src[d.module]?.split('\n')
    assert(lines && Number.isInteger(d.start) && Number.isInteger(d.end) &&
      d.start >= 1 && d.end <= lines.length && d.start <= d.end && declared({ ...d,
      public: true, lines: [d.start, d.end] }, lines), 'Invalid source range for ' + d.name)
    if (d.claim) {
      assert.equal(d.kind, 'theorem')
      assert.equal(lines[d.start - 2], '-- claim: ' + d.claim)
      assert(targets[d.claim])
      bindNamespace(d, targets[d.claim])
      proofs.push(d.claim)
    }
  }
  for (const d of report.declarations) assert(d.requires.every(n => seen.has(n)))
  assert.deepEqual(unique(proofs), boundIds())
  assert.deepEqual(proofs.sort(), Object.values(src).flatMap(s =>
    [...s.matchAll(claimPattern)].map(m => m[1])).sort())
  assert.deepEqual(unique(proofs), Object.keys(targets).sort())
  const grouped = new Map()
  for (const d of report.declarations) if (d.claim) {
    if (!grouped.has(d.claim)) grouped.set(d.claim, [])
    grouped.get(d.claim).push(d.name)
  }
  for (const [id, names] of grouped) assert.equal(proofIndex(id, names).kind, targets[id].kind)
  verifyCoverage(report, targets)
  if (atlas) verifyTargets(atlas, targets)
  return true
}
