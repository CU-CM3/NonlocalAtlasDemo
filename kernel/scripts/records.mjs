import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { readFileSync, writeFileSync, existsSync } from 'node:fs'
import { resolve } from 'node:path'
import { fileURLToPath } from 'node:url'
import { read, root, groups } from './modules.mjs'

export const hash = text => createHash('sha256').update(text, 'utf8').digest('hex')
export const unique = values => [...new Set(values)].sort()
export const claimPattern = /^-- claim: ([A-Z0-9]+-[a-zA-Z0-9_.-]+@[1-9][0-9]*)$/gm
export const modulePath = name => {
  assert.match(name, /^NonLocalLib(?:\.(Kernel|Application)(?:\.[A-Z][A-Za-z0-9_]*)?)?$/)
  return name.replaceAll('.', '/') + '.lean'
}

// Only the explicitly named modules in the two entry files may be released.
// A separate completeness check catches forgotten modules at release time.
export function entryNames() {
  return ['NonLocalLib', ...groups.flatMap(group => {
    const children = [...read(modulePath(group)).matchAll(/^public import (\S+)$/gm)].map(m => m[1])
    assert(children.length && children.every(x => x.startsWith(group + '.')), group)
    assert.deepEqual(children, unique(children), 'Duplicate or unsorted imports in ' + group)
    return [group, ...children]
  })]
}

export function boundIds(names = entryNames()) {
  return unique(names.filter(n => n.startsWith('NonLocalLib.Application.')).flatMap(name => {
    const text = read(modulePath(name))
    const ids = [...text.matchAll(claimPattern)].map(m => m[1])
    assert.equal(ids.length, (text.match(/^\s*--\s*claim\s*:/gmi) || []).length, name + ' invalid claim comment')
    return ids
  }))
}

// Every positive step needs an explicit result ID in a dated source record.
// "full_text_statement" describes extraction. It cannot grant step status.
const editions = JSON.parse(read('editions.json'))
const reviewed = new Map()
// An older source can support steps that remain unchanged when the
// primary review switches to a separately dated manuscript. Every such
// step is checked under its own edition. Only the primary record can
// carry a complete proof; there is no lookup by paper alone.
function editionRows(paperId, entry) {
  const auxiliary = entry.supportingEditions ?? []
  assert(Array.isArray(auxiliary), 'Invalid supporting editions for ' + paperId)
  for (const edition of auxiliary) {
    assert.deepEqual(Object.keys(edition).sort(),
      ['atlasSha256', 'sha256', 'sourceUrl', 'sourceVersion', 'steps', 'year'],
      'A supporting edition may register steps only for ' + paperId)
    assert(edition.steps.length && (entry.sourceUrl !== edition.sourceUrl ||
      entry.sourceVersion !== edition.sourceVersion), 'Missing separate edition for ' + paperId)
  }
  return [entry, ...auxiliary].map(source => [paperId, source])
}
for (const [paperId, entry] of Object.entries(editions).flatMap(([p, e]) => editionRows(p, e))) {
  assert.match(paperId, /^[A-Z]+[0-9]+$/)
  assert(Number.isSafeInteger(entry.year) && entry.year > 0 && entry.year <= 2021, 'Edition cutoff ' + paperId)
  assert.equal(new URL(entry.sourceUrl).protocol, 'https:')
  assert(entry.sourceVersion && Array.isArray(entry.steps))
  for (const sha of [entry.sha256, entry.atlasSha256]) if (sha !== null) assert.match(sha, /^[0-9a-f]{64}$/)
  assert.deepEqual(entry.steps, unique(entry.steps), 'Unsorted or duplicate step IDs for ' + paperId)
  for (const [id, match] of Object.entries(entry.full ?? {})) {
    assert(entry.steps.includes(id) && id !== entry.counterexample, 'Unregistered full proof ' + id)
    assert(entry.sha256 && match.source === entry.sha256, 'Full proof needs the exact edition ' + id)
    if (entry.atlasSha256) assert.equal(entry.atlasSha256, entry.sha256, 'Different source bytes ' + id)
    assert.match(match.target, /^[0-9a-f]{64}$/)
    assert.match(match.revision, /^[a-f0-9]{40}$/)
    assert.match(match.proof, /^[0-9a-f]{64}$/)
    assert.match(match.name, /^NonLocalLib\.Application\.[A-Z][a-zA-Z0-9_.']+$/)
    if (Object.hasOwn(match, 'models')) {
      const models = match.models
      assert(Array.isArray(models) && models.length && models.every(name =>
        typeof name === 'string' && name.startsWith('NonLocalLib.Application.') && name !== match.name),
        'A complete proof cannot also be a model ' + id)
      assert.deepEqual(models, unique(models), 'Duplicate or unsorted related models ' + id)
    }
    assert(typeof match.correspondence === 'string' && match.correspondence.trim(), 'Missing correspondence ' + id)
  }
  for (const [id, names] of Object.entries(entry.checkedSteps ?? {})) {
    assert(entry.steps.includes(id) && !entry.full?.[id] && id !== entry.counterexample,
      'Mixed scopes require partial coverage ' + id)
    assert(Array.isArray(names) && names.length && names.every(x => typeof x === 'string' && x.startsWith('NonLocalLib.Application.')),
      'Missing named steps ' + id)
    assert.deepEqual(names, unique(names), 'Invalid named steps ' + id)
  }
  for (const id of [...entry.steps, ...[entry.counterexample].filter(Boolean)]) {
    assert(id.startsWith(paperId + '-') && !reviewed.has(id), 'Invalid source registration for ' + id)
    reviewed.set(id, entry)
  }
}

// Full coverage is an explicit mathematical review of one fixed statement
// and one compiled declaration. It is never inferred from the number of steps.
export function completeReview(id) {
  const all = reviewed.get(id)?.full
  return all && Object.hasOwn(all, id) ? all[id] : null
}

export function registeredKind(id) {
  if (id === 'N3-interior-demo@1') return 'experiment'
  const entry = reviewed.get(id)
  if (!entry) return 'model'
  if (completeReview(id)) return 'full'
  return entry.counterexample === id ? 'counterexample' : 'step'
}

// Only the named theorem discharges a complete result. A second
// declaration linked to the same version keeps its own step status.
export function declarationScope(id, name) {
  const kind = registeredKind(id)
  const steps = reviewed.get(id)?.checkedSteps?.[id]
  if (steps) return steps.includes(name) ? 'step' : 'model'
  if (kind === 'full' && completeReview(id).models?.includes(name)) return 'model'
  return kind === 'full' && completeReview(id).name !== name ? 'step' : kind
}

export function proofIndex(id, names) {
  const kind = registeredKind(id)
  assert(names.length && new Set(names).size === names.length, 'Expected distinct proofs ' + id)
  const steps = reviewed.get(id)?.checkedSteps?.[id]
  if (steps) {
    assert(steps.every(name => names.includes(name)), 'Missing named step ' + id)
    const models = names.filter(name => !steps.includes(name))
    assert(models.length, 'No model remains in a mixed record ' + id)
    return { kind, names: [...steps, ...models], steps }
  }
  if (kind !== 'full') return { kind, names }
  const primary = completeReview(id).name
  assert(names.includes(primary), 'Missing complete proof ' + id)
  const models = completeReview(id).models
  if (models) {
    assert(models.every(name => names.includes(name)), 'Missing related model ' + id)
    const steps = names.filter(name => name !== primary && !models.includes(name))
    return { kind, primary, names: [primary, ...steps, ...models], models }
  }
  return { kind, primary, names: [primary, ...names.filter(name => name !== primary)] }
}

export function checkRegistrations(targets) {
  for (const id of reviewed.keys()) assert(Object.hasOwn(targets, id), 'Unbound source registration ' + id)
  for (const [id, t] of Object.entries(targets)) {
    assert.equal(t.kind, registeredKind(id), 'Scope mismatch ' + id)
    if (t.kind === 'full')
      assert.equal(t.fingerprint, completeReview(id).target, 'Full statement changed ' + id)
  }
}

function sourceKind(c, p) {
  // Only discard explicit pagination. A range of revision dates must remain visible.
  const label = c.sourceVersion.replace(/\b(?:pp?\.|pages?)\s*\d+\s*[-–—]\s*\d+\b/gi, '')
    .replace(/\barxiv:\s*(\d{2})(?:0[1-9]|1[012])\.\d{4,5}(?:v\d+)?\b/gi, (_, year) => {
      assert(Number(year) <= 21, 'Cited edition cutoff ' + c.id)
      return ''
    })
  const years = [...label.matchAll(/(?<!\d)(19\d{2}|20\d{2})(?!\d)/g)].map(m => Number(m[1]))
  assert(years.every(y => y <= 2021), 'Cited edition cutoff ' + c.id)
  const kind = registeredKind(c.id)
  if (kind === 'experiment') return c.extractionStatus === 'derived_example' ? kind : 'model'
  const entry = reviewed.get(c.id)
  if (!entry) return 'model'
  if (c.extractionStatus === 'repaired_statement') {
    assert(Number.isInteger(c.version) && c.version > 1, 'Revision requires a new version ' + c.id)
    assert(c.scope?.trim() && Array.isArray(c.reviewNotes) && c.reviewNotes.some(n => n.trim()),
      'Revision must identify the change ' + c.id)
  } else if (c.extractionStatus !== 'full_text_statement') return 'model'
  assert.equal(c.sourceVersion, entry.sourceVersion, 'Cited edition changed for ' + c.id)
  assert.equal(c.sourceUrl, entry.sourceUrl, 'Cited URL changed for ' + c.id)
  assert.equal(p.sourceSha256 ?? null, entry.atlasSha256, 'Paper digest changed for ' + c.id)
  return kind
}

// Fix the mathematical object, not any later opinion about it. Reviews,
// workflow, priority and verdict are deliberately outside this fingerprint.
export function bindTarget(atlas, id) {
  const selectOne = (items, key) => {
    const matches = items.filter(x => x.id === key)
    assert.equal(matches.length, 1, 'Expected one record for ' + key)
    return matches[0]
  }
  const c = selectOne(atlas.claims, id)
  const p = selectOne(atlas.papers, c.paperId)
  assert(c.id.startsWith(p.id + '-') && c.id.endsWith('@' + c.version), 'Version mismatch ' + id)
  assert(Number.isInteger(p.versionYear) && p.versionYear > 0 && p.versionYear <= 2021, 'Edition cutoff ' + id)
  assert(c.assumptions?.length && c.statement && c.locator && c.sourceVersion, 'Incomplete target ' + id)
  for (const url of [p.versionUrl, c.sourceUrl]) assert.equal(new URL(url).protocol, 'https:', id)
  const basis = [p.id, p.title, p.doi, p.versionLabel, p.versionYear, p.versionUrl,
    c.id, c.version, c.paperId, c.number, c.title, c.statement, c.assumptions,
    c.notation, c.scope, c.locator, c.sourceUrl, c.sourceVersion, c.extractionStatus, c.claimKind]
  const kind = sourceKind(c, p)
  if (kind === 'full') assert.equal(c.section, 'theory', 'Full proof must be a mathematical result ' + id)
  return { paperId: p.id, year: p.versionYear, kind, fingerprint: hash(JSON.stringify(basis)) }
}

export function verifyTargets(atlas, targets, ids = boundIds()) {
  assert.deepEqual(Object.keys(targets).sort(), ids, 'Unbound or extra targets')
  for (const id of ids) {
    assert.deepEqual(targets[id], bindTarget(atlas, id),
      'Source, edition or mathematical statement changed for ' + id + '. Recheck the mapping and version.')
  }
}

export function extendTargets(atlas) {
  const path = resolve(root, 'targets.json')
  const records = existsSync(path) ? JSON.parse(read('targets.json')) : {}
  const ids = boundIds()
  for (const id of ids) records[id] ??= bindTarget(atlas, id)
  // Never silently rewrite an existing fingerprint or drop a retired claim.
  verifyTargets(atlas, records, ids)
  writeFileSync(path, JSON.stringify(Object.fromEntries(ids.map(id => [id, records[id]])), null, 2) + '\n')
  return ids
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const [path, flag] = process.argv.slice(2)
  assert(path, 'Pass the path to the public Atlas JSON')
  const atlas = JSON.parse(readFileSync(path, 'utf8'))
  if (flag === '--add') extendTargets(atlas)
  const data = JSON.parse(read('targets.json'))
  verifyTargets(atlas, data)
  console.log(Object.keys(data).length + ' exact, versioned targets in ' +
    unique(Object.values(data).map(x => x.paperId)).length + ' papers.')
}
