import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { readFileSync, writeFileSync, existsSync } from 'node:fs'
import { resolve } from 'node:path'
import { fileURLToPath } from 'node:url'
import { read, root } from './modules.mjs'

export const hash = text => createHash('sha256').update(text, 'utf8').digest('hex')
export const unique = values => [...new Set(values)].sort()
export const claimPattern = /^-- claim: ([A-Z0-9]+-[a-zA-Z0-9_.-]+@[1-9][0-9]*)$/gm
export const modulePath = name => {
  assert.match(name, /^(NonlocalKernel|Applications)(\.[A-Z][A-Za-z0-9_]*)?$/)
  return name.replace('.', '/') + '.lean'
}

// Only the explicitly named modules in the two entry files may be released.
// A separate completeness check catches forgotten modules at release time.
export function entryNames() {
  return ['NonlocalKernel', 'Applications'].flatMap(group => {
    const children = [...read(modulePath(group)).matchAll(/^public import (\S+)$/gm)].map(m => m[1])
    assert(children.length && children.every(x => x.startsWith(group + '.')), group)
    assert.deepEqual(children, unique(children), 'Duplicate or unsorted imports in ' + group)
    return [group, ...children]
  })
}

export function boundIds(names = entryNames()) {
  return unique(names.filter(n => n.startsWith('Applications.')).flatMap(name => {
    const text = read(modulePath(name))
    const ids = [...text.matchAll(claimPattern)].map(m => m[1])
    assert.equal(ids.length, (text.match(/^\s*--\s*claim\s*:/gmi) || []).length, name + ' invalid claim comment')
    return ids
  }))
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
  // Explicitly separate applications whose source edition could not
  // be rechecked from an identified full-text step.
  const indexedOnly = new Set(['A7', 'G8', 'H3', 'H4', 'H5', 'H10', 'I4', 'N11', 'S10'])
  const differentEdition = new Set(['N5-Eq2.5@1', 'N5-R2@1'])
  const kind = id === 'N5-T2.1@1' ? 'counterexample'
    : differentEdition.has(id) ? 'model'
    : c.extractionStatus === 'derived_example' ? 'experiment'
    : c.extractionStatus === 'full_text_statement' && !indexedOnly.has(p.id) ? 'step' : 'model'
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
