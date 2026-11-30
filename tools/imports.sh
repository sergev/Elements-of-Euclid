#!/bin/sh
# Compare each file's imports with the modules its declarations cite.
# Usage: tools/imports.sh BOOK [--write]   e.g. tools/imports.sh 10
# Needs the book built (make check BOOK=N). --write sets the imports; rebuild after.
# What the book's Lemmas.lean imports is taken as given and not listed.
set -e
book=$1; write=$2
cd "$(dirname "$0")/../lean"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/deps.lean" <<EOF
import Elements.Book$book
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let names := env.header.moduleNames
  let book := \`Elements.Book$book
  -- what Lemmas imports, transitively
  let mut base : NameSet := {}
  let mut todo : Array Name := #[]
  if let some i := names.idxOf? (book ++ \`Lemmas) then
    todo := env.header.moduleData[i]!.imports.map (·.module)
  while h : 0 < todo.size do
    let m := todo[todo.size - 1]
    todo := todo.pop
    unless base.contains m do
      base := base.insert m
      if let some i := names.idxOf? m then
        todo := todo ++ env.header.moduleData[i]!.imports.map (·.module)
  for i in [0:names.size] do
    let m := names[i]!
    unless book.isPrefixOf m && m != book do continue
    let mut deps : NameSet := {}
    for c in env.header.moduleData[i]!.constants do
      for u in c.getUsedConstantsAsSet do
        if let some j := env.getModuleIdxFor? u then
          let n := names[j.toNat]!
          if n != m && (\`Elements).isPrefixOf n && !base.contains n then
            deps := deps.insert n
    let kind := if base.contains m || m == book ++ \`Lemmas then "base" else "file"
    IO.println s!"{kind} {m}: {String.intercalate " " (deps.toList.map toString)}"
EOF
lake env lean "$tmp/deps.lean" > "$tmp/deps.txt" || { cat "$tmp/deps.txt"; exit 1; }
python3 - "$tmp/deps.txt" "$book" "$write" <<'EOF'
import re, sys
deps, book, write = sys.argv[1:4]
def key(m):
    b, _, name = m.partition('.')[2].partition('.')
    first = 0 if name.startswith('Definitions') else 1 if name in ('Lemmas', 'Model') else 2
    return (int(b[4:]), first, name)
n = 0
for line in open(deps):
    m = re.match(r'(base|file) (\S+):(.*)', line)
    if not m: continue
    kind, mod, cited = m.group(1), m.group(2), sorted(m.group(3).split(), key=key)
    if kind == 'base': continue
    path = mod.replace('.', '/') + '.lean'
    src = open(path).read()
    cur = re.findall(r'^import (Elements\.\S+)', src, re.M)
    other = [l for l in re.findall(r'^import .*$', src, re.M) if not l.startswith('import Elements.')]
    want = cited or [f'Elements.Book{book}.Lemmas']
    if want == cur: continue
    n += 1
    print(f'{path}:')
    for x in cur:
        if x not in want: print(f'  - {x}')
    for x in want:
        if x not in cur: print(f'  + {x}')
    if sorted(want) == sorted(cur): print('  order')
    if write == '--write':
        new = ''.join(l + '\n' for l in other + ['import ' + w for w in want])
        open(path, 'w').write(re.sub(r'\A(import .*\n)+', new, src))
print(f'{n} files differ' + (', written' if write == '--write' and n else ''))
EOF
