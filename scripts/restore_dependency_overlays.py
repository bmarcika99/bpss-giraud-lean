#!/usr/bin/env python3
"""Apply recorded dependency overlays in a NEW release checkout, not the original project."""
import json, pathlib, subprocess, sys
root = pathlib.Path(__file__).resolve().parents[1]
meta = json.loads((root / 'dependency-overlays' / 'manifest.json').read_text())
for dep in meta['overlays']:
    repo = root / meta['packagesDir'] / dep['name']
    if not repo.is_dir():
        sys.exit(f"Missing {repo}; materialize the pinned Lake dependencies first.")
    head = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=repo, text=True).strip()
    if head != dep['head']:
        sys.exit(f"Wrong dependency revision for {dep['name']}: {head}; expected {dep['head']}")
    patch = root / 'dependency-overlays' / dep['patch']
    if subprocess.run(['git', 'apply', '--reverse', '--check', str(patch)], cwd=repo, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode == 0:
        print(f"Already applied: {dep['name']}")
        continue
    if subprocess.check_output(['git', 'status', '--porcelain'], cwd=repo):
        sys.exit(f"Refusing to apply overlay to dirty dependency {dep['name']}")
    subprocess.run(['git', 'apply', '--check', str(patch)], cwd=repo, check=True)
    subprocess.run(['git', 'apply', str(patch)], cwd=repo, check=True)
    print(f"Applied: {dep['name']}")
