"""Regenerate the archived tests and check the new witnesses in exact arithmetic.

Only use the exact source archive. The exhaustive replay needs g++ with the
flags used by the deposited verifier, including -mpopcnt on x86-64.
"""
from fractions import Fraction as Q
from math import comb
from hashlib import sha256
from pathlib import Path
import sys, tempfile, zipfile, subprocess, json


def require(test, context):
    if not test:
        raise ArithmeticError(context)


def replay(path):
    sha = sha256(Path(path).read_bytes()).hexdigest()
    require(sha == 'a74aeeeb93c0aa068f3467b9e154f7022b4467d7ae6dde831256de1502e69093', sha)
    files = {}
    with tempfile.TemporaryDirectory() as tmp, zipfile.ZipFile(path) as z:
        for name in z.namelist():
            if name.startswith('verification/') and not name.endswith('/'):
                p = Path(name).relative_to('verification')
                require('..' not in p.parts and not p.is_absolute(), name)
                f = Path(tmp) / p
                f.parent.mkdir(parents=True, exist_ok=True)
                f.write_bytes(z.read(name))
                files[str(p)] = f.read_bytes()

        def run(name, *args):
            return subprocess.run([sys.executable, '-I', name, *args], cwd=tmp,
                                  stdout=subprocess.PIPE, timeout=600, check=True).stdout

        outputs = {}
        for code, out in [('verify_arcs', 'arcs_results'), ('verify_identities', 'identities_results'),
                          ('torsion/verify_torsion5', 'torsion/torsion_replay'),
                          ('torsion/verify_boolean_torsion', 'torsion/boolean_replay')]:
            raw = run(code + '.py')
            require(raw == files[out + '.txt'], out)
            outputs[out] = sha256(raw).hexdigest()
        data = json.loads(run('torsion/verify_torsion5.py', '--rerun'))
        require(data['status'] == 'PASS' and data['independent_tables_agree'], 'rerun')
        require(data['execution']['exhaustive_enumerations_executed_this_run'] == 6, 'six enumerations')
        tables = []
        for name in sorted(files):
            if not name.endswith(('_table.json', '_independent_check.json')):
                continue
            old = json.loads(files[name])
            new = json.loads((Path(tmp) / name).read_bytes())
            old.pop('seconds', None)
            new.pop('seconds', None)
            require(old == new, name)
            tables.append(name)
        require(len(tables) == 6, 'table count')
        return dict(archive=sha, identical_stdout_sha256=outputs,
                    rebuilt_tables_excluding_seconds=tables,
                    execution=data['execution'], minima=data['central_types'])


def sector_test():
    word = '++++++++-+++-+--+-++-+---+--++--++++----'
    signs = [(1 if word[i//2] == '+' else -1)*(-1 if i % 8 == 3 else 1) for i in range(80)]
    require(len(word) == 40 and sum(signs) == 0, 'mean')
    # Work on [0,80) with uniform density 1/80. The phase is x/40.
    def evaluate(step):
        points = sorted({(i - k*step) % 80 for k in (0, 1, 2, 4) for i in range(80)})
        def product(x, k):
            return signs[int(x)]*signs[int((x + k*step) % 80)]
        def integral(f):
            return sum(Q(b-a, 80)*f(a) for a,b in zip(points, points[1:]+[80]))
        d = integral(lambda x: abs(product(x, 1) - (-1)**int(x//20)))
        a,b = (integral(lambda x: product(x,k)) for k in (2,4))
        ratio = (1-4*abs(a)-abs(b))/d
        require(ratio <= 8, step)
        return list(map(str, (step/80, d, a, b, ratio)))
    rows = [evaluate(Q(8))] + [evaluate(8+Q(1, 10**m)) for m in range(1,10)]
    require(rows[0] == ['1/10','1/10','0','1/5','8'], 'sector equality')
    return dict(centered_word=''.join('+' if s==1 else '-' for s in signs),
                columns=['rotation','l1','lag2','lag4','ratio'], rows=rows)


def choose(n,k):
    return comb(n,k) if 0 <= k <= n else 0


def coeff(i,j,s):
    # y^j ((1+y)/2)^i averaged with its transposed monomial
    return (Q(choose(i,s-j),2**i) + Q(choose(j,s-i),2**j))/2


def design(r):
    m = r if r % 2 else r-1
    a = (2**m * Q(3,8)**r + Q(-1,4)**r)/(2**m+1)
    t = 2*(a-Q(-1,4)**r)
    residual = [Q(comb(r,s)*3**(r-s)*5**s,8**r) - t*coeff(m,0,s)
                for s in range(r+1)]
    residual[0] -= a
    weights = {(m,0): t}
    for n in range(r,1,-1):
        i,j = (n+1)//2, n//2
        w = residual[n] / coeff(i,j,n)
        weights[i,j] = w
        for s in range(n+1):
            residual[s] -= w*coeff(i,j,s)
    require(not any(residual) and min(weights.values()) >= 0, r)
    require(sum(weights.values()) == 1-a, 'mass')
    # Independently check every nonconstant Walsh level in the original z variable.
    def level(i,j,s):
        def poly(i,j):
            return sum(Q(comb(i,k)*comb(j,l)*choose(r-i-j,s-k-l)*(-3)**l,5**(k+l))
                       for k in range(min(i,s)+1) for l in range(min(j,s-k)+1))
        return (poly(i,j)+poly(j,i))/(2*comb(r,s))
    if r <= 12:
        for s in range(1,r+1):
            require(sum(w*level(i,j,s) for (i,j),w in weights.items()) == -a, (r,s))
    dual = [comb(r,s)*(2**m*Q(5,8)**s*Q(3,8)**(r-s) +
                       Q(5,4)**s*Q(-1,4)**(r-s))/(2**m+1) for s in range(r+1)]
    require(min(dual) >= 0 and sum(dual) == 1 and dual[0] == a, 'dual')
    return dict(r=r, alpha=str(a), gain=str(a/(1-a)),
                centered_sign_margin=str(Q(7,300)+Q(2,15)*a/(1-a)),
                design={f'{i},{j}': str(w/(1-a)) for (i,j),w in weights.items()} if r <= 8 else None)


if __name__ == '__main__':
    report = dict(replay=replay(sys.argv[1]), semicircle=sector_test(),
                  designs=[design(r) for r in range(1,65)])
    print(json.dumps(report, indent=2))
