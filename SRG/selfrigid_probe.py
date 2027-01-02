"""Small-w SelfRigid block-automaton SAT probe for near w."""
import time
from pysat.solvers import Solver


class SelfRigidInst:
    def __init__(self, w, P, m, nonconst=True):
        self.w = w
        self.P = P
        self.m = m
        self.N = m * P
        self.NC = 2 * w + 1
        self.nv = 0
        self.V = {}
        self.Z = {}
        self.FS = {}
        self.cl = []
        self._build(nonconst)

    def new(self):
        self.nv += 1
        return self.nv

    def st(self, s, t, i):
        k = (s, t, i)
        if k not in self.V:
            self.V[k] = self.new()
        return self.V[k]

    def z(self, t):
        # P-periodic left boundary
        t = t % self.P
        if t not in self.Z:
            self.Z[t] = self.new()
        return self.Z[t]

    def f(self, s, t):
        k = (s, t)
        if k not in self.FS:
            self.FS[k] = self.new()
        return self.FS[k]

    def eq(self, a, b):
        self.cl += [[-a, b], [a, -b]]

    def rule_cl(self, a, b, c, r):
        u = self.new()
        self.cl += [[-b, u], [-c, u], [b, c, -u], [-a, -u, -r], [-a, u, r], [a, -u, r], [a, u, -r]]

    def _build(self, nonconst):
        w, P, N, NC = self.w, self.P, self.N, self.NC
        for s in (0, 1):
            for t in range(N):
                for i in range(NC):
                    if i == 0:
                        self.rule_cl(self.z(t), self.st(s, t, 0), self.st(s, t, 1), self.st(s, t + 1, 0))
                    elif i == NC - 1:
                        self.rule_cl(self.st(s, t, NC - 2), self.st(s, t, NC - 1), self.f(s, t), self.st(s, t + 1, NC - 1))
                    else:
                        self.rule_cl(self.st(s, t, i - 1), self.st(s, t, i), self.st(s, t, i + 1), self.st(s, t + 1, i))

        # Shared start state A across both kinds, and both return to A at t = N
        for i in range(NC):
            a = self.st(0, 0, i)
            self.eq(a, self.st(1, 0, i))
            self.eq(a, self.st(0, N, i))
            self.eq(a, self.st(1, N, i))

        # Column 0 is P-periodic and identical across both kinds
        for t in range(N + 1):
            base = self.st(0, t % P, w)
            self.eq(base, self.st(0, t, w))
            self.eq(base, self.st(1, t, w))

        # Left-ray coupling h(t) = z(t) OR x(t, -w) is P-periodic and identical across both kinds
        # Equivalently: for each t in 0..N-1, if z(t) == 0 then st(s, t, 0) == st(0, t % P, 0)
        for t in range(N):
            zt = self.z(t)
            base0 = self.st(0, t % P, 0)
            for s in (0, 1):
                a = self.st(s, t, 0)
                if s == 0 and t < P:
                    continue
                self.cl += [[zt, base0, -a], [zt, -base0, a]]

        # At least one tick r < N where column -1 differs between kind 0 and kind 1
        diff_lits = []
        for t in range(N):
            d = self.new()
            a = self.st(0, t, w - 1)
            b = self.st(1, t, w - 1)
            # d -> (a != b)
            self.cl += [[-d, a, b], [-d, -a, -b]]
            diff_lits.append(d)
        self.cl.append(diff_lits)

        # Non-constant column 0 over period P
        if nonconst:
            for want in (1, 0):
                aux = []
                for t in range(P):
                    x = self.new()
                    aux.append(x)
                    v = self.st(0, t, w)
                    self.cl += [[-x, v], [x, -v]] if want else [[-x, -v], [x, v]]
                self.cl.append(aux)

    def solve(self, name="cadical153"):
        with Solver(name=name, bootstrap_with=self.cl) as sv:
            if not sv.solve():
                return None
            m = set(x for x in sv.get_model() if x > 0)
            A = sum((1 << i) for i in range(self.NC) if self.st(0, 0, i) in m)
            z = [1 if self.z(t) in m else 0 for t in range(self.P)]
            c0 = [1 if self.st(0, t, self.w) in m else 0 for t in range(self.P)]
            diffs = [t for t in range(self.N) if (self.st(0, t, self.w - 1) in m) != (self.st(1, t, self.w - 1) in m)]
            return {"A": A, "z": z, "col0": c0, "diffs": diffs}


if __name__ == "__main__":
    t0 = time.time()
    for w in (1, 2, 3):
        for P in range(2, 13):
            for m in (1, 2):
                inst = SelfRigidInst(w, P, m)
                res = inst.solve()
                if res is not None:
                    print(f"SAT w={w} P={P} m={m} N={m*P}: A={bin(res['A'])} diffs={res['diffs'][:5]} ({time.time()-t0:.2f}s)")
                    break
            else:
                continue
            break
    print(f"Done in {time.time()-t0:.2f}s")
