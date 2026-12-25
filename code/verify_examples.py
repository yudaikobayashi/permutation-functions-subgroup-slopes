# Verifies the non-affine examples of index 6 (Remark on index 6 in the paper):
# for every c in C u {0}, C = subgroup of index 6 of F_p^*, the map x -> f(x) - c x is a permutation.
EX = {
 13: "0 2 4 6 11 9 12 5 3 1 7 10 8",
 19: "0 2 5 17 10 3 16 15 1 13 12 18 11 9 8 7 6 14 4",
 31: "0 3 6 15 5 26 16 21 27 17 30 28 18 8 11 14 9 20 23 10 29 1 4 7 22 12 2 19 13 25 24",
 37: "0 2 24 10 14 23 35 26 22 34 9 5 33 8 17 21 7 29 31 6 18 30 12 16 20 4 28 32 36 3 27 11 15 19 1 13 25",
}
for p, s in EX.items():
    f = list(map(int, s.split())); assert len(f) == p
    C = sorted({pow(x, 6, p) for x in range(1, p)}); assert len(C) == (p - 1) // 6
    ok = all(len({(f[x] - c * x) % p for x in range(p)}) == p for c in [0] + C)
    affine = all((f[x] - f[0] - (f[1] - f[0]) * x) % p == 0 for x in range(p))
    print("p =", p, "C =", C, "permutation for all c in C u {0}:", ok, " affine:", affine)
