import Desingularization.SemistableReduction.SeriesFamilies.ConeVanishing
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.TorificationLatticeSplits

variable {r c M : ℕ} (wt : ExponentLattice r c →+ ℤ) (g : Fin M → ExponentLattice r c) (q : ℤ) (hM : 0 < M)

def zeroExponentDirections : Finset (Fin c) := Finset.univ.filter fun j => ∀ l, (g l).2.1 j = 0

theorem mem_zeroExponentDirections {g : Fin M → ExponentLattice r c} {j : Fin c} : j ∈ zeroExponentDirections g ↔ ∀ l, (g l).2.1 j = 0 := by
  simp [zeroExponentDirections]

def weightResidue (j : Fin c) : Fin M :=
  ⟨(wt (regularBasisVector r j) % (M : ℤ)).toNat, by
    have h1 := Int.emod_lt_of_pos (wt (regularBasisVector r j)) (by exact_mod_cast hM : (0 : ℤ) < M)
    have h2 := Int.emod_nonneg (wt (regularBasisVector r j)) (by omega : (M : ℤ) ≠ 0)
    omega⟩

theorem coe_weightResidue (j : Fin c) : (((weightResidue wt hM j : ℕ)) : ℤ) = wt (regularBasisVector r j) % (M : ℤ) := by
  have h2 := Int.emod_nonneg (wt (regularBasisVector r j)) (by omega : (M : ℤ) ≠ 0)
  simp [weightResidue, Int.toNat_of_nonneg h2]

def shiftedGenerator (j : Fin c) : ExponentLattice r c := g (weightResidue wt hM j) + ((wt (regularBasisVector r j) / M) * q) • nu r c

def basisVectorSubShifted (j : Fin c) : ExponentLattice r c := regularBasisVector r j - shiftedGenerator wt g q hM j

theorem weight_shiftedGenerator (hg : ∀ l, wt (g l) = (l : ℕ)) (hq : q * wt (nu r c) = M) (j : Fin c) :
    wt (shiftedGenerator wt g q hM j) = wt (regularBasisVector r j) := by
  simp only [shiftedGenerator, map_add, map_zsmul, smul_eq_mul, hg, coe_weightResidue]
  have := Int.emod_add_ediv_mul (wt (regularBasisVector r j)) (M : ℤ)
  linear_combination this + (wt (regularBasisVector r j) / M) * hq

theorem weight_basisVectorSubShifted (hg : ∀ l, wt (g l) = (l : ℕ)) (hq : q * wt (nu r c) = M) (j : Fin c) :
    wt (basisVectorSubShifted wt g q hM j) = 0 := by
  simp [basisVectorSubShifted, weight_shiftedGenerator wt g q hM hg hq]

theorem basisVectorSubShifted_coord {i : Fin c} (hi : i ∈ zeroExponentDirections g) (j : Fin c) :
    (basisVectorSubShifted wt g q hM j).2.1 i = if i = j then 1 else 0 := by
  have := (mem_zeroExponentDirections.1 hi) (weightResidue wt hM j)
  simp [basisVectorSubShifted, shiftedGenerator, regularBasisVector, nu, Pi.single_apply, this]

theorem sum_basisVectorSubShifted_coord (t : Fin c → ℤ) {i : Fin c} (hi : i ∈ zeroExponentDirections g) :
    (∑ j ∈ zeroExponentDirections g, t j • basisVectorSubShifted wt g q hM j).2.1 i = t i := by
  simp only [Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, Prod.smul_snd, Prod.smul_fst, Pi.smul_apply,
    basisVectorSubShifted_coord wt g q hM hi, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]; simp [hi]

def projection : ExponentLattice r c →+ ExponentLattice r c where
  toFun x := x - ∑ j ∈ zeroExponentDirections g, x.2.1 j • basisVectorSubShifted wt g q hM j
  map_zero' := by simp
  map_add' x y := by
    simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel

theorem projection_apply (x : ExponentLattice r c) : projection wt g q hM x = x - ∑ j ∈ zeroExponentDirections g, x.2.1 j • basisVectorSubShifted wt g q hM j := rfl

theorem projection_coord_eq_zero (x : ExponentLattice r c) {i : Fin c} (hi : i ∈ zeroExponentDirections g) : (projection wt g q hM x).2.1 i = 0 := by
  rw [projection_apply, Prod.snd_sub, Prod.fst_sub, Pi.sub_apply, sum_basisVectorSubShifted_coord wt g q hM (fun j => x.2.1 j) hi, sub_self]

theorem projection_eq_self_of_coord_eq_zero {x : ExponentLattice r c} (hx : ∀ i ∈ zeroExponentDirections g, x.2.1 i = 0) : projection wt g q hM x = x := by
  rw [projection_apply, Finset.sum_eq_zero fun j hj => by rw [hx j hj, zero_smul], sub_zero]

theorem projection_add_sum (x : ExponentLattice r c) : projection wt g q hM x + ∑ j ∈ zeroExponentDirections g, x.2.1 j • basisVectorSubShifted wt g q hM j = x := by
  rw [projection_apply, sub_add_cancel]

theorem weight_projection (hg : ∀ l, wt (g l) = (l : ℕ)) (hq : q * wt (nu r c) = M) (x : ExponentLattice r c) :
    wt (projection wt g q hM x) = wt x := by
  rw [projection_apply, map_sub, map_sum,
    Finset.sum_eq_zero (fun j _ => by rw [map_zsmul, weight_basisVectorSubShifted wt g q hM hg hq, smul_zero]), sub_zero]

end Desingularization.SemistableReduction.BallFamilies.TorificationLatticeSplits
