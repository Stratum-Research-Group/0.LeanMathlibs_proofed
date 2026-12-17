import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.LatticeBasisVectors
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit

variable {r c M : ℕ} (wt : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c →+ ℤ) (g : Fin M → Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c) (q : ℤ) (hM : 0 < M)

def freeDirections : Finset (Fin c) := Finset.univ.filter fun j => ∀ l, (g l).2.1 j = 0

theorem mem_freeDirections {g : Fin M → Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c} {j : Fin c} : j ∈ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.freeDirections g ↔ ∀ l, (g l).2.1 j = 0 := by
  simp [Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.freeDirections]

def weightResidue (j : Fin c) : Fin M :=
  ⟨(wt (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.basisMiddle r j) % (M : ℤ)).toNat, by
    have h1 := Int.emod_lt_of_pos (wt (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.basisMiddle r j)) (by exact_mod_cast hM : (0 : ℤ) < M)
    have h2 := Int.emod_nonneg (wt (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.basisMiddle r j)) (by omega : (M : ℤ) ≠ 0)
    omega⟩

theorem weightResidue_coe (j : Fin c) : (((Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.weightResidue wt hM j : ℕ)) : ℤ) = wt (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.basisMiddle r j) % (M : ℤ) := by
  have h2 := Int.emod_nonneg (wt (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.basisMiddle r j)) (by omega : (M : ℤ) ≠ 0)
  simp [Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.weightResidue, Int.toNat_of_nonneg h2]

def shiftedGenerator (j : Fin c) : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c := g (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.weightResidue wt hM j) + ((wt (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.basisMiddle r j) / M) * q) • Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.basisLast r c

def basisMiddleSubShiftedGenerator (j : Fin c) : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c := Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.basisMiddle r j - Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.shiftedGenerator wt g q hM j

theorem weight_shiftedGenerator (hg : ∀ l, wt (g l) = (l : ℕ)) (hq : q * wt (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.basisLast r c) = M) (j : Fin c) :
    wt (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.shiftedGenerator wt g q hM j) = wt (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.basisMiddle r j) := by
  simp only [Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.shiftedGenerator, map_add, map_zsmul, smul_eq_mul, hg, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.weightResidue_coe]
  have := Int.emod_add_ediv_mul (wt (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.basisMiddle r j)) (M : ℤ)
  linear_combination this + (wt (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.basisMiddle r j) / M) * hq

theorem weight_basisMiddleSubShiftedGenerator (hg : ∀ l, wt (g l) = (l : ℕ)) (hq : q * wt (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.basisLast r c) = M) (j : Fin c) :
    wt (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.basisMiddleSubShiftedGenerator wt g q hM j) = 0 := by
  simp [Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.basisMiddleSubShiftedGenerator, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.weight_shiftedGenerator wt g q hM hg hq]

theorem basisMiddleSubShiftedGenerator_coord {i : Fin c} (hi : i ∈ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.freeDirections g) (j : Fin c) :
    (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.basisMiddleSubShiftedGenerator wt g q hM j).2.1 i = if i = j then 1 else 0 := by
  have := (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.mem_freeDirections.1 hi) (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.weightResidue wt hM j)
  simp [Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.basisMiddleSubShiftedGenerator, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.shiftedGenerator, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.basisMiddle, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.basisLast, Pi.single_apply, this]

theorem sum_smul_basisMiddleSubShiftedGenerator_coord (t : Fin c → ℤ) {i : Fin c} (hi : i ∈ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.freeDirections g) :
    (∑ j ∈ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.freeDirections g, t j • Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.basisMiddleSubShiftedGenerator wt g q hM j).2.1 i = t i := by
  simp only [Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, Prod.smul_snd, Prod.smul_fst, Pi.smul_apply,
    Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.basisMiddleSubShiftedGenerator_coord wt g q hM hi, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]; simp [hi]

def projFreeLattice : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c →+ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c where
  toFun x := x - ∑ j ∈ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.freeDirections g, x.2.1 j • Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.basisMiddleSubShiftedGenerator wt g q hM j
  map_zero' := by simp
  map_add' x y := by
    simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel

theorem projFreeLattice_apply (x : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c) : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.projFreeLattice wt g q hM x = x - ∑ j ∈ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.freeDirections g, x.2.1 j • Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.basisMiddleSubShiftedGenerator wt g q hM j := rfl

theorem projFreeLattice_coord_eq_zero (x : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c) {i : Fin c} (hi : i ∈ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.freeDirections g) : (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.projFreeLattice wt g q hM x).2.1 i = 0 := by
  rw [Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.projFreeLattice_apply, Prod.snd_sub, Prod.fst_sub, Pi.sub_apply, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.sum_smul_basisMiddleSubShiftedGenerator_coord wt g q hM (fun j => x.2.1 j) hi, sub_self]

theorem projFreeLattice_eq_self {x : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c} (hx : ∀ i ∈ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.freeDirections g, x.2.1 i = 0) : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.projFreeLattice wt g q hM x = x := by
  rw [Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.projFreeLattice_apply, Finset.sum_eq_zero fun j hj => by rw [hx j hj, zero_smul], sub_zero]

theorem projFreeLattice_add_sum (x : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c) : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.projFreeLattice wt g q hM x + ∑ j ∈ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.freeDirections g, x.2.1 j • Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.basisMiddleSubShiftedGenerator wt g q hM j = x := by
  rw [Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.projFreeLattice_apply, sub_add_cancel]

theorem weight_projFreeLattice (hg : ∀ l, wt (g l) = (l : ℕ)) (hq : q * wt (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.basisLast r c) = M) (x : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c) :
    wt (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.projFreeLattice wt g q hM x) = wt x := by
  rw [Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.projFreeLattice_apply, map_sub, map_sum,
    Finset.sum_eq_zero (fun j _ => by rw [map_zsmul, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.weight_basisMiddleSubShiftedGenerator wt g q hM hg hq, smul_zero]), sub_zero]

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit
