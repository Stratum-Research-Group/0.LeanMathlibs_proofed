import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationRingExtensions.SpecialFiberResidue
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationCompatibility.BlowupCompatibility
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility.ResidueReduction
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm

section
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {C : Subfield Ω} {s : ℕ} {W : Fin s → Ω}

theorem le_natCast (n : ℕ) : w (n : Ω) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact w.map_add_le ih (by simp)

theorem residue_natCast (n : ℕ) : residueMap w (n : Ω) = n := by
  induction n with
  | zero => simp [residue_zero]
  | succ n ih =>
    rw [Nat.cast_succ, residue_add (le_natCast n) (by simp), ih, residue_one, Nat.cast_succ]

theorem residue_aeval_generators (hW : ∀ l, w (W l) ≤ 1) (q : MvPolynomial (Fin s) C)
    (hq : ∀ d, w ((q.coeff d : C) : Ω) ≤ 1) :
    w (evalWeight C W q) ≤ 1 ∧ residueMap w (evalWeight C W q) =
      ∑ d ∈ q.support, residueMap w ((q.coeff d : C) : Ω) * ∏ l, residueMap w (W l) ^ d l := by
  classical
  have he : evalWeight C W q = ∑ d ∈ q.support, ((q.coeff d : C) : Ω) * ∏ l, W l ^ d l := by
    show MvPolynomial.aeval W q = _
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    rfl
  have hp : ∀ d : Fin s →₀ ℕ, w (∏ l, W l ^ d l) ≤ 1 := fun d =>
    le_prod _ _ fun l _ => le_pow (hW l) _
  have hterm : ∀ d ∈ q.support, w (((q.coeff d : C) : Ω) * ∏ l, W l ^ d l) ≤ 1 :=
    fun d _ => le_mul (hq d) (hp d)
  refine ⟨he ▸ le_sum _ _ hterm, ?_⟩
  rw [he, residue_sum _ _ hterm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [residue_mul (hq d) (hp d), residue_prod _ _ fun l _ => le_pow (hW l) _]
  congr 1
  exact Finset.prod_congr rfl fun l _ => residue_pow (hW l) _

theorem algebraicIndependent_residue {r : ℕ} {x : Fin r → Ω} {θ : Ω} (hsh : IsSemistableShape w C x W θ) :
    AlgebraicIndependent (specialFiberResidueField (w := w) C) (fun l => residueMap w (W l)) := by
  classical
  have hW1 := valuation_eq_one w hsh
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra hP0
  have hl : ∀ y : specialFiberResidueField (w := w) C, ∃ c : Ω, c ∈ C ∧ w c ≤ 1 ∧ residueMap w c = y := fun y => y.2
  choose L hLC hL1 hLr using hl
  set PC : MvPolynomial (Fin s) C :=
    ∑ d ∈ P.support, MvPolynomial.monomial d (⟨L (P.coeff d), hLC _⟩ : C) with hPC
  have hcoef : ∀ e, PC.coeff e =
      if e ∈ P.support then (⟨L (P.coeff e), hLC _⟩ : C) else 0 := by
    intro e
    rw [hPC, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
  have hc1 : ∀ e, w ((PC.coeff e : C) : Ω) ≤ 1 := by
    intro e
    rw [hcoef]
    split_ifs
    · exact hL1 _
    · simp
  obtain ⟨d, hd⟩ : P.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.2 fun h => hP0 (MvPolynomial.support_eq_empty.1 h)
  have hwd : w ((PC.coeff d : C) : Ω) = 1 := by
    rw [hcoef, if_pos hd]
    refine valuation_eq_one_of_residue_ne_zero (hL1 _) ?_
    show residueMap w (L (P.coeff d)) ≠ 0
    rw [hLr]
    exact_mod_cast MvPolynomial.mem_support_iff.1 hd
  have h1 := hsh.2.1 PC hc1 ⟨d, hwd⟩
  obtain ⟨hle, hres⟩ := residue_aeval_generators (fun l => (hW1 l).le) PC hc1
  have hsub : PC.support ⊆ P.support := by
    intro e he
    by_contra hn
    exact MvPolynomial.mem_support_iff.1 he (by rw [hcoef, if_neg hn])
  have hsum : residueMap w (evalWeight C W PC) = MvPolynomial.aeval (fun l => residueMap w (W l)) P := by
    rw [hres, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    rw [Finset.sum_subset hsub fun e _ he => by
      rw [show PC.coeff e = 0 by
        by_contra h
        exact he (MvPolynomial.mem_support_iff.2 h)]
      simp [residue_zero]]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [hcoef, if_pos he]
    show residueMap w (L (P.coeff e)) * _ = _
    rw [hLr]
    rfl
  have h0 := (residue_eq_zero_iff hle).1 (hsum.trans hP)
  rw [h1] at h0
  exact lt_irrefl _ h0

end

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility.ResidueReduction
