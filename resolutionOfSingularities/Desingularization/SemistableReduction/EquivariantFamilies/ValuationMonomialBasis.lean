import Desingularization.SemistableReduction.EquivariantFamilies.LaurentMonomialSums
open Set MvPolynomial IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.CoordinateSubstitution
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization Desingularization.AbsorbingWords.HahnSeriesApproximation Desingularization.SemistableReduction.EquivariantActions.ShiftAction

universe u

variable {κ : Type u} [Field κ]

structure ValuationMonomialBasis {r₀ jT : ℕ} (x : Fin r₀ → Desingularization.AbsorbingWords.RealHahnSeries κ) (T : Fin jT → Desingularization.AbsorbingWords.RealHahnSeries κ) where
  r' : ℕ
  c' : ℕ
  b : Module.Basis (Fin r' ⊕ Fin c') ℤ (Fin r₀ ⊕ Fin jT → ℤ)
  hrc : r' + c' = r₀ + jT
  valIndep_monomial : Desingularization.MultiplicativelyIndependentValues (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) (fun j => laurentMonomial (Sum.elim x T) (b (Sum.inl j)))
  hlt : ∀ j, normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ) (laurentMonomial (Sum.elim x T) (b (Sum.inl j))) < 1
  heq1 : ∀ l, normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ) (laurentMonomial (Sum.elim x T) (b (Sum.inr l))) = 1
  hpos : ∀ i j, 0 < b.repr (Pi.single (Sum.inl i) 1) (Sum.inl j)
  hmon : ∀ a, laurentMonomial (Sum.elim x T) a = laurentMonomial (fun o => laurentMonomial (Sum.elim x T) (b o)) (b.repr a)

namespace ValuationMonomialBasis
variable {r₀ jT : ℕ} {x : Fin r₀ → Desingularization.AbsorbingWords.RealHahnSeries κ} {T : Fin jT → Desingularization.AbsorbingWords.RealHahnSeries κ} (D : ValuationMonomialBasis x T)

noncomputable def unitMonomial (l : Fin D.c') : Desingularization.AbsorbingWords.RealHahnSeries κ := laurentMonomial (Sum.elim x T) (D.b (Sum.inr l))
noncomputable def independentMonomial (j : Fin D.r') : Desingularization.AbsorbingWords.RealHahnSeries κ := laurentMonomial (Sum.elim x T) (D.b (Sum.inl j))
noncomputable def monomialExponent (i : Fin r₀) (j : Fin D.r') : ℤ := D.b.repr (Pi.single (Sum.inl i) 1) (Sum.inl j)
noncomputable def unitExponent (i : Fin r₀) (l : Fin D.c') : ℤ := D.b.repr (Pi.single (Sum.inl i) 1) (Sum.inr l)
noncomputable def absUnitExponentSum : ℤ := ∑ i, ∑ l, |D.unitExponent i l|
noncomputable def adjustedMonomial (j : Fin D.r') : Desingularization.AbsorbingWords.RealHahnSeries κ := D.independentMonomial j * (∏ l, D.unitMonomial l) ^ (-D.absUnitExponentSum)
noncomputable def adjustedUnitExponent (i : Fin r₀) (l : Fin D.c') : ℤ := D.unitExponent i l + D.absUnitExponentSum * ∑ j, D.monomialExponent i j

variable (hu : ∀ o, Sum.elim x T o ≠ 0)
include hu

theorem unitMonomial_ne_zero (l) : D.unitMonomial l ≠ 0 := laurentMonomial_ne_zero hu _
theorem independentMonomial_ne_zero (j) : D.independentMonomial j ≠ 0 := laurentMonomial_ne_zero hu _
theorem prod_unitMonomial_ne_zero : (∏ l, D.unitMonomial l) ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => D.unitMonomial_ne_zero hu l
theorem adjustedMonomial_ne_zero (j) : D.adjustedMonomial j ≠ 0 := mul_ne_zero (D.independentMonomial_ne_zero hu j) (zpow_ne_zero _ (D.prod_unitMonomial_ne_zero hu))

theorem independentMonomial_eq_adjustedMonomial_mul_pow (j) : D.independentMonomial j = D.adjustedMonomial j * (∏ l, D.unitMonomial l) ^ D.absUnitExponentSum := by
  rw [adjustedMonomial, mul_assoc, ← zpow_add₀ (D.prod_unitMonomial_ne_zero hu), neg_add_cancel, zpow_zero, mul_one]

theorem laurentMonomial_eq_prod_adjustedMonomial (a : Fin r₀ ⊕ Fin jT → ℤ) :
    laurentMonomial (Sum.elim x T) a = (∏ j, D.adjustedMonomial j ^ D.b.repr a (Sum.inl j)) *
      ∏ l, D.unitMonomial l ^ (D.b.repr a (Sum.inr l) + D.absUnitExponentSum * ∑ j, D.b.repr a (Sum.inl j)) := by
  rw [D.hmon a, laurentMonomial_sum_eq_mul]
  have e : ∀ j, laurentMonomial (Sum.elim x T) (D.b (Sum.inl j)) = D.adjustedMonomial j * (∏ l, D.unitMonomial l) ^ D.absUnitExponentSum :=
    fun j => D.independentMonomial_eq_adjustedMonomial_mul_pow hu j
  simp only [e]
  exact prod_mul_zpow_prod_zpow_eq D.adjustedMonomial D.unitMonomial (D.unitMonomial_ne_zero hu) D.absUnitExponentSum _ _

theorem eq_prod_adjustedMonomial_mul_prod_unitMonomial (i : Fin r₀) :
    x i = (∏ j, D.adjustedMonomial j ^ D.monomialExponent i j) * ∏ l, D.unitMonomial l ^ D.adjustedUnitExponent i l := by
  have h := D.laurentMonomial_eq_prod_adjustedMonomial hu (Pi.single (Sum.inl i) 1)
  rw [laurentMonomial_single] at h
  exact h

theorem norm_unitMonomial (l) : ‖D.unitMonomial l‖ = 1 := by
  have h := congrArg (fun z : ℝ≥0 => (z : ℝ)) (D.heq1 l)
  simp only [normValuation_apply, coe_nnnorm, NNReal.coe_one] at h
  exact h

theorem norm_prod_unitMonomial : ‖∏ l, D.unitMonomial l‖ = 1 := by
  rw [norm_prod]
  exact Finset.prod_eq_one fun l _ => D.norm_unitMonomial hu l

theorem norm_adjustedMonomial (j) : ‖D.adjustedMonomial j‖ = ‖D.independentMonomial j‖ := by
  rw [adjustedMonomial, norm_mul, norm_zpow, D.norm_prod_unitMonomial hu, one_zpow, mul_one]

theorem norm_adjustedMonomial_lt_one (j) : ‖D.adjustedMonomial j‖ < 1 := by
  rw [D.norm_adjustedMonomial hu]
  have h := D.hlt j
  rw [normValuation_apply, ← NNReal.coe_lt_coe] at h
  simp only [coe_nnnorm, NNReal.coe_one] at h
  exact h

theorem one_le_sum_monomialExponent_of_norm_lt_one (hx : ∀ i, ‖x i‖ < 1) (i : Fin r₀) : 1 ≤ ∑ j, D.monomialExponent i j := by
  by_cases hr : D.r' = 0
  · exfalso
    have h1 := D.eq_prod_adjustedMonomial_mul_prod_unitMonomial hu i
    have e0 : (∏ j, D.adjustedMonomial j ^ D.monomialExponent i j) = 1 := by
      have h : (Finset.univ : Finset (Fin D.r')) = ∅ := by
        rw [Finset.univ_eq_empty_iff]; rw [hr]; infer_instance
      rw [h, Finset.prod_empty]
    have h2 : ‖x i‖ = 1 := by
      rw [h1, e0, one_mul, norm_prod]
      exact Finset.prod_eq_one fun l _ => by rw [norm_zpow, D.norm_unitMonomial hu, one_zpow]
    exact absurd (hx i) (by rw [h2]; exact lt_irrefl 1)
  · have j0 : Fin D.r' := ⟨0, Nat.pos_of_ne_zero hr⟩
    have h1 : D.monomialExponent i j0 ≤ ∑ j, D.monomialExponent i j :=
      Finset.single_le_sum (f := fun j => D.monomialExponent i j) (fun j _ => (D.hpos i j).le) (Finset.mem_univ _)
    have h2 : 1 ≤ D.monomialExponent i j0 := D.hpos i j0
    linarith

theorem adjustedUnitExponent_nonneg (hx : ∀ i, ‖x i‖ < 1) (i : Fin r₀) (l : Fin D.c') : 0 ≤ D.adjustedUnitExponent i l := by
  have hN : |D.unitExponent i l| ≤ D.absUnitExponentSum := by
    have h1 : |D.unitExponent i l| ≤ ∑ l', |D.unitExponent i l'| :=
      Finset.single_le_sum (f := fun l' => |D.unitExponent i l'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
    have h2 : ∑ l', |D.unitExponent i l'| ≤ D.absUnitExponentSum :=
      Finset.single_le_sum (f := fun i' => ∑ l', |D.unitExponent i' l'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    linarith
  have hN0 : 0 ≤ D.absUnitExponentSum := le_trans (abs_nonneg _) hN
  have hs := D.one_le_sum_monomialExponent_of_norm_lt_one hu hx i
  have h3 : D.absUnitExponentSum ≤ D.absUnitExponentSum * ∑ j, D.monomialExponent i j := le_mul_of_one_le_right hN0 hs
  have h4 := neg_abs_le (D.unitExponent i l)
  unfold adjustedUnitExponent
  linarith

theorem T_eq_prod_adjustedMonomial (m : Fin jT) :
    T m = (∏ j, D.adjustedMonomial j ^ D.b.repr (Pi.single (Sum.inr m) 1) (Sum.inl j)) *
      ∏ l, D.unitMonomial l ^ (D.b.repr (Pi.single (Sum.inr m) 1) (Sum.inr l) +
        D.absUnitExponentSum * ∑ j, D.b.repr (Pi.single (Sum.inr m) 1) (Sum.inl j)) := by
  have h := D.laurentMonomial_eq_prod_adjustedMonomial hu (Pi.single (Sum.inr m) 1)
  rw [laurentMonomial_single] at h
  exact h

theorem unitMonomial_mem {k : Type u} [Field k] [Algebra k κ] {L : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)}
    (hL : ∀ o, Sum.elim x T o ∈ L) (l) : D.unitMonomial l ∈ L := by
  unfold unitMonomial laurentMonomial
  exact prod_mem fun o _ => zpow_mem (hL o) _

theorem adjustedMonomial_mem {k : Type u} [Field k] [Algebra k κ] {L : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)}
    (hL : ∀ o, Sum.elim x T o ∈ L) (j) : D.adjustedMonomial j ∈ L := by
  refine mul_mem ?_ (zpow_mem (prod_mem fun l _ => D.unitMonomial_mem hu hL l) _)
  unfold independentMonomial laurentMonomial
  exact prod_mem fun o _ => zpow_mem (hL o) _

theorem multiplicativelyIndependentValues_adjustedMonomial : Desingularization.MultiplicativelyIndependentValues (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) D.adjustedMonomial := by
  refine ⟨D.adjustedMonomial_ne_zero hu, fun a ha => D.valIndep_monomial.2 a ?_⟩
  have e : ∀ j, normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ) (D.adjustedMonomial j) = normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ) (laurentMonomial (Sum.elim x T) (D.b (Sum.inl j))) :=
    fun j => by
      ext
      simp only [normValuation_apply, coe_nnnorm]
      exact D.norm_adjustedMonomial hu j
  simpa only [e] using ha

end ValuationMonomialBasis
end Desingularization.SemistableReduction.EquivariantActions.CoordinateSubstitution
