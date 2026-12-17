import Desingularization.SemistableReduction.EquivariantFamilies.LaurentMonomialNorms
open Set MvPolynomial IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.MonomialRefinement
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization Desingularization.AbsorbingWords.HahnSeriesApproximation Desingularization.SemistableReduction.EquivariantActions.ShiftAction

universe u

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

theorem laurentMonomial_eq_prod_inl_mul_prod_inr {r c : ℕ} (v : Fin r ⊕ Fin c → Ω) (e : Fin r ⊕ Fin c → ℤ) :
    laurentMonomial v e = (∏ j, v (Sum.inl j) ^ e (Sum.inl j)) * ∏ l, v (Sum.inr l) ^ e (Sum.inr l) := by
  simp only [laurentMonomial, Fintype.prod_sum_type]

theorem prod_mul_prod_pow_zpow_mul_prod_zpow_eq {r c : ℕ} (x'' : Fin r → Ω) (ζ : Fin c → Ω) (hζ : ∀ l, ζ l ≠ 0)
    (N : ℤ) (A : Fin r → ℤ) (B : Fin c → ℤ) :
    (∏ j, (x'' j * (∏ l, ζ l) ^ N) ^ A j) * ∏ l, ζ l ^ B l =
      (∏ j, x'' j ^ A j) * ∏ l, ζ l ^ (B l + N * ∑ j, A j) := by
  have hZ : (∏ l, ζ l) ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hζ l
  simp only [mul_zpow, Finset.prod_mul_distrib]
  rw [mul_assoc]
  congr 1
  have e1 : ∏ j, ((∏ l, ζ l) ^ N) ^ A j = (∏ l, ζ l) ^ (N * ∑ j, A j) := by
    simp only [← zpow_mul]
    rw [prod_zpow_eq_zpow_sum _ hZ, Finset.mul_sum]
  rw [e1, ← Finset.prod_zpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [← zpow_add₀ (hζ l), add_comm]

structure PerronBasisData {r₀ jT : ℕ} (x : Fin r₀ → Ω) (T : Fin jT → Ω) where
  r' : ℕ
  c' : ℕ
  b : Module.Basis (Fin r' ⊕ Fin c') ℤ (Fin r₀ ⊕ Fin jT → ℤ)
  hrc : r' + c' = r₀ + jT
  valIndep_small : Desingularization.MultiplicativelyIndependentValues (normValuation (Ω)) (fun j => laurentMonomial (Sum.elim x T) (b (Sum.inl j)))
  hlt : ∀ j, normValuation (Ω) (laurentMonomial (Sum.elim x T) (b (Sum.inl j))) < 1
  heq1 : ∀ l, normValuation (Ω) (laurentMonomial (Sum.elim x T) (b (Sum.inr l))) = 1
  hpos : ∀ i j, 0 < b.repr (Pi.single (Sum.inl i) 1) (Sum.inl j)
  hmon : ∀ a, laurentMonomial (Sum.elim x T) a = laurentMonomial (fun o => laurentMonomial (Sum.elim x T) (b o)) (b.repr a)

namespace PerronBasisData
variable {r₀ jT : ℕ} {x : Fin r₀ → Ω} {T : Fin jT → Ω} (D : PerronBasisData x T)

noncomputable def unitMonomial (l : Fin D.c') : Ω := laurentMonomial (Sum.elim x T) (D.b (Sum.inr l))
noncomputable def smallMonomial (j : Fin D.r') : Ω := laurentMonomial (Sum.elim x T) (D.b (Sum.inl j))
noncomputable def exponentOfSmall (i : Fin r₀) (j : Fin D.r') : ℤ := D.b.repr (Pi.single (Sum.inl i) 1) (Sum.inl j)
noncomputable def exponentOfUnit (i : Fin r₀) (l : Fin D.c') : ℤ := D.b.repr (Pi.single (Sum.inl i) 1) (Sum.inr l)
noncomputable def shiftExponent : ℤ := ∑ i, ∑ l, |D.exponentOfUnit i l|
noncomputable def shiftedSmallMonomial (j : Fin D.r') : Ω := D.smallMonomial j * (∏ l, D.unitMonomial l) ^ (-D.shiftExponent)
noncomputable def shiftedUnitExponent (i : Fin r₀) (l : Fin D.c') : ℤ := D.exponentOfUnit i l + D.shiftExponent * ∑ j, D.exponentOfSmall i j

variable (hu : ∀ o, Sum.elim x T o ≠ 0)
include hu

theorem unitMonomial_ne_zero (l) : D.unitMonomial l ≠ 0 := laurentMonomial_ne_zero hu _
theorem smallMonomial_ne_zero (j) : D.smallMonomial j ≠ 0 := laurentMonomial_ne_zero hu _
theorem prod_unitMonomial_ne_zero : (∏ l, D.unitMonomial l) ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => D.unitMonomial_ne_zero hu l
theorem shiftedSmallMonomial_ne_zero (j) : D.shiftedSmallMonomial j ≠ 0 := mul_ne_zero (D.smallMonomial_ne_zero hu j) (zpow_ne_zero _ (D.prod_unitMonomial_ne_zero hu))

theorem smallMonomial_eq_shiftedSmallMonomial_mul_pow (j) : D.smallMonomial j = D.shiftedSmallMonomial j * (∏ l, D.unitMonomial l) ^ D.shiftExponent := by
  rw [shiftedSmallMonomial, mul_assoc, ← zpow_add₀ (D.prod_unitMonomial_ne_zero hu), neg_add_cancel, zpow_zero, mul_one]

theorem laurentMonomial_eq_shiftedSmallMonomial_mul_unitMonomial (a : Fin r₀ ⊕ Fin jT → ℤ) :
    laurentMonomial (Sum.elim x T) a = (∏ j, D.shiftedSmallMonomial j ^ D.b.repr a (Sum.inl j)) *
      ∏ l, D.unitMonomial l ^ (D.b.repr a (Sum.inr l) + D.shiftExponent * ∑ j, D.b.repr a (Sum.inl j)) := by
  rw [D.hmon a, laurentMonomial_eq_prod_inl_mul_prod_inr]
  have e : ∀ j, laurentMonomial (Sum.elim x T) (D.b (Sum.inl j)) = D.shiftedSmallMonomial j * (∏ l, D.unitMonomial l) ^ D.shiftExponent :=
    fun j => D.smallMonomial_eq_shiftedSmallMonomial_mul_pow hu j
  simp only [e]
  exact prod_mul_prod_pow_zpow_mul_prod_zpow_eq D.shiftedSmallMonomial D.unitMonomial (D.unitMonomial_ne_zero hu) D.shiftExponent _ _

theorem coord_eq_shiftedSmallMonomial_mul_unitMonomial (i : Fin r₀) :
    x i = (∏ j, D.shiftedSmallMonomial j ^ D.exponentOfSmall i j) * ∏ l, D.unitMonomial l ^ D.shiftedUnitExponent i l := by
  have := D.laurentMonomial_eq_shiftedSmallMonomial_mul_unitMonomial hu (Pi.single (Sum.inl i) 1)
  rw [laurentMonomial_single] at this
  exact this

theorem norm_unitMonomial (l) : ‖D.unitMonomial l‖ = 1 := by
  have := congrArg (fun z : ℝ≥0 => (z : ℝ)) (D.heq1 l)
  simp only [normValuation_apply, coe_nnnorm, NNReal.coe_one] at this
  exact this

theorem norm_prod_unitMonomial : ‖∏ l, D.unitMonomial l‖ = 1 := by
  rw [norm_prod]; exact Finset.prod_eq_one fun l _ => D.norm_unitMonomial hu l

theorem norm_shiftedSmallMonomial (j) : ‖D.shiftedSmallMonomial j‖ = ‖D.smallMonomial j‖ := by
  rw [shiftedSmallMonomial, norm_mul, norm_zpow, D.norm_prod_unitMonomial hu, one_zpow, mul_one]

theorem norm_shiftedSmallMonomial_lt_one (j) : ‖D.shiftedSmallMonomial j‖ < 1 := by
  rw [D.norm_shiftedSmallMonomial hu]
  have := D.hlt j
  rw [normValuation_apply, ← NNReal.coe_lt_coe] at this
  simp only [coe_nnnorm, NNReal.coe_one] at this
  exact this

theorem one_le_sum_exponentOfSmall (hx : ∀ i, ‖x i‖ < 1) (i : Fin r₀) : 1 ≤ ∑ j, D.exponentOfSmall i j := by
  by_cases hr : D.r' = 0
  · exfalso
    have h1 := D.coord_eq_shiftedSmallMonomial_mul_unitMonomial hu i
    have e0 : (∏ j, D.shiftedSmallMonomial j ^ D.exponentOfSmall i j) = 1 := by
      have : (Finset.univ : Finset (Fin D.r')) = ∅ := by
        rw [Finset.univ_eq_empty_iff]; rw [hr]; infer_instance
      rw [this, Finset.prod_empty]
    have h2 : ‖x i‖ = 1 := by
      rw [h1, e0, one_mul, norm_prod]
      exact Finset.prod_eq_one fun l _ => by rw [norm_zpow, D.norm_unitMonomial hu, one_zpow]
    exact absurd (hx i) (by rw [h2]; exact lt_irrefl 1)
  · have j0 : Fin D.r' := ⟨0, Nat.pos_of_ne_zero hr⟩
    have h1 : D.exponentOfSmall i j0 ≤ ∑ j, D.exponentOfSmall i j :=
      Finset.single_le_sum (f := fun j => D.exponentOfSmall i j) (fun j _ => (D.hpos i j).le) (Finset.mem_univ _)
    have h2 : 1 ≤ D.exponentOfSmall i j0 := D.hpos i j0
    linarith

theorem shiftedUnitExponent_nonneg (hx : ∀ i, ‖x i‖ < 1) (i : Fin r₀) (l : Fin D.c') : 0 ≤ D.shiftedUnitExponent i l := by
  have hN : |D.exponentOfUnit i l| ≤ D.shiftExponent := by
    have h1 : |D.exponentOfUnit i l| ≤ ∑ l', |D.exponentOfUnit i l'| :=
      Finset.single_le_sum (f := fun l' => |D.exponentOfUnit i l'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
    have h2 : ∑ l', |D.exponentOfUnit i l'| ≤ D.shiftExponent :=
      Finset.single_le_sum (f := fun i' => ∑ l', |D.exponentOfUnit i' l'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    linarith
  have hN0 : 0 ≤ D.shiftExponent := le_trans (abs_nonneg _) hN
  have hs := D.one_le_sum_exponentOfSmall hu hx i
  have : D.shiftExponent ≤ D.shiftExponent * ∑ j, D.exponentOfSmall i j := le_mul_of_one_le_right hN0 hs
  have := neg_abs_le (D.exponentOfUnit i l)
  unfold shiftedUnitExponent; linarith

theorem tuple_eq_shiftedSmallMonomial_mul_unitMonomial (m : Fin jT) :
    T m = (∏ j, D.shiftedSmallMonomial j ^ D.b.repr (Pi.single (Sum.inr m) 1) (Sum.inl j)) *
      ∏ l, D.unitMonomial l ^ (D.b.repr (Pi.single (Sum.inr m) 1) (Sum.inr l) +
        D.shiftExponent * ∑ j, D.b.repr (Pi.single (Sum.inr m) 1) (Sum.inl j)) := by
  have := D.laurentMonomial_eq_shiftedSmallMonomial_mul_unitMonomial hu (Pi.single (Sum.inr m) 1)
  rw [laurentMonomial_single] at this
  exact this

theorem unitMonomial_mem {k : Type u} [Field k] [Algebra k Ω] {L : IntermediateField k (Ω)}
    (hL : ∀ o, Sum.elim x T o ∈ L) (l) : D.unitMonomial l ∈ L := by
  unfold unitMonomial laurentMonomial; exact prod_mem fun o _ => zpow_mem (hL o) _

theorem shiftedSmallMonomial_mem {k : Type u} [Field k] [Algebra k Ω] {L : IntermediateField k (Ω)}
    (hL : ∀ o, Sum.elim x T o ∈ L) (j) : D.shiftedSmallMonomial j ∈ L := by
  refine mul_mem ?_ (zpow_mem (prod_mem fun l _ => D.unitMonomial_mem hu hL l) _)
  unfold smallMonomial laurentMonomial; exact prod_mem fun o _ => zpow_mem (hL o) _

theorem multiplicativelyIndependentValues_shiftedSmallMonomial : Desingularization.MultiplicativelyIndependentValues (normValuation (Ω)) D.shiftedSmallMonomial := by
  refine ⟨D.shiftedSmallMonomial_ne_zero hu, fun a ha => D.valIndep_small.2 a ?_⟩
  have e : ∀ j, normValuation (Ω) (D.shiftedSmallMonomial j) = normValuation (Ω) (laurentMonomial (Sum.elim x T) (D.b (Sum.inl j))) :=
    fun j => by
      ext; simp only [normValuation_apply, coe_nnnorm]; exact D.norm_shiftedSmallMonomial hu j
  simpa only [e] using ha

end PerronBasisData
end Desingularization.SemistableReduction.EquivariantActions.MonomialRefinement
