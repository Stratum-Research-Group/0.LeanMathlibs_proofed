import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ChartsOfValuations.ResidueSeparability
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.Charts.StandardCoordinates

theorem chartOfStandardPresentation_of_isAlgClosed {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) :
    ChartOfStandardPresentation k Ω w := by
  intro K r c s x y W θ G hK hxlt hylt hval hres hGm hG0 hG1 hr hs hdim
  set T := Sum.elim x (Sum.elim y W) with hTdef
  set B := Algebra.adjoin k (insert θ (Set.range T))
  have hT1 : ∀ i, w (T i) ≤ 1 := by
    rintro (i | i | i)
    · exact (hxlt i).le
    · exact (hylt i).le
    · exact (ResidueIndependence.valuation_eq_one hres i).le
  have hcoef : ∀ i, w ((G.map (MvPolynomial.aeval T).toRingHom).coeff i) ≤ 1 := fun i => by
    rw [coeff_map]
    exact IntegerSubalgebra.valuation_le_one_of_mem_adjoin hw (s := Set.range T) (by rintro _ ⟨j, rfl⟩; exact hT1 j) _
      (aeval_mem_of_forall_mem (R := Algebra.adjoin k (Set.range T)) (fun j => Algebra.subset_adjoin (Set.mem_range_self j)) _)
  have hθ1 : w θ ≤ 1 := valuation_le_one_of_monic_of_eval_eq_zero (hGm.map _) hcoef hG0
  have hB1 : ∀ g ∈ B, w g ≤ 1 :=
    IntegerSubalgebra.valuation_le_one_of_mem_adjoin hw (by rintro z (rfl | ⟨i, rfl⟩); exacts [hθ1, hT1 i])
  have hfin : (insert θ (Set.range T)).Finite := (Set.finite_range T).insert θ
  have haff : IsAffineModel w K B :=
    ⟨(⟨hfin.toFinset, by rw [Set.Finite.coe_toFinset]⟩ : ∃ t : Finset Ω, Algebra.adjoin k (t : Set Ω) = B), hB1,
      IntegerSubalgebra.mem_iff_exists_div_iff_adjoin_eq.mpr (by rw [IntegerSubalgebra.intermediateFieldAdjoin_algebraAdjoin, hK])⟩
  have hmemB : ∀ i, T i ∈ localizationAtCenterSubalgebra w B := fun i =>
    le_localizationAtCenterSubalgebra (w := w) _ (Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
  let C : MonomialChart w K := {
    r := r
    c := c
    s := s
    x := x
    y := y
    W := W
    R := localizationAtCenterSubalgebra w B
    aff := ⟨B, haff, rfl⟩
    x_mem := fun i => ⟨hmemB (.inl i), hxlt i⟩
    y_mem := fun j => ⟨hmemB (.inr (.inl j)), hylt j⟩
    W_mem := fun l => hmemB (.inr (.inr l))
    max_eq := fun f hf h1 => memIdealSpan_sum_elim_iff.mp (memIdealSpan_of_valuation_lt_one hw hxlt hylt hres hθ1 hG0 hG1 hf h1)
    valIndep := hval
    resIndep := hres
    res_sep := residueSeparableOver_of_eval_derivative_eq_one hw hxlt hylt hres hθ1 hG0 hG1
    r_eq := hr
    s_eq := hs
    dim_eq := hdim }
  exact ⟨C, rfl, ⟨rfl, rfl, fun i => rfl, fun j => rfl⟩, ⟨rfl, fun l => rfl⟩⟩

end Desingularization.SemistableReduction.Charts
