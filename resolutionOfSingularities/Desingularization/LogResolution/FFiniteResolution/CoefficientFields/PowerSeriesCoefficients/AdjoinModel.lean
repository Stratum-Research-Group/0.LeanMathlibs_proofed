import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.RegularLocalCharts
open scoped NNReal IntermediateField
open IntermediateField

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
namespace AdjoinModel
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

private theorem essFiniteType_sup_adjoin {κ : Subfield Ω} {K : IntermediateField κ Ω} (hK : Algebra.EssFiniteType κ K) (θ : Ω) :
    Algebra.EssFiniteType κ (K ⊔ κ⟮θ⟯ : IntermediateField κ Ω) := by
  classical
  rw [IntermediateField.essFiniteType_iff] at hK ⊢
  obtain ⟨t, ht⟩ := hK
  refine ⟨insert θ t, ?_⟩
  rw [Finset.coe_insert, Set.insert_eq, IntermediateField.adjoin_union, ht, sup_comm]

theorem isRankOneFunctionFieldValuation_sup_adjoin {κ : Subfield Ω} {l : IntermediateField κ Ω} (T : Ω) (hl : Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w l)) :
    Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w (l ⊔ κ⟮T⟯)) := by
  obtain ⟨h1, h2, x, hx0, hx1⟩ := hl
  refine ⟨essFiniteType_sup_adjoin h1 T, fun c hc => ?_, ⟨(x : Ω), le_sup_left (a := l) x.2⟩, ?_, ?_⟩
  · simpa [Desingularization.restrict] using h2 c hc
  · simpa [Desingularization.restrict] using hx0
  · simpa [Desingularization.restrict] using hx1

variable {κ : Subfield Ω} {l : IntermediateField κ Ω} {T : Ω}

theorem fg_of_isAdjoinModel (A₀ : Subalgebra κ (l ⊔ κ⟮T⟯ : IntermediateField κ Ω)) (hA : IsAdjoinModel w κ l T A₀) : A₀.FG := by
  obtain ⟨Al, T', hfg, -, -, -, -, hmem⟩ := hA
  have h : A₀ = Al ⊔ Algebra.adjoin κ {T'} := Subalgebra.ext hmem
  rw [h]
  refine hfg.sup ?_
  simpa using Subalgebra.fg_adjoin_finset ({T'} : Finset (l ⊔ κ⟮T⟯ : IntermediateField κ Ω))

theorem valuation_le_one_of_isAdjoinModel (A₀ : Subalgebra κ (l ⊔ κ⟮T⟯ : IntermediateField κ Ω)) (hA : IsAdjoinModel w κ l T A₀) :
    ∀ g ∈ A₀, w (g : Ω) ≤ 1 := by
  obtain ⟨Al, T', -, hAl, -, hT', -, hmem⟩ := hA
  intro g hg
  let V : Subalgebra κ (l ⊔ κ⟮T⟯ : IntermediateField κ Ω) :=
    { carrier := {g | w (g : Ω) ≤ 1}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, MulMemClass.coe_mul, map_mul] at ha hb ⊢
        exact mul_le_one' ha hb
      one_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, AddMemClass.coe_add] at ha hb ⊢
        exact (w.map_add _ _).trans (max_le ha hb)
      zero_mem' := by simp
      algebraMap_mem' := fun c => (hAl _ (Al.algebraMap_mem c)).2 }
  have hle : Al ⊔ Algebra.adjoin κ {T'} ≤ V :=
    sup_le (fun x hx => (hAl x hx).2) (Algebra.adjoin_le (Set.singleton_subset_iff.mpr hT'.le))
  exact hle ((hmem g).1 hg)

theorem exists_eq_div_of_isAdjoinModel (A₀ : Subalgebra κ (l ⊔ κ⟮T⟯ : IntermediateField κ Ω)) (hA : IsAdjoinModel w κ l T A₀) :
    ∀ f : (l ⊔ κ⟮T⟯ : IntermediateField κ Ω), ∃ a ∈ A₀, ∃ b ∈ A₀, f = a / b := by
  obtain ⟨Al, T', -, -, hfr, -, heq, hmem⟩ := hA
  let S : IntermediateField κ Ω := IntermediateField.adjoin κ ((A₀.map (l ⊔ κ⟮T⟯ : IntermediateField κ Ω).val : Subalgebra κ Ω) : Set Ω)
  have hin : ∀ a ∈ A₀, (a : Ω) ∈ S := fun a ha =>
    IntermediateField.subset_adjoin _ _ (Subalgebra.mem_map.mpr ⟨a, ha, rfl⟩)
  have hLS : (l ⊔ κ⟮T⟯ : IntermediateField κ Ω) ≤ S := by
    rw [← heq]
    refine sup_le (fun y hy => ?_) ?_
    · obtain ⟨a, ha, b, hb, rfl⟩ := hfr y hy
      exact div_mem (hin a ((hmem a).2 (Algebra.mem_sup_left ha)))
        (hin b ((hmem b).2 (Algebra.mem_sup_left hb)))
    · rw [IntermediateField.adjoin_simple_le_iff]
      exact hin T' ((hmem T').2 (Algebra.mem_sup_right (Algebra.self_mem_adjoin_singleton κ T')))
  intro f
  have hf : (f : Ω) ∈ S := hLS f.2
  rw [IntermediateField.mem_adjoin_iff_div, Algebra.adjoin_eq] at hf
  obtain ⟨r, hr, s, hs, hrs⟩ := hf
  obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.mp hr
  obtain ⟨b, hb, rfl⟩ := Subalgebra.mem_map.mp hs
  refine ⟨a, ha, b, hb, Subtype.ext ?_⟩
  rw [hrs]
  simp

end AdjoinModel

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdjoinModel in
theorem adjoinModelFiniteIntegral (Ω : Type u) [Field Ω] (w : Valuation Ω ℝ≥0) : AdjoinModelFiniteIntegral Ω w := by
  intro κ l T hl _
  exact ⟨isRankOneFunctionFieldValuation_sup_adjoin T hl, fun A₀ hA => ⟨fg_of_isAdjoinModel A₀ hA, exists_eq_div_of_isAdjoinModel A₀ hA, valuation_le_one_of_isAdjoinModel A₀ hA⟩⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
