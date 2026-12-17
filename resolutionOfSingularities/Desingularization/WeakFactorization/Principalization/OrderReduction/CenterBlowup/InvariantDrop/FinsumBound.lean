import Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.InvariantDrop.CenterPoint
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.InvariantDrop

theorem finsum_le_sub_one_of_injOn {α : Type*} {G G' : Set α} (f : α → α) (hG : G.Finite) (hmap : Set.MapsTo f G' G)
    (hinj : Set.InjOn f G') (a a' : α → ℕ) (δ : α → Prop) [DecidablePred δ]
    (hle : ∀ z ∈ G', a' z + (if δ (f z) then 1 else 0) ≤ a (f z))
    (hpos : ∀ R ∈ G, δ R → 1 ≤ a R) (hex : ∃ R ∈ G, δ R) {m : ℕ} (hm : ∑ᶠ R ∈ G, a R ≤ m) :
    G'.Finite ∧ ∑ᶠ z ∈ G', a' z ≤ m - 1 ∧ 0 < m := by
  classical
  have hG' : G'.Finite := Set.Finite.of_finite_image (hG.subset hmap.image_subset) hinj
  obtain ⟨R, hRG, hδR⟩ := hex
  have hsumG : ∑ᶠ R ∈ G, a R = ∑ R ∈ hG.toFinset, a R := finsum_mem_eq_finite_toFinset_sum a hG
  have hsumG' : ∑ᶠ z ∈ G', a' z = ∑ z ∈ hG'.toFinset, a' z :=
    finsum_mem_eq_finite_toFinset_sum a' hG'
  have hTS : hG'.toFinset.image f ⊆ hG.toFinset := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    exact (Set.Finite.mem_toFinset hG).mpr (hmap ((Set.Finite.mem_toFinset hG').mp hz))
  have himg : ∑ z ∈ hG'.toFinset, a (f z) = ∑ y ∈ hG'.toFinset.image f, a y := by
    refine (Finset.sum_image ?_).symm
    intro x hx y hy h
    exact hinj ((Set.Finite.mem_toFinset hG').mp hx) ((Set.Finite.mem_toFinset hG').mp hy) h
  have hRpos : 1 ≤ a R := hpos R hRG hδR
  have hRS : R ∈ hG.toFinset := (Set.Finite.mem_toFinset hG).mpr hRG
  have key : ∑ z ∈ hG'.toFinset, a' z + 1 ≤ ∑ y ∈ hG.toFinset, a y := by
    by_cases hR : R ∈ hG'.toFinset.image f
    · obtain ⟨z0, hz0, hfz0⟩ := Finset.mem_image.mp hR
      have h1 : ∑ z ∈ hG'.toFinset, (a' z + (if δ (f z) then 1 else 0)) ≤
          ∑ z ∈ hG'.toFinset, a (f z) :=
        Finset.sum_le_sum (fun z hz => hle z ((Set.Finite.mem_toFinset hG').mp hz))
      have h2 : 1 ≤ ∑ z ∈ hG'.toFinset, (if δ (f z) then 1 else 0) := by
        have h0 : (if δ (f z0) then 1 else 0) = 1 := by rw [hfz0]; simp [hδR]
        calc 1 = (if δ (f z0) then 1 else 0) := h0.symm
          _ ≤ ∑ z ∈ hG'.toFinset, (if δ (f z) then 1 else 0) :=
            Finset.single_le_sum (f := fun z => if δ (f z) then 1 else 0)
              (fun _ _ => Nat.zero_le _) hz0
      rw [Finset.sum_add_distrib] at h1
      have h3 : ∑ y ∈ hG'.toFinset.image f, a y ≤ ∑ y ∈ hG.toFinset, a y :=
        Finset.sum_le_sum_of_subset hTS
      omega
    · have h1 : ∑ z ∈ hG'.toFinset, a' z ≤ ∑ z ∈ hG'.toFinset, a (f z) :=
        Finset.sum_le_sum (fun z hz =>
          le_trans (Nat.le_add_right _ _) (hle z ((Set.Finite.mem_toFinset hG').mp hz)))
      have h3 : ∑ y ∈ insert R (hG'.toFinset.image f), a y ≤ ∑ y ∈ hG.toFinset, a y :=
        Finset.sum_le_sum_of_subset (Finset.insert_subset hRS hTS)
      rw [Finset.sum_insert hR] at h3
      omega
  refine ⟨hG', ?_, ?_⟩
  · rw [hsumG']
    rw [hsumG] at hm
    omega
  · rw [hsumG] at hm
    omega

end Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.InvariantDrop
