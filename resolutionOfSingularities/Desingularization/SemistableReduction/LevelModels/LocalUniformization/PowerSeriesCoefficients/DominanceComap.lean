import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.SubalgebraSpan
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.WallQuotients
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma dominates_trans {R S T : Subalgebra vk.integer K} (h1 : Dominates R S) (h2 : Dominates S T) : Dominates R T :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

lemma isUnitIn_one {R : Subalgebra vk.integer K} : IsUnitIn R 1 := ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

lemma mem_span_of_dominates (hB : SpecLocalizationProperties vk) {R₀ S : Subalgebra vk.integer K} (hS : IsLocalSubalgebra S) (hd : Dominates S R₀) {t : K} (ht : t ≠ 0)
    {T : Set K} (hT : T ⊆ span R₀ {t}) (htS : t ∈ span S T) : t ∈ span R₀ T := by
  have hq : ∀ x ∈ T, x / t ∈ R₀ := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := mem_span_singleton.mp (hT hx)
    rwa [mul_div_cancel_right₀ r ht]
  by_cases hex : ∃ x ∈ T, IsUnitIn S (x / t)
  · obtain ⟨x, hx, hu⟩ := hex
    have hu0 : IsUnitIn R₀ (x / t) := by
      by_contra hn
      exact (hd.2 ⟨hq x hx, hn⟩).2 hu
    have hx0 : x ≠ 0 := fun h0 => hu.2.1 (by rw [h0, zero_div])
    have : t = (x / t)⁻¹ * x := by field_simp
    rw [this]
    exact mul_mem_span hu0.2.2 (subset_span hx)
  · push_neg at hex
    exfalso
    have hN := hB.nonU_add hS
    have key : ∀ y ∈ span S T, y / t ∈ nonunitsIn S := by
      intro y hy
      refine span_induction (p := fun y => y / t ∈ nonunitsIn S) ?_ ?_ ?_ ?_ hy
      · rw [zero_div]; exact ⟨S.zero_mem, fun h => h.2.1 rfl⟩
      · intro x hx; exact ⟨hd.1 (hq x hx), hex x hx⟩
      · intro x y hx hy
        rw [add_div, ← hN]
        exact add_mem_span (subset_span hx) (subset_span hy)
      · intro r hr x hx
        rw [mul_div_assoc, ← hN]
        exact mul_mem_span hr (subset_span hx)
    have := key t htS
    rw [div_self ht] at this
    exact this.2 isUnitIn_one

lemma span_subset_span_of_dominates (hB : SpecLocalizationProperties vk) {R₀ S : Subalgebra vk.integer K} (hS : IsLocalSubalgebra S) (hd : Dominates S R₀) {a c : Set K}
    (hp : ∃ t, span R₀ (a ∪ c) = span R₀ {t}) (hSc : span S c ⊆ span S a) :
    span R₀ c ⊆ span R₀ a := by
  obtain ⟨t, ht⟩ := hp
  have hc : span R₀ c ⊆ span R₀ {t} := ht ▸ span_mono Set.subset_union_right
  by_cases h0 : t = 0
  · intro x hx
    obtain ⟨r, _, rfl⟩ := mem_span_singleton.mp (hc hx)
    rw [h0, mul_zero]; exact zero_mem_span
  · have ha : a ⊆ span R₀ {t} := ht ▸ (subset_span.trans (span_mono Set.subset_union_left))
    have htm : t ∈ span R₀ (a ∪ c) := by rw [ht]; exact subset_span rfl
    have htS : t ∈ span S a := by
      refine span_subset_span_of_le hd.1 ?_ htm
      exact Set.union_subset subset_span (subset_span.trans hSc)
    have := mem_span_of_dominates hB hS hd h0 ha htS
    exact hc.trans (span_subset_of_subset_span (Set.singleton_subset_iff.mpr this))

lemma isUnitIn_comap_iff (i : K →ₐ[k] K') {R' : Subalgebra vk.integer K'} {x : K} : IsUnitIn (R'.comap (i.restrictScalars vk.integer)) x ↔ IsUnitIn R' (i x) := by
  unfold IsUnitIn; rw [Subalgebra.mem_comap, Subalgebra.mem_comap, map_inv₀, map_ne_zero, AlgHom.coe_restrictScalars']

lemma isLocalSubalgebra_comap (i : K →ₐ[k] K') {R' : Subalgebra vk.integer K'} (h : IsLocalSubalgebra R') : IsLocalSubalgebra (R'.comap (i.restrictScalars vk.integer)) := by
  intro x hx
  rw [isUnitIn_comap_iff, isUnitIn_comap_iff, map_sub, map_one]
  exact h (i x) hx

lemma isNormal_comap (i : K →ₐ[k] K') {R' : Subalgebra vk.integer K'} (h : IsNormal R') : IsNormal (R'.comap (i.restrictScalars vk.integer)) := by
  intro x hx
  let φ : (R'.comap (i.restrictScalars vk.integer)) →+* R' :=
    (i.toRingHom.comp (R'.comap (i.restrictScalars vk.integer)).val.toRingHom).codRestrict R' (fun y => y.2)
  have hφ : (algebraMap R' K').comp φ = i.toRingHom.comp (algebraMap (R'.comap (i.restrictScalars vk.integer)) K) := by
    ext y; rfl
  have := IsIntegral.map_of_comp_eq φ i.toRingHom hφ hx
  exact h _ this

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.WallQuotients
