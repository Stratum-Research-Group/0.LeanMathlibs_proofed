import Desingularization.SemistableReduction.SeriesFamilies.SpanIn
namespace Desingularization.SemistableReduction.BallFamilies.WallQuotient
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma dominates_trans {R S T : Subalgebra k K} (h1 : Desingularization.LogRegularModels.Dominates R S) (h2 : Desingularization.LogRegularModels.Dominates S T) : Desingularization.LogRegularModels.Dominates R T :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

lemma isU_one {R : Subalgebra k K} : Desingularization.LogRegularModels.IsUnitIn R 1 := ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

lemma mem_spanIn_of_dominates (hB : SubalgebraSpectrumProperties k) {R₀ S : Subalgebra k K} (hS : IsLocalSubalgebra S) (hd : Desingularization.LogRegularModels.Dominates S R₀) {t : K} (ht : t ≠ 0)
    {T : Set K} (hT : T ⊆ Desingularization.LogRegularModels.spanIn R₀ {t}) (htS : t ∈ Desingularization.LogRegularModels.spanIn S T) : t ∈ Desingularization.LogRegularModels.spanIn R₀ T := by
  have hq : ∀ x ∈ T, x / t ∈ R₀ := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton.mp (hT hx)
    rwa [mul_div_cancel_right₀ r ht]
  by_cases hex : ∃ x ∈ T, Desingularization.LogRegularModels.IsUnitIn S (x / t)
  · obtain ⟨x, hx, hu⟩ := hex
    have hu0 : Desingularization.LogRegularModels.IsUnitIn R₀ (x / t) := by
      by_contra hn
      exact (hd.2 ⟨hq x hx, hn⟩).2 hu
    have hx0 : x ≠ 0 := fun h0 => hu.2.1 (by rw [h0, zero_div])
    have : t = (x / t)⁻¹ * x := by field_simp
    rw [this]
    exact mul_mem_spanIn hu0.2.2 (subset_spanIn hx)
  · push_neg at hex
    exfalso
    have hN := hB.nonU_add hS
    have key : ∀ y ∈ Desingularization.LogRegularModels.spanIn S T, y / t ∈ Desingularization.LogRegularModels.nonUnits S := by
      intro y hy
      refine spanIn_induction (p := fun y => y / t ∈ Desingularization.LogRegularModels.nonUnits S) ?_ ?_ ?_ ?_ hy
      · rw [zero_div]; exact ⟨S.zero_mem, fun h => h.2.1 rfl⟩
      · intro x hx; exact ⟨hd.1 (hq x hx), hex x hx⟩
      · intro x y hx hy
        rw [add_div, ← hN]
        exact add_mem_spanIn (subset_spanIn hx) (subset_spanIn hy)
      · intro r hr x hx
        rw [mul_div_assoc, ← hN]
        exact mul_mem_spanIn hr (subset_spanIn hx)
    have := key t htS
    rw [div_self ht] at this
    exact this.2 isU_one

lemma spanIn_subset_of_dominates (hB : SubalgebraSpectrumProperties k) {R₀ S : Subalgebra k K} (hS : IsLocalSubalgebra S) (hd : Desingularization.LogRegularModels.Dominates S R₀) {a c : Set K}
    (hp : ∃ t, Desingularization.LogRegularModels.spanIn R₀ (a ∪ c) = Desingularization.LogRegularModels.spanIn R₀ {t}) (hSc : Desingularization.LogRegularModels.spanIn S c ⊆ Desingularization.LogRegularModels.spanIn S a) :
    Desingularization.LogRegularModels.spanIn R₀ c ⊆ Desingularization.LogRegularModels.spanIn R₀ a := by
  obtain ⟨t, ht⟩ := hp
  have hc : Desingularization.LogRegularModels.spanIn R₀ c ⊆ Desingularization.LogRegularModels.spanIn R₀ {t} := ht ▸ spanIn_mono Set.subset_union_right
  by_cases h0 : t = 0
  · intro x hx
    obtain ⟨r, _, rfl⟩ := mem_spanIn_singleton.mp (hc hx)
    rw [h0, mul_zero]; exact zero_mem_spanIn
  · have ha : a ⊆ Desingularization.LogRegularModels.spanIn R₀ {t} := ht ▸ (subset_spanIn.trans (spanIn_mono Set.subset_union_left))
    have htm : t ∈ Desingularization.LogRegularModels.spanIn R₀ (a ∪ c) := by rw [ht]; exact subset_spanIn rfl
    have htS : t ∈ Desingularization.LogRegularModels.spanIn S a := by
      refine spanIn_subset_spanIn_of_le hd.1 ?_ htm
      exact Set.union_subset subset_spanIn (subset_spanIn.trans hSc)
    have := mem_spanIn_of_dominates hB hS hd h0 ha htS
    exact hc.trans (spanIn_subset_of_subset_spanIn (Set.singleton_subset_iff.mpr this))

lemma isUnitIn_comap_iff (i : K →ₐ[k] K') {R' : Subalgebra k K'} {x : K} : Desingularization.LogRegularModels.IsUnitIn (R'.comap i) x ↔ Desingularization.LogRegularModels.IsUnitIn R' (i x) := by
  unfold Desingularization.LogRegularModels.IsUnitIn; rw [Subalgebra.mem_comap, Subalgebra.mem_comap, map_inv₀, map_ne_zero]

lemma isLocalSubalgebra_comap (i : K →ₐ[k] K') {R' : Subalgebra k K'} (h : IsLocalSubalgebra R') : IsLocalSubalgebra (R'.comap i) := by
  intro x hx
  rw [isUnitIn_comap_iff, isUnitIn_comap_iff, map_sub, map_one]
  exact h (i x) hx

lemma isNormal_comap (i : K →ₐ[k] K') {R' : Subalgebra k K'} (h : IsNormal R') : IsNormal (R'.comap i) := by
  intro x hx
  let φ : (R'.comap i) →+* R' :=
    (i.toRingHom.comp (R'.comap i).val.toRingHom).codRestrict R' (fun y => y.2)
  have hφ : (algebraMap R' K').comp φ = i.toRingHom.comp (algebraMap (R'.comap i) K) := by
    ext y; rfl
  have := IsIntegral.map_of_comp_eq φ i.toRingHom hφ hx
  exact h _ this

end Desingularization.SemistableReduction.BallFamilies.WallQuotient
