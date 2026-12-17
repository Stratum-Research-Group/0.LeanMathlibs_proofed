import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.PowIdealPullback
namespace Desingularization.SemistableReduction.BallFamilies.NormalizedCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
open scoped Pointwise
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem spanIn_image_spanIn_singleton (i : K →ₐ[k] K') (φ : K → K') (x : K) {R₀ : Subalgebra k K} {O : Subalgebra k K'}
    (hR : ∀ r ∈ R₀, i r ∈ O) (hφ : ∀ r, φ (r * x) = i r * φ x) :
    Desingularization.LogRegularModels.spanIn O (φ '' Desingularization.LogRegularModels.spanIn R₀ {x}) = Desingularization.LogRegularModels.spanIn O {φ x} := by
  apply Set.Subset.antisymm
  · apply spanIn_subset_of_subset
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton.1 hy
    rw [hφ]
    exact mul_mem_spanIn (hR r hr) (subset_spanIn _ _ rfl)
  · apply spanIn_mono
    rintro _ rfl
    exact ⟨x, mem_spanIn_singleton.2 ⟨1, one_mem _, (one_mul x).symm⟩, rfl⟩

theorem spanIn_unit_mul_singleton {O : Subalgebra k K} {v y : K} (hv : Desingularization.LogRegularModels.IsUnitIn O v) : Desingularization.LogRegularModels.spanIn O {v * y} = Desingularization.LogRegularModels.spanIn O {y} := by
  apply Set.Subset.antisymm
  · apply spanIn_subset_of_subset
    rintro _ rfl
    exact mul_mem_spanIn hv.1 (subset_spanIn _ _ rfl)
  · apply spanIn_subset_of_subset
    intro x hx
    rw [Set.mem_singleton_iff.1 hx]
    have e : v⁻¹ * (v * y) = y := by field_simp [hv.2.1]
    have h := mul_mem_spanIn hv.2.2 (subset_spanIn O {v * y} (Set.mem_singleton _))
    rwa [e] at h

theorem isUnit_of_spanIn_singleton_eq_mul {O : Subalgebra k K} {v y : K} (hy : y ≠ 0) (hv : v ≠ 0)
    (h : Desingularization.LogRegularModels.spanIn O {y} = Desingularization.LogRegularModels.spanIn O {v * y}) : Desingularization.LogRegularModels.IsUnitIn O v := by
  have h1 : y ∈ Desingularization.LogRegularModels.spanIn O {v * y} := by rw [← h]; exact subset_spanIn _ _ rfl
  have h2 : v * y ∈ Desingularization.LogRegularModels.spanIn O {y} := by rw [h]; exact subset_spanIn _ _ rfl
  obtain ⟨r, hr, hr'⟩ := mem_spanIn_singleton.1 h1
  obtain ⟨s, hs, hs'⟩ := mem_spanIn_singleton.1 h2
  have e1 : v = s := mul_right_cancel₀ hy hs'
  have e2 : v⁻¹ = r := by
    have : y * 1 = y * (r * v) := by rw [mul_one]; nth_rewrite 1 [hr']; ring
    have := mul_left_cancel₀ hy this
    field_simp
    linear_combination this
  exact ⟨e1 ▸ hs, hv, e2 ▸ hr⟩

end

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem mem_wallValuations_iff (hB : SubalgebraSpectrumProperties k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N M : ℕ} {a b : Desingularization.LogRegularModels.IdealSheaf k A.K}
    (hc : IsOneVariableCube A B i μ N) {D R₀ : Subalgebra k A.K} (hR₀ : R₀ ∈ Desingularization.LogRegularModels.spec D) {f g : A.K} (hf : f ≠ 0) (hg : g ≠ 0)
    (ha : Desingularization.LogRegularModels.pullback A.space a R₀ = Desingularization.LogRegularModels.spanIn R₀ {f}) (hb : Desingularization.LogRegularModels.pullback A.space b R₀ = Desingularization.LogRegularModels.spanIn R₀ {g}) (O : Subalgebra k B.K) :
    O ∈ WallValuations.wallValuations A B i μ M a b R₀ ↔ IsValuationSubalgebra O ∧ adjoinInvUnits i D R₀ (normalizedChart i D (μ ^ M * i (g / f)) μ) ≤ O := by
  set w := μ ^ M * i (g / f) with hw
  have hμ0 : μ ≠ 0 := ne_zero_of_isOneVariableCube hc
  have hif : i f ≠ 0 := (map_ne_zero i).2 hf
  have hw0 : w ≠ 0 := mul_ne_zero (pow_ne_zero _ hμ0) ((map_ne_zero i).2 (div_ne_zero hg hf))
  have hwf : μ ^ M * i g = w * i f := by rw [hw, map_div₀]; field_simp
  have hDR : D ≤ R₀ := ((hB.spec_iff.mp hR₀).2).1
  have hφ : ∀ r, (fun y => μ ^ M * i y) (r * g) = i r * (fun y => μ ^ M * i y) g := fun r => by
    simp only [map_mul]; ring
  constructor
  · rintro ⟨hO, hRO, hμO, hsp⟩
    have hR : ∀ r ∈ R₀, i r ∈ O := fun r hr => hRO hr
    rw [ha, hb, spanIn_image_spanIn_singleton i i f hR (fun r => map_mul i r f), spanIn_image_spanIn_singleton i _ g hR hφ] at hsp
    rw [hwf] at hsp
    have hu := isUnit_of_spanIn_singleton_eq_mul hif hw0 hsp
    refine ⟨hO, Algebra.adjoin_le ?_⟩
    rintro x (hx | ⟨t, ht, htu, rfl⟩)
    · exact normalizedChart_le_of_isValuationSubalgebra i D w μ hB hO (fun d hd => hR d (hDR hd)) hu.1 hu.2.2 hμO hx
    · rw [← map_inv₀]; exact hR _ htu.2.2
  · rintro ⟨hO, hle⟩
    have hR : ∀ r ∈ R₀, i r ∈ O := fun r hr =>
      hle (map_mem_adjoinInvUnits hB i hR₀ (fun d hd => map_mem_normalizedChart i D w μ hd) hr)
    have hwO : Desingularization.LogRegularModels.IsUnitIn O w :=
      ⟨hle (le_adjoinInvUnits _ _ _ _ (unit_mem_normalizedChart i D w μ)), hw0, hle (le_adjoinInvUnits _ _ _ _ (inv_unit_mem_normalizedChart i D w μ))⟩
    refine ⟨hO, fun r hr => hR r hr, hle (le_adjoinInvUnits _ _ _ _ (mu_mem_normalizedChart i D w μ)), ?_⟩
    rw [ha, hb, spanIn_image_spanIn_singleton i i f hR (fun r => map_mul i r f), spanIn_image_spanIn_singleton i _ g hR hφ]
    rw [hwf, spanIn_unit_mul_singleton hwO]

theorem exists_ne_zero_map_mem_integralClosure_pow (hIc : IntegralClosureProperties k) (hB : SubalgebraSpectrumProperties k) {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
    {i : K →ₐ[k] K'} {μ : K'} {G : Desingularization.LogRegularModels.TorusGrading k K' 1}
    (hG : ∀ l, (G.pc l : Set K') = {x | HasMuWeight i μ (l 0) x}) {D : Subalgebra k K} {M : ℕ} {c : K} (hc0 : c ≠ 0)
    (hμ0 : μ ≠ 0) {S : Set K'} (hSSubChart : S ⊆ normalizedChart i D (μ ^ M * i c) μ)
    (hEc : ∀ y, i y ∈ normalizedChart i D (μ ^ M * i c) μ → y ∈ D) {s0 : K'} (hs0 : s0 ∈ S) (hs00 : s0 ≠ 0)
    (hsh : IsHomogeneous G s0) : ∃ d, d ≠ 0 ∧ d ∈ D ∧ i d ∈ Desingularization.LogRegularModels.integralClosureIdeal (normalizedChart i D (μ ^ M * i c) μ) (S ^ M) := by
  set E := normalizedChart i D (μ ^ M * i c) μ
  obtain ⟨e, y, hy⟩ := exists_hasMuWeight_of_isHomogeneous hG hsh
  have hy0 : y ≠ 0 := by rintro rfl; apply hs00; rw [hy]; simp
  refine ⟨y ^ M * c ^ (-e), mul_ne_zero (pow_ne_zero _ hy0) (zpow_ne_zero _ hc0), ?_⟩
  have hval : i (y ^ M * c ^ (-e)) = (μ ^ M * i c) ^ (-e) * s0 ^ M := by
    rw [hy, map_mul, map_pow, map_zpow₀, mul_zpow, mul_pow]
    have h1 : ((μ ^ M) ^ (-e) : K') * (μ ^ e) ^ M = 1 := by
      rw [← zpow_natCast, ← zpow_natCast (μ ^ e), ← zpow_mul, ← zpow_mul, ← zpow_add₀ hμ0]
      ring_nf; simp
    rw [show ((μ ^ M) ^ (-e) * i c ^ (-e) * (i y ^ M * (μ ^ e) ^ M) : K') =
      i y ^ M * i c ^ (-e) * ((μ ^ M) ^ (-e) * (μ ^ e) ^ M) by ring, h1, mul_one]
  have hmem : i (y ^ M * c ^ (-e)) ∈ Desingularization.LogRegularModels.integralClosureIdeal E (S ^ M) := by
    rw [hval]
    apply hIc.span.2.2.1
    exact mul_mem_spanIn (zpow_unit_mem_normalizedChart i D _ μ (-e)) (subset_spanIn _ _ (Set.pow_mem_pow hs0))
  refine ⟨hEc _ ?_, hmem⟩
  exact (hIc.sub (isNormal_normalizedChart i D _ μ hB) (pow_subset_of_subset hSSubChart M) hmem).1

end Desingularization.SemistableReduction.BallFamilies.NormalizedCharts
