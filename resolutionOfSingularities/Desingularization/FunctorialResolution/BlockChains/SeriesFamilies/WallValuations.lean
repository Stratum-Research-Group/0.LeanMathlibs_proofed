import Desingularization.SemistableReduction.SeriesFamilies.WallValuations
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.PowIdealPullback
namespace Desingularization.SemistableReduction.BallFamilies.NormalizedCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
open scoped Pointwise
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

end

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.NormalizedCharts.mem_wallValuations_iff (hB : SubalgebraSpectrumProperties k) {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N M : ℕ} {a b : Desingularization.LogRegularModels.IdealSheaf k A.K}
    (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i μ N) {D R₀ : Subalgebra k A.K} (hR₀ : R₀ ∈ Desingularization.LogRegularModels.spec D) {f g : A.K} (hf : f ≠ 0) (hg : g ≠ 0)
    (ha : Desingularization.LogRegularModels.pullback A.space a R₀ = Desingularization.LogRegularModels.spanIn R₀ {f}) (hb : Desingularization.LogRegularModels.pullback A.space b R₀ = Desingularization.LogRegularModels.spanIn R₀ {g}) (O : Subalgebra k B.K) :
    O ∈ _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallValuations.wallValuations A B i μ M a b R₀ ↔ IsValuationSubalgebra O ∧ adjoinInvUnits i D R₀ (normalizedChart i D (μ ^ M * i (g / f)) μ) ≤ O := by
  set w := μ ^ M * i (g / f) with hw
  have hμ0 : μ ≠ 0 := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.NormalizedCharts.ne_zero_of_isOneVariableCube hc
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

end Desingularization.SemistableReduction.BallFamilies.NormalizedCharts
