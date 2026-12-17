import Desingularization.SemistableReduction.PolydiscInvariance.MonomialRatioBall
import Desingularization.FunctorialResolution.BlockChains.PolydiscInvariance.BallTubeConditions
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.CubeTranslations.ConstantNormIffBallInUnitBall
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ConstantNormIffBallInUnitBall.toFun_le_and_ballIn_iff_of_monomial_ratio (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hWeightedBoundProperties : WeightedBoundProperties k) (hBU : BoundednessLiftsToBlowup k) (hSA : CoeffSpanProperties k)
    (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (t W : Desingularization.LogRegularModels.IdealSheaf k A.K) (w : A.Point) (x y : Subalgebra k A.K) (c : Desingularization.LogRegularModels.LogCoordinates y (A.uniformizerIdeal y))
    (τ : SeriesAlgHom k A.K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)) (r : ℝ) (ht : A.F.IsAdmissibleIdeal A.space t) (hW : A.F.IsAdmissibleIdeal A.space W)
    (hw : w ∈ A.F.tube A.space) (hx : IsCenterOnNormalizedBlowup A.F W w x) (hy : IsCenterOnNormalizedBlowup A.F t w y) (hxy : Desingularization.LogRegularModels.Dominates x y) (hτ : IsDeformation τ)
    (hT : IsLogTranslation c 1 τ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (m₁ m₂ : A.K) (hm₁ : m₁ ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal x)
    (hm₂ : m₂ ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal x) (hvx : m₁ / m₂ ∈ x) (hK : PreservesCoeffs (rescaleSeries (fun _ => m₁ / m₂) τ) x)
    (hVis : ∃ M : Set A.K, (∀ m ∈ M, ∃ a ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal x, ∃ b ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal x, m = a / b) ∧
      MovesVisibly x M (rescaleSeries (fun _ => m₁ / m₂) τ)) :
    w.v m₁ ≤ w.v m₂ ∧ (BallInUnitBall A.uniformizerIdeal τ x w r ↔ r * w.v m₂ ≤ w.v m₁) := by
  obtain ⟨R₁, p, s, T, hR₁, hd, hp, hpR, hpU, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ConstantNormIffBallInUnitBall.exists_generator_attaining_idealNorm_of_dominates hL A.pp hW hw hx hy hxy
  have hcx := hx.2
  have hcy := hy.2
  have hdx : Desingularization.LogRegularModels.Dominates x R₁ := dominates_trans hxy hd
  have hyPt : IsPoint y := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ConstantNormIffBallInUnitBall.isPoint_of_mem_normalizedBlowup hL A.F.var ht.1 hy.1
  have hxPt : IsPoint x := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ConstantNormIffBallInUnitBall.isPoint_of_mem_normalizedBlowup hL A.F.var hW.1 hx.1
  have hyloc : IsLocalSubalgebra y := (hL.base.pt hyPt).1
  have hxloc : IsLocalSubalgebra x := (hL.base.pt hxPt).1
  have hπy : A.uniformizerIdeal y = Desingularization.LogRegularModels.spanIn y {p} := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ConstantNormIffBallInUnitBall.pullback_boundaryIdeal_eq_spanIn_singleton hL hR₁ hp hyloc hd
  have hπyR : A.uniformizerIdeal y ⊆ y := by
    rw [hπy]; exact spanIn_subset_of_subset (by simpa using hd.1 hpR)
  have hp0 : p ≠ 0 := hpU.2.1
  have hpBd : IsBoundedOnPolydisc w (fun _ => r) (τ p) (w.v p) :=
    isBoundedOnPolydisc_of_hasCoeffsIn_spanIn hWeightedBoundProperties hcy (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ConstantNormIffBallInUnitBall.hasCoeffsIn_spanIn_apply_generator_of_isLogTranslation hL hSA hyPt hπyR c τ hτ hT hπy hp0) (hd.1 hpR) hr0 hr1
  have hρ : ∀ _ : Fin c.r ⊕ Fin c.c ⊕ Fin c.d, (0 : ℝ) ≤ r := fun _ => hr0
  have hpx : p ∈ x := hdx.1 hpR
  have hmx := fun {m : A.K} => _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ConstantNormIffBallInUnitBall.mem_monomials_pullback_iff hL hR₁ hp hxloc hdx (m := m)
  have hU : ∀ m ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal x, Desingularization.LogRegularModels.IsUnitIn w.R m := fun m hm => isUnitIn_of_mem_radical hcx.1 hpU (hmx.1 hm).2.2 (hcx.1 hm.1)
  set v := m₁ / m₂ with hv
  have hvU : Desingularization.LogRegularModels.IsUnitIn w.R v := isUnitIn_div (hU _ hm₁) (hU _ hm₂)
  have h12 : w.v m₁ = w.v v * w.v m₂ := by
    rw [← w.mul v hvU.1 m₂ (hcx.1 hm₂.1), hv, div_mul_cancel₀ _ hm₂.2.1]
  have hv1 : w.v v ≤ 1 := toFun_le_one_of_hasCenter hcx hvx
  have hm2pos : 0 < w.v m₂ := toFun_pos_of_isUnitIn (hU _ hm₂)
  have hv0 : 0 ≤ w.v v := w.nonneg v
  have key : BallInUnitBall A.uniformizerIdeal τ x w r ↔ r ≤ w.v v := by
    constructor
    · intro hB
      by_contra hlt
      replace hlt := not_le.1 hlt
      obtain ⟨M, hM, d, hd0, hcase⟩ := hVis
      have hn : Finsupp.degree d ≠ 0 := by
        intro h0; exact hd0 ((Finsupp.degree_eq_zero_iff d).1 h0)
      rcases hcase with ⟨f, hf, hfu⟩ | ⟨m, hmM, hmu⟩
      · have hBf := hB.1 f hf
        have hcR : coeff d (τ f) ∈ w.R := hBf.1 d
        have hbd := hBf.2 d
        rw [hWeightedBoundProperties.rp_const] at hbd
        rw [coeff_scaled] at hfu
        have h1 := toFun_eq_one_of_isUnitIn hcx hfu
        rw [w.mul _ (pow_mem hvU.1 _) _ hcR, toFun_pow hvU.1] at h1
        exact false_of_lt_of_pow_mul_eq hv0 hlt hn (w.nonneg _) h1 hbd one_pos
      · obtain ⟨a, ha, b, hb, rfl⟩ := hM m hmM
        have haU := hU a ha
        have hbU := hU b hb
        have hBa := hB.2 a ha
        have hBb := hB.2 b hb
        have hinv : τ b⁻¹ = (τ b)⁻¹ := by
          rw [MvPowerSeries.eq_inv_iff_mul_eq_one (by rw [hτ b]; exact hbU.2.1), ← map_mul,
            inv_mul_cancel₀ hbU.2.1, map_one]
        have hBbi : IsBoundedOnPolydisc w (fun _ => r) (τ b)⁻¹ (w.v b)⁻¹ := by
          have := hWeightedBoundProperties.inv hρ (by rw [hτ b]; exact hbU) (by rw [hτ b]; exact hBb)
          rwa [hτ b] at this
        have hBm : IsBoundedOnPolydisc w (fun _ => r) (τ (a / b)) (w.v a * (w.v b)⁻¹) := by
          rw [div_eq_mul_inv, map_mul, hinv]; exact hWeightedBoundProperties.mul hρ hBa hBbi
        have hmU : Desingularization.LogRegularModels.IsUnitIn w.R (a / b) := isUnitIn_div haU hbU
        have hwm : w.v (a / b) * w.v b = w.v a := by
          rw [← w.mul _ hmU.1 _ hbU.1, div_mul_cancel₀ _ hbU.2.1]
        have hbpos := toFun_pos_of_isUnitIn hbU
        have hmv : w.v a * (w.v b)⁻¹ = w.v (a / b) := by
          rw [← hwm]; field_simp
        have hcR : coeff d (τ (a / b)) ∈ w.R := hBm.1 d
        have hbd := hBm.2 d
        rw [hWeightedBoundProperties.rp_const, hmv] at hbd
        rw [coeff_scaled] at hmu
        have h1 := toFun_eq_one_of_isUnitIn hcx hmu
        have hmul := w.mul _ (hcx.1 hmu.1) _ hmU.1
        rw [h1, one_mul, div_mul_cancel₀ _ hmU.2.1, w.mul _ (pow_mem hvU.1 _) _ hcR, toFun_pow hvU.1] at hmul
        exact false_of_lt_of_pow_mul_eq hv0 hlt hn (w.nonneg _) hmul hbd (toFun_pos_of_isUnitIn hmU)
    · intro hr
      have hall : ∀ f ∈ x, IsBoundedOnPolydisc w (fun _ => r) (τ f) 1 := by
        intro f hf
        have h1 : IsBoundedOnPolydisc w (fun _ => (1 : ℝ)) (rescale (fun _ => v) (τ f)) 1 :=
          hWeightedBoundProperties.keeps hcx (fun _ => ⟨zero_le_one, le_rfl⟩) (hK f hf)
        have h2 := (hWeightedBoundProperties.scl_iff (fun _ => hvU)).1 h1
        exact hWeightedBoundProperties.mono h2 (fun _ => ⟨hr0, by simpa using hr⟩) le_rfl
      exact ⟨hall, fun m hm => hBU.mono τ hρ hτ hcx.1 hall hpx hpU hpBd hm.1 (hmx.1 hm).2.2⟩
  refine ⟨by rw [h12]; nlinarith, key.trans ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [h12]; exact mul_le_mul_of_nonneg_right h hm2pos.le
  · rw [h12] at h; exact le_of_mul_le_mul_right h hm2pos

end Desingularization.SemistableReduction.CubeTranslations.ConstantNormIffBallInUnitBall
