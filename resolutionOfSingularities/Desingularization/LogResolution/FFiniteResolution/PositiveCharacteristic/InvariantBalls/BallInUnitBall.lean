import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.RescaleFamily
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.BallSupIdealNorm
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormConstantOnBallIff
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem apply_le_and_isBallInUnitBall_iff_of_monomials (hL : CommutativeAlgebraHypotheses k) (hGaussBoundRules : GaussBoundRules k) (hBU : BoundedPassesToBlowup k) (hSA : PowerSeriesMapProperties k)
    (A : LocalizedFrame k) (t W : IdealSheaf k A.K) (w : A.Point) (x y : Subalgebra k A.K) (c : LogCoordinates y (A.boundaryIdeal y))
    (τ : PowerSeriesHom k A.K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)) (r : ℝ) (ht : A.F.IsAdmissibleIdeal A.space t) (hW : A.F.IsAdmissibleIdeal A.space W)
    (hw : w ∈ A.F.tube A.space) (hx : IsCenterOnBlowup A.F W w x) (hy : IsCenterOnBlowup A.F t w y) (hxy : Dominates x y) (hτ : IsConstantCoeffSection τ)
    (hT : IsLogTaylorTranslation c 1 τ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (m₁ m₂ : A.K) (hm₁ : m₁ ∈ monomials A.boundaryIdeal x)
    (hm₂ : m₂ ∈ monomials A.boundaryIdeal x) (hvx : m₁ / m₂ ∈ x) (hK : Preserves (rescaleFamily (fun _ => m₁ / m₂) τ) x)
    (hVis : ∃ M : Set A.K, (∀ m ∈ M, ∃ a ∈ monomials A.boundaryIdeal x, ∃ b ∈ monomials A.boundaryIdeal x, m = a / b) ∧
      MovesVisibly x M (rescaleFamily (fun _ => m₁ / m₂) τ)) :
    w.v m₁ ≤ w.v m₂ ∧ (IsBallInUnitBall A.boundaryIdeal τ x w r ↔ r * w.v m₂ ≤ w.v m₁) := by
  obtain ⟨R₁, p, s, T, hR₁, hd, hp, hpR, hpU, -⟩ := exists_normalizedBlowupChart_of_isCenterOnModel hL A.pp hW hw hx hy hxy
  have hcx := hx.2
  have hcy := hy.2
  have hdx : Dominates x R₁ := dominates_trans hxy hd
  have hyPt : IsPoint y := isPoint_of_mem_normalizedBlowup hL A.F.var ht.1 hy.1
  have hxPt : IsPoint x := isPoint_of_mem_normalizedBlowup hL A.F.var hW.1 hx.1
  have hyloc : IsLocalSubalgebra y := (hL.base.pt hyPt).1
  have hxloc : IsLocalSubalgebra x := (hL.base.pt hxPt).1
  have hπy : A.boundaryIdeal y = spanIn y {p} := pullback_boundaryIdeal_eq_span_of_dominates hL hR₁ hp hyloc hd
  have hπyR : A.boundaryIdeal y ⊆ y := by
    rw [hπy]; exact spanIn_subset (by simpa using hd.1 hpR)
  have hp0 : p ≠ 0 := hpU.2.1
  have hpBd : IsBoundedOnPolydisc w (fun _ => r) (τ p) (w.v p) :=
    isBoundedOnPolydisc_of_hasCoeffsIn_span hGaussBoundRules hcy (hasCoeffsIn_span_apply_generator hL hSA hyPt hπyR c τ hτ hT hπy hp0) (hd.1 hpR) hr0 hr1
  have hρ : ∀ _ : Fin c.r ⊕ Fin c.c ⊕ Fin c.d, (0 : ℝ) ≤ r := fun _ => hr0
  have hpx : p ∈ x := hdx.1 hpR
  have hmx := fun {m : A.K} => mem_monomials_pullback_iff hL hR₁ hp hxloc hdx (m := m)
  have hU : ∀ m ∈ monomials A.boundaryIdeal x, IsUnitIn w.R m := fun m hm => isUnitIn_of_mem_radicalIn hcx.1 hpU (hmx.1 hm).2.2 (hcx.1 hm.1)
  set v := m₁ / m₂ with hv
  have hvU : IsUnitIn w.R v := isUnitIn_div (hU _ hm₁) (hU _ hm₂)
  have h12 : w.v m₁ = w.v v * w.v m₂ := by
    rw [← w.mul v hvU.1 m₂ (hcx.1 hm₂.1), hv, div_mul_cancel₀ _ hm₂.2.1]
  have hv1 : w.v v ≤ 1 := apply_le_one_of_hasCenter hcx hvx
  have hm2pos : 0 < w.v m₂ := apply_pos_of_isUnitIn (hU _ hm₂)
  have hv0 : 0 ≤ w.v v := w.nonneg v
  have key : IsBallInUnitBall A.boundaryIdeal τ x w r ↔ r ≤ w.v v := by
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
        rw [hGaussBoundRules.rp_const] at hbd
        rw [coeff_rescaleFamily] at hfu
        have h1 := apply_eq_one_of_isUnitIn hcx hfu
        rw [w.mul _ (pow_mem hvU.1 _) _ hcR, apply_pow hvU.1] at h1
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
          have := hGaussBoundRules.inv hρ (by rw [hτ b]; exact hbU) (by rw [hτ b]; exact hBb)
          rwa [hτ b] at this
        have hBm : IsBoundedOnPolydisc w (fun _ => r) (τ (a / b)) (w.v a * (w.v b)⁻¹) := by
          rw [div_eq_mul_inv, map_mul, hinv]; exact hGaussBoundRules.mul hρ hBa hBbi
        have hmU : IsUnitIn w.R (a / b) := isUnitIn_div haU hbU
        have hwm : w.v (a / b) * w.v b = w.v a := by
          rw [← w.mul _ hmU.1 _ hbU.1, div_mul_cancel₀ _ hbU.2.1]
        have hbpos := apply_pos_of_isUnitIn hbU
        have hmv : w.v a * (w.v b)⁻¹ = w.v (a / b) := by
          rw [← hwm]; field_simp
        have hcR : coeff d (τ (a / b)) ∈ w.R := hBm.1 d
        have hbd := hBm.2 d
        rw [hGaussBoundRules.rp_const, hmv] at hbd
        rw [coeff_rescaleFamily] at hmu
        have h1 := apply_eq_one_of_isUnitIn hcx hmu
        have hmul := w.mul _ (hcx.1 hmu.1) _ hmU.1
        rw [h1, one_mul, div_mul_cancel₀ _ hmU.2.1, w.mul _ (pow_mem hvU.1 _) _ hcR, apply_pow hvU.1] at hmul
        exact false_of_lt_of_pow_mul_eq hv0 hlt hn (w.nonneg _) hmul hbd (apply_pos_of_isUnitIn hmU)
    · intro hr
      have hall : ∀ f ∈ x, IsBoundedOnPolydisc w (fun _ => r) (τ f) 1 := by
        intro f hf
        have h1 : IsBoundedOnPolydisc w (fun _ => (1 : ℝ)) (rescale (fun _ => v) (τ f)) 1 :=
          hGaussBoundRules.keeps hcx (fun _ => ⟨zero_le_one, le_rfl⟩) (hK f hf)
        have h2 := (hGaussBoundRules.scl_iff (fun _ => hvU)).1 h1
        exact hGaussBoundRules.mono h2 (fun _ => ⟨hr0, by simpa using hr⟩) le_rfl
      exact ⟨hall, fun m hm => hBU.mono τ hρ hτ hcx.1 hall hpx hpU hpBd hm.1 (hmx.1 hm).2.2⟩
  refine ⟨by rw [h12]; nlinarith, key.trans ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [h12]; exact mul_le_mul_of_nonneg_right h hm2pos.le
  · rw [h12] at h; exact le_of_mul_le_mul_right h hm2pos

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormConstantOnBallIff
