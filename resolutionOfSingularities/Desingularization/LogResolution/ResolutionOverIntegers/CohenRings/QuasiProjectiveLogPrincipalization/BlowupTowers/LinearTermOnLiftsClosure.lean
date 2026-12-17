import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ChartRepresentative
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LinearPartNorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.ChartResidue
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.EvaluationAtCenter MvPowerSeries
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra (openUnitBallIdeal valuation_nonneg valuation_mul valuation_add_le_max)
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {t : Fin mt → Λ} {π : IdealSheaf Λ K} {U : PointSpace Λ K}

theorem linearTermLeOnLifts_mul (hCy : UntiltFieldIsValued Vp) {x : Subalgebra Λ K} {P : UntiltPoint Vp Λ K t} (hcx : IsCenter P x) {l1 l2 L : ℝ}
    {g1 g2 : K} (h1 : LinearTermLeOnLifts π U hCy x P l1 g1) (h2 : LinearTermLeOnLifts π U hCy x P l2 g2) (hL : P.seminorm (g1 * g2) ≤ L)
    (hL1 : P.seminorm g1 * l2 ≤ L) (hL2 : l1 * P.seminorm g2 ≤ L) : LinearTermLeOnLifts π U hCy x P L (g1 * g2) := by
  refine ⟨x.mul_mem h1.1 h2.1, hL, fun c j τ J hLc hGG hd hx => ?_⟩
  obtain ⟨a1, b1, a1', b1', ra1, rb1, hb1, e1, hl1⟩ := h1.2.2 c j τ J hLc hGG hd hx
  obtain ⟨a2, b2, a2', b2', ra2, rb2, hb2, e2, hl2⟩ := h2.2.2 c j τ J hLc hGG hd hx
  have hN := ChartDistanceProperties.untiltNormIsValuation Vp _ hd
  refine ⟨a1 * a2, b1 * b2, a1' * a2', b1' * b2', ra1.mul ra2, rb1.mul rb2, ?_, ?_, ?_⟩
  · rw [map_mul, hN.2.1, hb1, hb2, one_mul]
  · simp only [Subalgebra.coe_mul]; rw [← e1, ← e2]; ring
  · have hm := linearPartNorm_mul_le hd (J a1) (J a2)
    rw [← map_mul, hGG.1, hGG.1] at hm
    have hm' : (linearPartNorm Vp (j (c.C.definingEquation p)) (J (a1 * a2)) : ℝ) ≤
        max ((untiltNorm Vp (j (c.C.definingEquation p)) (j a1) : ℝ) * linearPartNorm Vp (j (c.C.definingEquation p)) (J a2))
          ((linearPartNorm Vp (j (c.C.definingEquation p)) (J a1) : ℝ) * untiltNorm Vp (j (c.C.definingEquation p)) (j a2)) := by exact_mod_cast hm
    rw [untiltNorm_eq_seminorm_of_mul_eq hCy hLc hcx h1.1 ra1 rb1 hb1 e1, untiltNorm_eq_seminorm_of_mul_eq hCy hLc hcx h2.1 ra2 rb2 hb2 e2] at hm'
    refine hm'.trans (max_le ?_ ?_)
    · exact (mul_le_mul_of_nonneg_left hl2 (valuation_nonneg P g1)).trans hL1
    · exact (mul_le_mul_of_nonneg_right hl1 (valuation_nonneg P g2)).trans hL2

theorem linearTermLeOnLifts_add (hCy : UntiltFieldIsValued Vp) {x : Subalgebra Λ K} {P : UntiltPoint Vp Λ K t} (hcx : IsCenter P x) {l1 l2 : ℝ}
    {g1 g2 : K} (h1 : LinearTermLeOnLifts π U hCy x P l1 g1) (h2 : LinearTermLeOnLifts π U hCy x P l2 g2) :
    LinearTermLeOnLifts π U hCy x P (max l1 l2) (g1 + g2) := by
  refine ⟨x.add_mem h1.1 h2.1, (valuation_add_le_max hCy P (hcx.1 h1.1) (hcx.1 h2.1)).trans (max_le_max h1.2.1 h2.2.1),
    fun c j τ J hLc hGG hd hx => ?_⟩
  obtain ⟨a1, b1, a1', b1', ra1, rb1, hb1, e1, hl1⟩ := h1.2.2 c j τ J hLc hGG hd hx
  obtain ⟨a2, b2, a2', b2', ra2, rb2, hb2, e2, hl2⟩ := h2.2.2 c j τ J hLc hGG hd hx
  have hN := ChartDistanceProperties.untiltNormIsValuation Vp _ hd
  refine ⟨a1 * b2 + a2 * b1, b1 * b2, a1' * b2' + a2' * b1', b1' * b2', (ra1.mul rb2).add (ra2.mul rb1), rb1.mul rb2,
    ?_, ?_, ?_⟩
  · rw [map_mul, hN.2.1, hb1, hb2, one_mul]
  · simp only [Subalgebra.coe_mul, Subalgebra.coe_add]; rw [← e1, ← e2]; ring
  · have term : ∀ (g : K) (a b b' : c.S) (a0 b0 : c.A) (l : ℝ), IsChartRepresentative c a a0 → IsChartRepresentative c b b0 → g ∈ x → untiltNorm Vp (j (c.C.definingEquation p)) (j b) = 1 →
        g * (b0 : K) = (a0 : K) → (linearPartNorm Vp (j (c.C.definingEquation p)) (J a) : ℝ) ≤ l → P.seminorm g ≤ l →
        untiltNorm Vp (j (c.C.definingEquation p)) (j b') = 1 → (linearPartNorm Vp (j (c.C.definingEquation p)) (J (a * b')) : ℝ) ≤ l := by
      intro g a b b' a0 b0 l ra rb hg hb e hl hPl hb'
      have hm := linearPartNorm_mul_le hd (J a) (J b')
      rw [← map_mul, hGG.1, hGG.1, hb', mul_one] at hm
      have hm' : (linearPartNorm Vp (j (c.C.definingEquation p)) (J (a * b')) : ℝ) ≤
          max ((untiltNorm Vp (j (c.C.definingEquation p)) (j a) : ℝ) * linearPartNorm Vp (j (c.C.definingEquation p)) (J b'))
            (linearPartNorm Vp (j (c.C.definingEquation p)) (J a) : ℝ) := by exact_mod_cast hm
      rw [untiltNorm_eq_seminorm_of_mul_eq hCy hLc hcx hg ra rb hb e] at hm'
      refine hm'.trans (max_le ?_ hl)
      exact (mul_le_of_le_one_right (valuation_nonneg P g) (by exact_mod_cast linearPartNorm_le_one hd _)).trans hPl
    have t1 := term g1 a1 b1 b2 a1' b1' l1 ra1 rb1 h1.1 hb1 e1 hl1 h1.2.1 hb2
    have t2 := term g2 a2 b2 b1 a2' b2' l2 ra2 rb2 h2.1 hb2 e2 hl2 h2.2.1 hb1
    rw [map_add]
    have ha := linearPartNorm_add_le hd (J (a1 * b2)) (J (a2 * b1))
    have ha' : (linearPartNorm Vp (j (c.C.definingEquation p)) (J (a1 * b2) + J (a2 * b1)) : ℝ) ≤
        max (linearPartNorm Vp (j (c.C.definingEquation p)) (J (a1 * b2)) : ℝ) (linearPartNorm Vp (j (c.C.definingEquation p)) (J (a2 * b1))) := by
      exact_mod_cast ha
    exact ha'.trans (max_le_max t1 t2)

theorem nonneg_of_linearTermLeOnLifts {hCy : UntiltFieldIsValued Vp} {x : Subalgebra Λ K} {P : UntiltPoint Vp Λ K t} {l : ℝ} {g : K}
    (h : LinearTermLeOnLifts π U hCy x P l g) : 0 ≤ l := (valuation_nonneg P g).trans h.2.1

theorem linearTermLeOnLifts_of_mem_spanIn (hCy : UntiltFieldIsValued Vp) {x : Subalgebra Λ K} {P : UntiltPoint Vp Λ K t} (hcx : IsCenter P x) {S : Set K}
    (hS : ∀ g ∈ S, ∃ l < 1, LinearTermLeOnLifts π U hCy x P l g) : ∀ f ∈ spanIn x S, ∃ l < 1, LinearTermLeOnLifts π U hCy x P l f := by
  intro f hf
  unfold spanIn at hf
  induction hf using Submodule.span_induction with
  | mem y hy => exact hS y hy
  | zero => exact ⟨0, zero_lt_one, linearTermLeOnLifts_zero hCy⟩
  | add y z _ _ hy hz =>
      obtain ⟨l1, hl1, g1⟩ := hy
      obtain ⟨l2, hl2, g2⟩ := hz
      exact ⟨max l1 l2, max_lt hl1 hl2, linearTermLeOnLifts_add hCy hcx g1 g2⟩
  | smul r y _ hy =>
      obtain ⟨l, hl, g⟩ := hy
      rw [Subalgebra.smul_def, smul_eq_mul]
      have h0 := nonneg_of_linearTermLeOnLifts g
      have hr1 : P.seminorm (r : K) ≤ 1 := (hcx.2 r r.2).1
      refine ⟨l, hl, linearTermLeOnLifts_mul hCy hcx (linearTermLeOnLifts_one_of_mem hCy hcx r.2) g ?_ ?_ ?_⟩
      · rw [valuation_mul hCy P (hcx.1 r.2) (hcx.1 g.1)]
        exact (mul_le_of_le_one_left (valuation_nonneg P y) hr1).trans g.2.1
      · exact mul_le_of_le_one_left h0 hr1
      · rw [one_mul]; exact g.2.1

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LinearPartNorm
