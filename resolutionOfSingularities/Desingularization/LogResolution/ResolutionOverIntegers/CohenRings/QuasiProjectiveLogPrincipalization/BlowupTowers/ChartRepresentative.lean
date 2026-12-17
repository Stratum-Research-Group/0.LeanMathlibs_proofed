import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LinearPartNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.SchwarzLemmaOnRadiusBall
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LinearPartNorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.ChartResidue
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.EvaluationAtCenter MvPowerSeries
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra (openUnitBallIdeal valuation_nonneg valuation_mul valuation_add_le_max)
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {t : Fin mt → Λ} {π : IdealSheaf Λ K} {U : PointSpace Λ K}

abbrev IsChartRepresentative (c : ZariskiChart p π U) (s : c.S) (a : c.A) : Prop := Ideal.Quotient.mk (Ideal.span {c.C.definingEquation p}) s = c.fch.ι a

theorem IsChartRepresentative.mul {c : ZariskiChart p π U} {s s' : c.S} {a a' : c.A} (h : IsChartRepresentative c s a) (h' : IsChartRepresentative c s' a') : IsChartRepresentative c (s * s') (a * a') := by
  unfold IsChartRepresentative at *; rw [map_mul, map_mul, h, h']

theorem IsChartRepresentative.add {c : ZariskiChart p π U} {s s' : c.S} {a a' : c.A} (h : IsChartRepresentative c s a) (h' : IsChartRepresentative c s' a') : IsChartRepresentative c (s + s') (a + a') := by
  unfold IsChartRepresentative at *; rw [map_add, map_add, h, h']

def HasChartRepWithLinearTermLe (c : ZariskiChart p π U) (j : c.S →+* (WittVector p O)) (J : c.S →+* MvPowerSeries (Fin c.n) (WittVector p O)) (l : ℝ) (g : K) : Prop :=
  ∃ (a b : c.S) (a' b' : c.A), IsChartRepresentative c a a' ∧ IsChartRepresentative c b b' ∧ untiltNorm Vp (j (c.C.definingEquation p)) (j b) = 1 ∧ g * (b' : K) = (a' : K) ∧
    (linearPartNorm Vp (j (c.C.definingEquation p)) (J a) : ℝ) ≤ l

variable (π U) in
def LinearTermLeOnLifts (hCy : UntiltFieldIsValued Vp) (x : Subalgebra Λ K) (P : UntiltPoint Vp Λ K t) (l : ℝ) (g : K) : Prop :=
  g ∈ x ∧ P.seminorm g ≤ l ∧ ∀ (c : ZariskiChart p π U) (j : c.S →+* (WittVector p O)) (τ : Fin c.n → O) (J : c.S →+* MvPowerSeries (Fin c.n) (WittVector p O)),
    IsChartLift c (AlgHom.id Λ K) P j τ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap c.C j J → ∀ hd : IsDistinguished Vp (j (c.C.definingEquation p)),
      localizationAt c.A (openUnitBallIdeal hCy hd c.A (residueOfChart Vp c j)) = x → HasChartRepWithLinearTermLe (Vp := Vp) c j J l g

theorem untiltNorm_eq_one_of_not_mem_openUnitBallIdeal (hCy : UntiltFieldIsValued Vp) {c : ZariskiChart p π U} {j : c.S →+* (WittVector p O)} (hd : IsDistinguished Vp (j (c.C.definingEquation p)))
    {y : c.S} {b' : c.A} (hr : IsChartRepresentative c y b') (hy : b' ∉ openUnitBallIdeal hCy hd c.A (residueOfChart Vp c j)) : untiltNorm Vp (j (c.C.definingEquation p)) (j y) = 1 :=
  le_antisymm ((ChartDistanceProperties.untiltNormIsValuation Vp _ hd).2.2.2.2.2.1 _) (not_lt.1 fun h => hy ((mem_openUnitBallIdeal_iff hCy c hd b' y hr).2 h))

theorem exists_isChartRepresentative_mul_eq_of_mem (hCy : UntiltFieldIsValued Vp) {c : ZariskiChart p π U} {j : c.S →+* (WittVector p O)} (hd : IsDistinguished Vp (j (c.C.definingEquation p)))
    {x : Subalgebra Λ K} (hx : localizationAt c.A (openUnitBallIdeal hCy hd c.A (residueOfChart Vp c j)) = x) {g : K} (hg : g ∈ x) :
    ∃ (a b : c.S) (a' b' : c.A), IsChartRepresentative c a a' ∧ IsChartRepresentative c b b' ∧ b' ∉ openUnitBallIdeal hCy hd c.A (residueOfChart Vp c j) ∧ g * (b' : K) = (a' : K) := by
  rw [← hx] at hg
  obtain ⟨a1, b1, hb1, e1⟩ := exists_mul_eq_of_mem_localizationAt c.A _ inferInstance g hg
  obtain ⟨a, ha⟩ := exists_toQuotient_eq_mk c a1
  obtain ⟨b, hb⟩ := exists_toQuotient_eq_mk c b1
  exact ⟨a, b, a1, b1, ha, hb, hb1, e1⟩

theorem coe_mem_support_of_isChartLift {c : ZariskiChart p π U} {P : UntiltPoint Vp Λ K t} {j : c.S →+* (WittVector p O)} {τ : Fin c.n → O}
    (hL : IsChartLift c (AlgHom.id Λ K) P j τ) (a : c.A) : (a : K) ∈ P.R := by
  obtain ⟨s, hs⟩ := exists_toQuotient_eq_mk c a
  obtain ⟨h, -⟩ := hL.2.2 a s hs
  exact h

theorem untiltNorm_eq_seminorm_of_mul_eq (hCy : UntiltFieldIsValued Vp) {c : ZariskiChart p π U} {P : UntiltPoint Vp Λ K t} {j : c.S →+* (WittVector p O)} {τ : Fin c.n → O}
    (hL : IsChartLift c (AlgHom.id Λ K) P j τ) {x : Subalgebra Λ K} (hcx : IsCenter P x) {g : K} (hg : g ∈ x)
    {a b : c.S} {a' b' : c.A} (ra : IsChartRepresentative c a a') (rb : IsChartRepresentative c b b') (hb : untiltNorm Vp (j (c.C.definingEquation p)) (j b) = 1)
    (e : g * (b' : K) = (a' : K)) : (untiltNorm Vp (j (c.C.definingEquation p)) (j a) : ℝ) = P.seminorm g := by
  rw [← seminorm_eq_of_isChartLift hCy hL a' a ra, ← e, valuation_mul hCy P (hcx.1 hg) (coe_mem_support_of_isChartLift hL b'), seminorm_eq_of_isChartLift hCy hL b' b rb, hb]; simp

theorem linearTermLeOnLifts_one_of_mem (hCy : UntiltFieldIsValued Vp) {x : Subalgebra Λ K} {P : UntiltPoint Vp Λ K t} (hcx : IsCenter P x) {g : K} (hg : g ∈ x) :
    LinearTermLeOnLifts π U hCy x P 1 g := by
  refine ⟨hg, (hcx.2 g hg).1, fun c j τ J hL hGG hd hx => ?_⟩
  obtain ⟨a, b, a', b', ra, rb, hb, e⟩ := exists_isChartRepresentative_mul_eq_of_mem hCy hd hx hg
  exact ⟨a, b, a', b', ra, rb, untiltNorm_eq_one_of_not_mem_openUnitBallIdeal hCy hd rb hb, e, by exact_mod_cast linearPartNorm_le_one hd _⟩

theorem linearTermLeOnLifts_zero (hCy : UntiltFieldIsValued Vp) {x : Subalgebra Λ K} {P : UntiltPoint Vp Λ K t} : LinearTermLeOnLifts π U hCy x P 0 0 := by
  refine ⟨x.zero_mem, ?_, fun c j τ J hL hGG hd hx => ⟨0, 1, 0, 1, by simp [IsChartRepresentative], by simp [IsChartRepresentative], ?_, by simp, ?_⟩⟩
  · exact (seminorm_zero hCy P).le
  · rw [map_one]; exact (ChartDistanceProperties.untiltNormIsValuation Vp _ hd).2.2.2.2.2.2.2.2.2.1 1 isUnit_one
  · rw [map_zero]
    have : linearPartNorm Vp (j (c.C.definingEquation p)) (0 : MvPowerSeries (Fin c.n) (WittVector p O)) ≤ 0 := linearPartNorm_le_of_forall_coeff_single_le fun i => by
      rw [map_zero, ((ChartDistanceProperties.untiltNormIsValuation Vp _ hd).2.2.2.2.1 0).2 (Ideal.zero_mem _)]
    exact_mod_cast this

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LinearPartNorm
