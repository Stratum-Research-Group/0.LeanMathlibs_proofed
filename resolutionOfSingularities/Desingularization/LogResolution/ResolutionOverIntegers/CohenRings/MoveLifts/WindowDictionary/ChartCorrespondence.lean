import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.UntiltNormSpanCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartCorrespondenceTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartSeminormUntiltNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.CorrespondenceDistance
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.UniformizerFactorization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartLiftOfTiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.DoubleChartCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltBallProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity  NNReal

universe u

namespace ChartFormCorrespondence

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ChartFormCorrespondence.span_pair_eq_of_span_eq {a ξ ξ' : WittVector p O} (hs : Ideal.span {ξ} = Ideal.span {ξ'}) :
    Ideal.span ({a, ξ'} : Set (WittVector p O)) = Ideal.span ({a, ξ} : Set (WittVector p O)) := by
  rw [Ideal.span_insert, Ideal.span_insert, hs]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ChartFormCorrespondence.mem_span_pair_iff_of_sub_mem {a ξ x x' : WittVector p O} (hx : x' - x ∈ Ideal.span {ξ}) :
    x' ∈ Ideal.span ({a, ξ} : Set (WittVector p O)) ↔ x ∈ Ideal.span ({a, ξ} : Set (WittVector p O)) := by
  have hle : Ideal.span {ξ} ≤ Ideal.span ({a, ξ} : Set (WittVector p O)) := Ideal.span_mono (by simp)
  constructor
  · intro h
    have := Ideal.sub_mem _ h (hle hx)
    rwa [sub_sub_cancel] at this
  · intro h
    have := Ideal.add_mem _ h (hle hx)
    rwa [add_sub_cancel] at this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ChartFormCorrespondence.norm_eq_of_span_eq_of_sub_mem {ξ ξ' x x' : WittVector p O} (hs : Ideal.span {ξ} = Ideal.span {ξ'})
    (hx : x' - x ∈ Ideal.span {ξ}) : untiltNorm Vp ξ' x' = untiltNorm Vp ξ x := by
  unfold untiltNorm
  have hS : {c : O | x' ∈ Ideal.span ({WittVector.teichmuller p c, ξ'} : Set (WittVector p O))} =
      {c : O | x ∈ Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O))} := by
    ext c
    show x' ∈ Ideal.span ({WittVector.teichmuller p c, ξ'} : Set (WittVector p O)) ↔
      x ∈ Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O))
    rw [span_pair_eq_of_span_eq hs, mem_span_pair_iff_of_sub_mem hx]
  rw [hS]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ChartFormCorrespondence.corresponds_of_span_eq_of_sub_mem {n : ℕ} {S : Type u} [CommRing S] {C : StrictLogChart p n S} {j j' : S →+* WittVector p O}
    {τ : S →+* O}
    (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.Corresponds Vp C j τ) (hs : Ideal.span {j (C.definingEquation p)} = Ideal.span {j' (C.definingEquation p)})
    (hd : ∀ s, j' s - j s ∈ Ideal.span {j (C.definingEquation p)}) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.Corresponds Vp C j' τ := by
  refine ⟨hc.1, fun i hi => ?_, fun s => ?_⟩
  · rw [norm_eq_of_span_eq_of_sub_mem (x := j (C.coord i) - WittVector.teichmuller p (τ (C.coord i))) hs
      (by rw [sub_sub_sub_cancel_right]; exact hd _)]
    exact hc.2.1 i hi
  · rw [span_pair_eq_of_span_eq hs, mem_span_pair_iff_of_sub_mem (by rw [sub_sub_sub_cancel_right]; exact hd s)]
    exact hc.2.2 s

section
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
  {mt : ℕ} {t : Fin mt → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ChartFormCorrespondence.sub_mem_span_of_isLiftOf {D : DoubleChart p Λ K kb Kb} {P : UntiltPoint Vp Λ K t} {j j' : D.S →+* WittVector p O}
    (hj : D.IsChartLift Vp P j) (hj' : D.IsChartLift Vp P j') (s : D.S) :
    j' s - j s ∈ Ideal.span {j (D.C.definingEquation p)} :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltSupNormOnBall.sub_mem_span_definingEquation_of_isChartLift Vp (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) hj hj' s

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ChartFormCorrespondence.span_eq_of_isLiftOf {D : DoubleChart p Λ K kb Kb} {P : UntiltPoint Vp Λ K t} {j j' : D.S →+* WittVector p O}
    (hj : D.IsChartLift Vp P j) (hj' : D.IsChartLift Vp P j') :
    Ideal.span {j (D.C.definingEquation p)} = Ideal.span {j' (D.C.definingEquation p)} := by
  obtain ⟨-, -, -, hsp, -⟩ := hj
  obtain ⟨-, -, -, hsp', -⟩ := hj'
  rw [hsp, hsp']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ChartFormCorrespondence.corresponds_of_isChartLift {D : DoubleChart p Λ K kb Kb} {P : UntiltPoint Vp Λ K t} {j j' : D.S →+* WittVector p O}
    {τ : D.S →+* O}
    (hj : D.IsChartLift Vp P j) (hj' : D.IsChartLift Vp P j')
    (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.Corresponds Vp D.C j τ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.Corresponds Vp D.C j' τ :=
  corresponds_of_span_eq_of_sub_mem hc (span_eq_of_isLiftOf hj hj') (sub_mem_span_of_isLiftOf hj hj')

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ChartFormCorrespondence.eq_of_isChartForm {D : DoubleChart p Λ K kb Kb} {τP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb Kb} {σ σ' : D.S →+* O}
    (h : D.IsChartForm Vp τP σ) (h' : D.IsChartForm Vp τP σ') : σ' = σ := by
  ext s
  obtain ⟨hm, ht, hη⟩ := h
  obtain ⟨hm', ht', hη2⟩ := h'
  have hx : ∀ τ : D.S →+* O, τ D.C.monomial = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt D.C τ := fun τ => by
    simp [StrictLogChart.monomial, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt]
  have key : ∀ n, Vp.v (σ' s - σ s) ≤
      max (Vp.v (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt D.C σ')) (Vp.v (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt D.C σ)) ^ n := fun n => by
    obtain ⟨x, y, hxy⟩ := (D.modπb n).1 s
    have e0 : Ideal.Quotient.mk _ (s - D.C.monomial ^ n * y) = D.ιb x := by
      rw [map_sub, ← hxy, sub_sub_cancel]
    have e1 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.inj ((hη2 x _ e0).symm.trans (hη x _ e0))
    rw [map_sub, map_sub] at e1
    have b : ∀ τ : D.S →+* O, Vp.v (τ (D.C.monomial ^ n * y)) ≤ Vp.v (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt D.C τ) ^ n :=
      fun τ => by
        rw [map_mul, map_pow, hx, map_mul, map_pow]
        exact mul_le_of_le_one_right zero_le (Vp.le_one _)
    rw [show σ' s - σ s = σ' (D.C.monomial ^ n * y) - σ (D.C.monomial ^ n * y) by linear_combination e1]
    exact (Vp.v.map_sub _ _).trans (max_le ((b _).trans (pow_le_pow_left₀ zero_le (le_max_left _ _) n))
      ((b _).trans (pow_le_pow_left₀ zero_le (le_max_right _ _) n)))
  refine sub_eq_zero.1 (Vp.eq_zero _ ?_)
  by_contra h0
  obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one (pos_iff_ne_zero.2 h0) (max_lt ht'.2 ht.2)
  exact absurd (key n) (not_le.2 hn)

end

end ChartFormCorrespondence

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
