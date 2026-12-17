import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.DictionaryProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.BasicOpenPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.RestrictedZariskiChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.OpenMoveReductionCongruence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.FormallyUnramifiedNilpotentUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.ReductionBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.AdmissibleRadiusNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedTaylorPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.CongruenceAndNearness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.CorrespondenceData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltFrame
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TorsorAlgebra
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPairChartBasis
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuasiProjectiveSections
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FormalEtaleLifting
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RationalPowerIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorFrames
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantMoves
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.ZeroSectionNeighborhoods.ZeroSectionNeighborhoodMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MovesAndReductions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftsAndReductions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussQuotientTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormInf
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SupGaussDecomposition
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.WindowLemmaOpenBall
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PowerSeriesDistinguishedLocal
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianBallPoint
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormLaurent
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogLiftFunctoriality
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.TeichmullerCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.FormalExpansionChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.LogLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.PAdicPBasisLifting
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SharpSurjective
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdicFormallyEtaleLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.ReductionWithLiftedGenerators
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.BasicOpenPointValue

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltFieldIsValued)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight boundaryTube)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable (Vp : PerfectCompleteValuation p O) {kb K : Type u} [Field kb] [Field K] [Algebra kb K]

theorem hasValue_zero (ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ 0 0 := ⟨ζ.R.zero_mem, by
  show ζ.η 0 = _
  rw [map_zero, map_zero]⟩

theorem hasValue_mul {ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K} {f g : K} {c d : O} (hf : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ f c) (hg : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ g d) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ (f * g) (c * d) := by
  obtain ⟨hf, ef⟩ := hf
  obtain ⟨hg, eg⟩ := hg
  refine ⟨ζ.R.mul_mem hf hg, ?_⟩
  show ζ.η (⟨f, hf⟩ * ⟨g, hg⟩) = _
  rw [map_mul, ef, eg, map_mul]

theorem hasValue_add {ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K} {f g : K} {c d : O} (hf : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ f c) (hg : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ g d) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ (f + g) (c + d) := by
  obtain ⟨hf, ef⟩ := hf
  obtain ⟨hg, eg⟩ := hg
  refine ⟨ζ.R.add_mem hf hg, ?_⟩
  show ζ.η (⟨f, hf⟩ + ⟨g, hg⟩) = _
  rw [map_add, ef, eg, map_add]

noncomputable def valueRingHom (ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K) (A : Subalgebra kb K) (h : ∀ a : A, ∃ c : O, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ a c) : A →+* O where
  toFun a := (h a).choose
  map_one' := ValueProduct.hasValue_unique Vp ζ (h 1).choose_spec (OpenMoveCongruence.hasValue_one Vp ζ)
  map_mul' a b := ValueProduct.hasValue_unique Vp ζ (h (a * b)).choose_spec (hasValue_mul Vp (h a).choose_spec (h b).choose_spec)
  map_zero' := ValueProduct.hasValue_unique Vp ζ (h 0).choose_spec (hasValue_zero Vp ζ)
  map_add' a b := ValueProduct.hasValue_unique Vp ζ (h (a + b)).choose_spec (hasValue_add Vp (h a).choose_spec (h b).choose_spec)

theorem hasValue_valueRingHom (ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K) (A : Subalgebra kb K) (h : ∀ a : A, ∃ c : O, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ a c) (a : A) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ a (valueRingHom Vp ζ A h a) := (h a).choose_spec

theorem valueRingHom_eq_of_hasValue {ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K} {A : Subalgebra kb K} {h : ∀ a : A, ∃ c : O, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ a c} {a : A} {c : O}
    (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ a c) : valueRingHom Vp ζ A h a = c := ValueProduct.hasValue_unique Vp ζ (h a).choose_spec hc

noncomputable def quotientValueRingHom (ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K) (A : Subalgebra kb K) (h : ∀ a : A, ∃ c : O, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ a c) (π : A) (ϖ : O)
    (hd : ϖ ∣ valueRingHom Vp ζ A h π) : A ⧸ Ideal.span {π} →+* O ⧸ Ideal.span {ϖ} :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (valueRingHom Vp ζ A h)) (fun a ha => by
    obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [RingHom.comp_apply, map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact dvd_mul_of_dvd_right hd _)

theorem quotientValueRingHom_mk (ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K) (A : Subalgebra kb K) (h : ∀ a : A, ∃ c : O, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ a c) (π : A) (ϖ : O)
    (hd : ϖ ∣ valueRingHom Vp ζ A h π) (a : A) :
    quotientValueRingHom Vp ζ A h π ϖ hd (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (valueRingHom Vp ζ A h a) :=
  Ideal.Quotient.lift_mk _ _ _

theorem exists_hasValue_of_isOpenMove {A : Subalgebra kb K} {q : LocalPresentation kb K} {ζ ζ' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K} (h : IsOpenMove Vp A q ζ ζ') :
    ∀ a : A, ∃ c : O, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ a c := by
  intro a
  obtain ⟨hAR, _, _, x, ψ, _, _, hc⟩ := h
  obtain ⟨cf, hcf, _⟩ := hc a a.2
  have h0 : coeff 0 (q.τ a) = (a : K) := by rw [coeff_zero_eq_constantCoeff_apply]; exact q.id0 a
  have hm : coeff 0 (q.τ a) ∈ ζ.R := by rw [h0]; exact hAR a.2
  refine ⟨coeff 0 cf, hAR a.2, ?_⟩
  rw [← hcf 0 hm]
  congr 1
  exact Subtype.ext h0.symm

theorem hasValue_of_isOpenMove_of_expansion_eq_C {A : Subalgebra kb K} {q : LocalPresentation kb K} {ζ ζ' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K} (h : IsOpenMove Vp A q ζ ζ') {f : K}
    (hf : f ∈ A) (hq : q.τ f = C f) {x : O} (hx : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ f x) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ' f x := by
  classical
  obtain ⟨hAR, hAR', _, a, ψ, _, hψ, hc⟩ := h
  obtain ⟨cf, hcf, hv⟩ := hc f hf
  have hcC : cf = C x := by
    ext d
    by_cases hd : d = 0
    · subst hd
      have hm : coeff 0 (q.τ f) ∈ ζ.R := by rw [hq, coeff_zero_C]; exact hAR hf
      have e := hcf 0 hm
      obtain ⟨hm', ex⟩ := hx
      rw [coeff_zero_C]
      apply IsFractionRing.injective O (FractionRing O)
      rw [← e, ← ex]
      congr 1
      exact Subtype.ext (show coeff 0 (q.τ f) = f by rw [hq, coeff_zero_C])
    · have hm : coeff d (q.τ f) ∈ ζ.R := by rw [hq, coeff_C, if_neg hd]; exact zero_mem _
      have e := hcf d hm
      rw [coeff_C, if_neg hd]
      apply IsFractionRing.injective O (FractionRing O)
      rw [← e, map_zero]
      have h0 : (⟨coeff d (q.τ f), hm⟩ : ζ.R) = 0 := Subtype.ext (show coeff d (q.τ f) = (0 : K) by rw [hq, coeff_C, if_neg hd])
      rw [h0, map_zero]
  refine ⟨hAR' hf, ?_⟩
  rw [hv (hAR' hf), hcC, hψ.2.1 x]

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.BasicOpenPointValue

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.BasicOpenPointValue

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltFieldIsValued)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight boundaryTube)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem apply_baseMap_of_isPointOfBasicOpen {E : Type u} [CommRing E] {nB : ℕ} {τ : ZeroSectionNbhdMap E nB} {B : Type u} [CommRing B] {f : E →+* B}
    {β : Fin nB → B} {e : Localization.Away τ.h →+* B} (h : IsPointOfBasicOpen τ f β e) (x : E) : e (τ.baseMap x) = f x :=
  RingHom.congr_fun h.1 x

theorem untiltIdealNorm_nonneg {Λ KV : Type u} [CommRing Λ] [Field KV] [Algebra Λ KV] {Vp : PerfectCompleteValuation p O} {mt : ℕ} {t : Fin mt → Λ} (W : PointSpace Λ KV) (J : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf Λ KV) (Q : UntiltPoint Vp Λ KV t) : 0 ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm W J Q := by
  apply Real.sSup_nonneg
  rintro x ⟨R, -, -, f, -, rfl⟩
  unfold UntiltPoint.seminorm
  split_ifs
  · exact NNReal.coe_nonneg _
  · exact le_refl _

theorem dvd_uniformizerOnChart (Vp : PerfectCompleteValuation p O) {kb K : Type u} [Field kb] [Field K] [Algebra kb K] {j : ℕ} {F : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.TorusVarietyWithBoundary kb K j}
    (D : MixedChartData F) (i : D.ι) (ψ : D.A i →+* O) (ϖ : O) (h : Vp.v (ψ ⟨D.T, D.T_mem i⟩) ^ D.r₀ = Vp.v ϖ) :
    ϖ ∣ ψ (uniformizerOnChart D i) := by
  rw [uniformizerOnChart, map_pow]
  exact Vp.dvd_of_le _ _ (by rw [map_pow, h])

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.BasicOpenPointValue

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltFieldIsValued)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight boundaryTube)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.BasicOpenPointValue

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

set_option maxHeartbeats 1600000 in
theorem ballStepsOfOpenMoveTarget (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] (hNV : ChartNormEqUntiltNormPow Vp Λ kb) (hNY : RadiusNormPowEqVarpiOfAdmissible Vp Λ kb) (hCB : ReductionCongModOfOpenMoveTarget Vp Λ kb) : BallStepsOfOpenMoveTarget Vp Λ kb := by
  intro red mt tΛ KV _ _ j F V Tv r₀ om I hAC hCy hr₀ ζ ζ' P P' i q hq hmove hl hl'
  have hInt : ∀ a : I.D.A i, ∃ c : O, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ.1 a c := exists_hasValue_of_isOpenMove Vp hmove
  have hInt' : ∀ a : I.D.A i, ∃ c : O, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ'.1 a c := fun a => OpenMoveCongruence.exists_hasValue_of_isOpenMove Vp hmove a a.2
  obtain ⟨j₁, τ₁, ξ, ξe, ρ, hL, hoff, hξe, hAdm, hX, hred, hρ⟩ := (I.RD i ζ P hInt).mp hl
  obtain ⟨j₂, τ₂, ξ', ξe', ρ', hL', hoff', hξe', hAdm', hX', hred', hρ'⟩ := (I.RD i ζ' P' hInt').mp hl'
  obtain ⟨_, hqX, _⟩ := hq.2.2
  have hXfix : ∀ a, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ'.1 (I.D.X a) (Sum.elim (fun l => ξ l.1) ξe (I.lab i a)) := fun a =>
    hasValue_of_isOpenMove_of_expansion_eq_C Vp hmove (I.Xmem i a) (by have h := hqX a; rw [(I.D.X_eq i).2] at h; exact h) (hX a)
  have hξ : ξ' = ξ := by
    funext l
    by_cases hlJ : l ∈ I.J i
    · have h1 := hX' ((I.lab i).symm (Sum.inl ⟨l, hlJ⟩))
      have h2 := hXfix ((I.lab i).symm (Sum.inl ⟨l, hlJ⟩))
      rw [Equiv.apply_symm_apply] at h1 h2
      exact ValueProduct.hasValue_unique Vp ζ'.1 h1 h2
    · rw [hoff l hlJ, hoff' l hlJ]
  have hξe2 : ξe' = ξe := by
    funext e
    have h1 := hX' ((I.lab i).symm (Sum.inr e))
    have h2 := hXfix ((I.lab i).symm (Sum.inr e))
    rw [Equiv.apply_symm_apply] at h1 h2
    exact ValueProduct.hasValue_unique Vp ζ'.1 h1 h2
  subst ξ' ξe'
  have ht := hasValue_valueRingHom Vp ζ.1 (I.D.A i) hInt ⟨I.D.T, I.D.T_mem i⟩
  have ht' := hasValue_valueRingHom Vp ζ'.1 (I.D.A i) hInt' ⟨I.D.T, I.D.T_mem i⟩
  have hnorm := hNY red _ F V Tv r₀ om I i ζ ξ ξe _ P j₁ τ₁ hL hAdm hX hoff hξe ht
  have hnorm' := hNY red _ F V Tv r₀ om I i ζ' ξ ξe _ P' j₂ τ₂ hL' hAdm' hX' hoff hξe ht'
  have hvϖ := ReductionBallValuation.v_admissibleMonomial_eq Vp hAdm
  have hLi : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp (I.zc i).C j₁ τ₁ := hL.2.1
  have hLi' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp (I.zc i).C j₂ τ₂ := hL'.2.1
  have hne : admissibleMonomial (I.zc i).C ξ ≠ 0 := fun h0 =>
    hLi.2.1 (Vp.eq_zero _ (by rw [← hvϖ, h0, map_zero]))
  have hvpos : 0 < Vp.v (admissibleMonomial (I.zc i).C ξ) := pos_iff_ne_zero.mpr fun h => hne (Vp.eq_zero _ h)
  have hvlt : Vp.v (admissibleMonomial (I.zc i).C ξ) < 1 := by rw [hvϖ]; exact hLi.2.2
  have hd : admissibleMonomial (I.zc i).C ξ ∣ valueRingHom Vp ζ.1 (I.D.A i) hInt (uniformizerOnChart I.D i) :=
    dvd_uniformizerOnChart Vp I.D i _ _ (by rw [I.r₀_eq]; exact hnorm)
  have hd' : admissibleMonomial (I.zc i).C ξ ∣ valueRingHom Vp ζ'.1 (I.D.A i) hInt' (uniformizerOnChart I.D i) :=
    dvd_uniformizerOnChart Vp I.D i _ _ (by rw [I.r₀_eq]; exact hnorm')
  set zb := quotientValueRingHom Vp ζ.1 (I.D.A i) hInt (uniformizerOnChart I.D i) _ hd with hzb
  set zb' := quotientValueRingHom Vp ζ'.1 (I.D.A i) hInt' (uniformizerOnChart I.D i) _ hd' with hzb'
  have hρz : ρ = zb.comp (I.sπ i) := RingHom.ext fun e => by
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I.sπ i e)
    rw [RingHom.comp_apply, ← ha, hzb, quotientValueRingHom_mk]
    exact hρ e a _ ha (hasValue_valueRingHom Vp ζ.1 (I.D.A i) hInt a)
  have hρz' : ρ' = zb'.comp (I.sπ i) := RingHom.ext fun e => by
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I.sπ i e)
    rw [RingHom.comp_apply, ← ha, hzb', quotientValueRingHom_mk]
    exact hρ' e a _ ha (hasValue_valueRingHom Vp ζ'.1 (I.D.A i) hInt' a)
  have hσ : ∀ e (a : I.D.A i) (c : O), Ideal.Quotient.mk _ a = I.tπ i e → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ.1 a c →
      (zb.comp (I.tπ i)) e = Ideal.Quotient.mk _ c := fun e a c ha hc => by
    rw [RingHom.comp_apply, ← ha, hzb, quotientValueRingHom_mk, valueRingHom_eq_of_hasValue Vp hc]
  have hσ' : ∀ e (a : I.D.A i) (c : O), Ideal.Quotient.mk _ a = I.tπ i e → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ'.1 a c →
      (zb'.comp (I.tπ i)) e = Ideal.Quotient.mk _ c := fun e a c ha hc => by
    rw [RingHom.comp_apply, ← ha, hzb', quotientValueRingHom_mk, valueRingHom_eq_of_hasValue Vp hc]
  obtain ⟨r, hr, hcong⟩ := hCB red _ F V Tv r₀ om I i q ζ ζ' ξ ξe _ (zb.comp (I.tπ i)) (zb'.comp (I.tπ i)) hq hmove
    hInt hX ht hσ hσ' hne
  obtain ⟨ev, hev1, hev2, hev3⟩ := I.t_eq i
  obtain ⟨ev', hev'1, hev'2⟩ := I.inv i
  obtain ⟨r1, hr1, hr1T⟩ := openMove_of_perfectCompleteValuation Vp kb I.A.K (I.D.A i) q ζ.1 ζ'.1 1 (I.D.A i).one_mem hmove
    (fun x hx => hInt ⟨x, hx⟩)
  have hbb : ∀ c, Vp.v (valueRingHom Vp ζ.1 (I.D.A i) hInt (I.bY i c) - valueRingHom Vp ζ'.1 (I.D.A i) hInt' (I.bY i c)) < 1 := by
    intro c
    have m1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.CoeffsCongrMod (I.D.A i) 1 (q.τ (I.bY i c : I.A.K)) (I.bY i c) := OpenMoveCongruence.coeffsCongrMod_of_coeff_sub_eq_mul _ _ _ _ fun d =>
      ⟨coeff d (q.τ (I.bY i c : I.A.K) - C (I.bY i c : I.A.K)), by
        rw [map_sub]
        refine sub_mem (I.coefB i q hq _ (I.bY i c).2 d) ?_
        rw [coeff_C]
        split_ifs
        · exact (I.bY i c).2
        · exact zero_mem _, (one_mul _).symm⟩
    obtain ⟨d, hd1, hd2⟩ := hr1T _ (I.bY i c).2 m1 _ _ 1 (hasValue_valueRingHom Vp ζ.1 (I.D.A i) hInt _)
      (hasValue_valueRingHom Vp ζ'.1 (I.D.A i) hInt' _) (OpenMoveCongruence.hasValue_one Vp ζ.1)
    rw [Vp.v.map_sub_swap, hd1, one_mul]
    exact lt_of_le_of_lt hd2 hr1
  set u : NNReal := Vp.v (valueRingHom Vp ζ.1 (I.D.A i) hInt ⟨I.D.T, I.D.T_mem i⟩) with hu
  have hu0 : 0 < u := pos_iff_ne_zero.mpr fun h => by
    rw [h, zero_pow (by omega)] at hnorm
    rw [← hnorm] at hvpos
    exact lt_irrefl _ hvpos
  have hu1 : u < 1 := (pow_lt_one_iff_of_nonneg hu0.le (by omega : r₀ ≠ 0)).mp (hnorm ▸ hvlt)
  have hupow : Vp.v (admissibleMonomial (I.zc i).C ξ) < u := hnorm ▸ pow_lt_self_of_lt_one₀ hu0 hu1 (by omega)
  obtain ⟨ϖ'', hϖ''⟩ := Vp.exists_val (max (Vp.v (admissibleMonomial (I.zc i).C ξ)) (r * u)) (lt_max_of_lt_left hvpos)
    (max_le (Vp.le_one _) (le_trans (mul_le_of_le_one_left hu0.le hr.le) hu1.le))
  have hdvd : ϖ'' ∣ admissibleMonomial (I.zc i).C ξ := Vp.dvd_of_le _ _ (by rw [hϖ'']; exact le_max_left _ _)
  have hdt : ∀ d : O, Vp.v d ≤ r → ϖ'' ∣ valueRingHom Vp ζ.1 (I.D.A i) hInt ⟨I.D.T, I.D.T_mem i⟩ * d := fun d hd =>
    Vp.dvd_of_le _ _ (by rw [hϖ'', map_mul, ← hu, mul_comm]; exact le_max_of_le_right (mul_le_mul_of_nonneg_right hd hu0.le))
  have hlt : Vp.v ϖ'' < u := by rw [hϖ'']; exact max_lt hupow (mul_lt_of_lt_one_left hu0 hr)
  have hc'' := hcong ϖ'' hdvd hdt
  have hle : Ideal.span {admissibleMonomial (I.zc i).C ξ} ≤ Ideal.span {ϖ''} :=
    Ideal.span_singleton_le_span_singleton.mpr hdvd
  have hφcong : (Ideal.Quotient.factor hle).comp ((zb.comp ev).comp (I.τ i).tau) =
      (Ideal.Quotient.factor hle).comp ((zb'.comp ev).comp (I.τ i).tau) := by
    refine RingHom.ext fun e => ?_
    have he : ev ((I.τ i).tau e) = I.tπ i e := (RingHom.congr_fun hev3 e).symm
    obtain ⟨y, hy, hmem⟩ := hc'' e
    simp only [RingHom.comp_apply] at hy ⊢
    rw [he, ← sub_eq_zero, ← map_sub, ← hy, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact hmem
  have h1 : IsPointOfBasicOpen (I.τ i) ρ (fun c => Ideal.Quotient.mk _ (valueRingHom Vp ζ.1 (I.D.A i) hInt (I.bY i c)))
      (zb.comp ev) :=
    ⟨by rw [RingHom.comp_assoc, hev1, hρz], fun c => by rw [RingHom.comp_apply, hev2 c, hzb, quotientValueRingHom_mk]⟩
  have h2 : IsPointOfBasicOpen (I.τ i) ρ' (fun c => Ideal.Quotient.mk _ (valueRingHom Vp ζ'.1 (I.D.A i) hInt' (I.bY i c)))
      (zb'.comp ev) :=
    ⟨by rw [RingHom.comp_assoc, hev1, hρz'], fun c => by rw [RingHom.comp_apply, hev2 c, hzb', quotientValueRingHom_mk]⟩
  have h3 : IsPointOfBasicOpen (I.τ i) ((zb'.comp ev).comp (I.τ i).tau)
      (fun c => -Ideal.Quotient.mk _ (valueRingHom Vp ζ'.1 (I.D.A i) hInt' (I.bY i c))) (zb'.comp ev') :=
    ⟨by rw [RingHom.comp_assoc, hev'1, RingHom.comp_assoc, ← hev3],
      fun c => by rw [RingHom.comp_apply, hev'2 c, RingHom.map_neg, hzb', quotientValueRingHom_mk]⟩
  have hnil : ∀ c, IsNilpotent (Ideal.Quotient.mk (Ideal.span {admissibleMonomial (I.zc i).C ξ})
      (valueRingHom Vp ζ.1 (I.D.A i) hInt (I.bY i c)) -
      Ideal.Quotient.mk _ (valueRingHom Vp ζ'.1 (I.D.A i) hInt' (I.bY i c))) := fun c => by
    rw [← map_sub]; exact isNilpotent_of_valuation_lt Vp _ _ hne (hbb c)
  obtain ⟨e0, he0⟩ := BasicOpenPointValue.exists_isPointOfBasicOpen_id_zero (I.τ i)
  obtain ⟨ρB, hρB⟩ := exists_isPointOfBasicOpen_of_isUnit (I.τ i) ρ (fun c => Ideal.Quotient.mk _ (valueRingHom Vp ζ.1 (I.D.A i) hInt (I.bY i c) -
      valueRingHom Vp ζ'.1 (I.D.A i) hInt' (I.bY i c)))
    (isUnit_eval₂Hom_localizingPoly_of_isNilpotent (I.τ i) (ρ.comp e0) ρ _
      (fun x => by rw [RingHom.comp_apply, apply_baseMap_of_isPointOfBasicOpen he0 x, RingHom.id_apply, sub_self]; exact IsNilpotent.zero)
      (fun c => by
        rw [RingHom.comp_apply, he0.2 c, Pi.zero_apply, map_zero, sub_zero]
        exact isNilpotent_of_valuation_lt Vp _ _ hne (hbb c)))
  obtain ⟨Q, hPQ, jQ, τQ, hLQ, hAdmQ, hredQ⟩ := I.pointTransfer i P j₁ τ₁ ξ ξe ρ _ ρB hL hAdm hξe hred hbb hρB
  have hB : IsPointOfBasicOpen (I.τ i) ρ (fun c => Ideal.Quotient.mk _ (valueRingHom Vp ζ.1 (I.D.A i) hInt (I.bY i c)) -
      Ideal.Quotient.mk _ (valueRingHom Vp ζ'.1 (I.D.A i) hInt' (I.bY i c))) ρB :=
    ⟨hρB.1, fun c => by rw [hρB.2 c]; exact map_sub _ _ _⟩
  have hCompMapEq := comp_map_eq_of_isPointOfBasicOpen_sub (I.τ i) (I.t0 i) (I.add i) (Ideal.Quotient.factor hle) ρ ρ' _ _ (zb.comp ev) (zb'.comp ev)
    (zb'.comp ev') ρB h1 h2 h3 hnil hφcong hB
  have hCM : CongMod ϖ'' (ρB.comp (I.τ i).tau) ρ' := fun e => by
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective ((ρB.comp (I.τ i).tau) e - ρ' e)
    refine ⟨y, hy, ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.factor_mk hle, hy, map_sub, sub_eq_zero]
    exact RingHom.congr_fun hCompMapEq e
  obtain ⟨hsame, hdV⟩ := nearOfReductionCongMod Vp (I.zc i).S (I.zc i).C (I.J i) (I.r' i) jQ j₂ τQ τ₂ ξ ξe ϖ''
    (ρB.comp (I.τ i).tau) ρ' hAC (I.hJ i) hLQ.2.1 hLi' hAdmQ hAdm' (fun l _ hl => by rw [hoff l hl, map_one])
    hredQ hred' hdvd (lt_trans hlt hu1) hCM
  have hQn : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V Tv Q.1 = (u : ℝ) := by
    have e1 := hNV red _ F V Tv r₀ om I hCy (by omega) i Q jQ τQ hLQ
    rw [← ReductionBallValuation.v_admissibleMonomial_eq Vp hAdmQ, ← hnorm] at e1
    push_cast at e1
    exact (pow_left_inj₀ (untiltIdealNorm_nonneg _ _ _) (NNReal.coe_nonneg _) (by omega)).mp e1.symm
  exact Relation.ReflTransGen.tail hPQ (Or.inl ⟨OpenMoveValueTransport.restrictedZariskiChart I i, jQ, j₂, τQ, τ₂, OpenMoveValueTransport.isChartLift_restrictedZariskiChart I i hLQ,
    OpenMoveValueTransport.isChartLift_restrictedZariskiChart I i hL', hsame, by rw [if_pos rfl, hQn, Real.toNNReal_coe]; exact lt_of_le_of_lt hdV hlt⟩)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence
