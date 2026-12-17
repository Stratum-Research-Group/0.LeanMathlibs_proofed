import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.PointExtensionBoundaryIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.RelativeUnitsAndSpans
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TorsorAlgebraReductionSurjective
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TorsorAlgebraUnramified
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.CongruenceAndNearness
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltFieldIsValued)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

namespace ChartPairDictionary

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {FV : EquivariantBoundaryVariety Λ KV j}
  {TD : TiltProductData Vp Λ kb red KV t j FV} {ek : IsSurjectiveReductionWithKernel p red t}

theorem tiltCoord_mem_weightSpace (i : Fin TD.r) : TD.tiltCoord i ∈ TD.T.Fb.G.pc (torusWeight j TD.r i) := (TD.clauses.2.2.2.2.2.2.2.2.2.2.1 i).2

theorem weight_natAdd (i i' : Fin TD.r) : torusWeight j TD.r i (Fin.natAdd j i') = if i = i' then 1 else 0 := by
  by_cases h : i = i'
  · subst h; simp [torusWeight]
  · have h' : ¬ (j + (i' : ℕ) = j + (i : ℕ)) := fun e => h (Fin.ext (by omega))
    rw [if_neg h]
    simp only [torusWeight, Fin.val_natAdd]
    rw [if_neg h']

section
variable {K₀ : Type u} [Field K₀] [Algebra Λ K₀] [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety j KV} {V : PointSpace Λ KV} {r₀ : ℕ} {KY : Type u} [Field KY] [Algebra kb KY]
  (Y : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartProductData TD ek F₀ N X' V r₀ KY) (At : TranslatedCoordinateAtlas Y.FY) (lk : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.AtlasAgreement Y At) (c : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.PresentationChain Y.FY Y.FY.X) (pp : Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.BoundaryIdealPrincipal Y.FY)

theorem hasValue_tiltCoord_iff_hasValue_coord (i : At.ι) (ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb KY) (ξ : Fin (Y.L (lk.e i)).doubleChart.zc.n → O)
    (ξe : Fin (Y.L (lk.e i)).doubleChart.P.numUnmatched → O) :
    (∀ a, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ (Y.ib (TD.tiltCoord a)) (Sum.elim (fun l => ξ l.1) ξe ((Y.L (lk.e i)).doubleChart.P.componentLabel a))) ↔
      ∀ a, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ ((atlasChartPairData At).X a) (Sum.elim (fun l => ξ l.1) ξe (labelEquiv Y At lk i a)) := by
  constructor
  · intro h a
    have e : (atlasChartPairData At).X a = Y.ib (TD.tiltCoord (Fin.cast lk.hr a)) := lk.hX a
    rw [e]
    exact h (Fin.cast lk.hr a)
  · intro h k
    have e1 : Fin.cast lk.hr (Fin.cast lk.hr.symm k) = k := by ext; simp
    have e : (atlasChartPairData At).X (Fin.cast lk.hr.symm k) = Y.ib (TD.tiltCoord (Fin.cast lk.hr (Fin.cast lk.hr.symm k))) :=
      lk.hX _
    have h1 := h (Fin.cast lk.hr.symm k)
    rw [e, e1] at h1
    have e2 : labelEquiv Y At lk i (Fin.cast lk.hr.symm k) = (Y.L (lk.e i)).doubleChart.P.componentLabel k := by
      show (Y.L (lk.e i)).doubleChart.P.componentLabel (Fin.cast lk.hr (Fin.cast lk.hr.symm k)) = _
      rw [e1]
    rw [e2] at h1
    exact h1

theorem liesOver_iff_exists_reduction [FaithfulSMul Λ KV] (hLiesOverIffCompatReduction : LiesOverIffHasCompatibleReduction Vp Λ kb) (F : EquivariantBoundaryVariety Λ KV j) (hSup : TiltStandingHypotheses Vp red F FV V ek)
    (hp : FV.p = p) (i : At.ι) (ζ : TubeTiltPoint Vp (bundledFrame Y.FY c pp)) (P : {P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ KV t // P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.boundaryPoints F V})
    (hval : ∀ a : (atlasChartPairData At).A i, ∃ c : O, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ.1 a c) :
    LiesOver TD.T.toCompletionTiltPair TD.ι Y.ib ζ.1 P.1 ↔
      ∃ (j' : (Y.L (lk.e i)).doubleChart.zc.S →+* WittVector p O) (τ₀ ξ : Fin (Y.L (lk.e i)).doubleChart.zc.n → O)
        (ξe : Fin (Y.L (lk.e i)).doubleChart.P.numUnmatched → O)
        (ρ : TorsorAlgebra p (Y.L (lk.e i)).doubleChart.zc.C (Y.L (lk.e i)).doubleChart.P.J (Y.L (lk.e i)).doubleChart.P.numUnmatched →+*
          O ⧸ Ideal.span {admissibleMonomial (Y.L (lk.e i)).doubleChart.zc.C ξ}),
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift (Y.L (lk.e i)).doubleChart.zc (AlgHom.id Λ KV) P.1 j' τ₀ ∧
        (∀ l, l ∉ (Y.L (lk.e i)).doubleChart.P.J → ξ l = 1) ∧ (∀ e, Vp.v (ξe e) = 1) ∧
        IsAdmissible Vp (Y.L (lk.e i)).doubleChart.zc.C τ₀ ξ ∧
        (∀ a, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ.1 ((atlasChartPairData At).X a) (Sum.elim (fun l => ξ l.1) ξe (labelEquiv Y At lk i a))) ∧
        IsReductionOnTorsorAlgebra (Y.L (lk.e i)).doubleChart.zc.C (Y.L (lk.e i)).doubleChart.P.J j' ξ ξe (admissibleMonomial (Y.L (lk.e i)).doubleChart.zc.C ξ) ρ ∧
        ∀ e (a : (atlasChartPairData At).A i) (c : O), Ideal.Quotient.mk _ a = firstSectionModUniformizer Y At lk i e →
          Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ.1 a c → ρ e = Ideal.Quotient.mk _ c := by
  have hInZ : (productExtension Y At lk i).IsIntegralCentredPoint ζ.1 := by
    obtain ⟨hs, hT⟩ := TiltDictionary.mem_spec_and_uniformizer_lt_one_of_tubePoint (bundledFrame Y.FY c pp) (atlasChartPairData At) i ζ hval
    exact ⟨hs, hval, hT⟩
  refine (hLiesOverIffCompatReduction red t F FV V TD ek (Y.L (lk.e i)).doubleChart KY (productExtension Y At lk i) hp hSup ζ.1 P.1 hInZ P.2).trans ⟨?_, ?_⟩
  · rintro ⟨j', τ₀, ξ, ξe, ρ, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨j', τ₀, ξ, ξe, ρ, h1, h2, h3, h4, (hasValue_tiltCoord_iff_hasValue_coord Y At lk i ζ.1 ξ ξe).1 h5, h6, h7⟩
  · rintro ⟨j', τ₀, ξ, ξe, ρ, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨j', τ₀, ξ, ξe, ρ, h1, h2, h3, h4, (hasValue_tiltCoord_iff_hasValue_coord Y At lk i ζ.1 ξ ξe).2 h5, h6, h7⟩

include lk in
theorem exists_liesOver [FaithfulSMul Λ KV] (hExO : ExistsPointOverOnChart Vp Λ kb) (hUp : ExistsCentredLiftInCharts Vp Λ kb) (F : EquivariantBoundaryVariety Λ KV j)
    (hSup : TiltStandingHypotheses Vp red F FV V ek) (P : {P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ KV t // P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.boundaryPoints F V}) :
    ∃ ζ : TubeTiltPoint Vp (bundledFrame Y.FY c pp), LiesOver TD.T.toCompletionTiltPair TD.ι Y.ib ζ.1 P.1 := by
  obtain ⟨a, P', hR, hP'⟩ := hUp red t F FV V TD ek Y.m (fun a => (Y.L a).doubleChart) hSup Y.good.2.2.2.1 P.1 P.2
  obtain ⟨i, rfl⟩ := lk.e.surjective a
  obtain ⟨ζ, hInZ, hlies, -⟩ :=
    hExO red t F FV V TD ek (Y.L (lk.e i)).doubleChart KY (productExtension Y At lk i) hSup P.1 P' P.2 hR hP'
  obtain ⟨hs, hval, hT⟩ := hInZ
  obtain ⟨w, hw, hTO⟩ := TiltDictionary.exists_tube_point_of_mem_spec (bundledFrame Y.FY c pp) (atlasChartPairData At) i ζ hs hval hT
  exact ⟨⟨ζ, w, hw, hTO⟩, hlies⟩

set_option maxHeartbeats 1600000 in
theorem exists_chart_lift_of_move (hp : FV.p = p) (hOm : OpenMoveCharacterization Y hp At.tor) :
    ∀ P P' : SpacePoint Vp Λ t X'.F V, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove (some N) X' P.1 P'.1 true →
      ∃ (i : At.ι) (j' : (Y.L (lk.e i)).doubleChart.zc.S →+* WittVector p O) (τ₀ ξ : Fin (Y.L (lk.e i)).doubleChart.zc.n → O)
        (ξe : Fin (Y.L (lk.e i)).doubleChart.P.numUnmatched → O)
        (ρ : TorsorAlgebra p (Y.L (lk.e i)).doubleChart.zc.C (Y.L (lk.e i)).doubleChart.P.J (Y.L (lk.e i)).doubleChart.P.numUnmatched →+*
          O ⧸ Ideal.span {admissibleMonomial (Y.L (lk.e i)).doubleChart.zc.C ξ})
        (β : Fin (Y.L (lk.e i)).tauData.cB.n → O)
        (ρB : Localization.Away (Y.τ (lk.e i)).h →+* O ⧸ Ideal.span {admissibleMonomial (Y.L (lk.e i)).doubleChart.zc.C ξ})
        (Q : SpacePoint Vp Λ t X'.F V),
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift (Y.L (lk.e i)).doubleChart.zc (AlgHom.id Λ KV) P.1 j' τ₀ ∧
        (∀ l, l ∉ (Y.L (lk.e i)).doubleChart.P.J → ξ l = 1) ∧ (∀ e, Vp.v (ξe e) = 1) ∧
        IsAdmissible Vp (Y.L (lk.e i)).doubleChart.zc.C τ₀ ξ ∧
        IsReductionOnTorsorAlgebra (Y.L (lk.e i)).doubleChart.zc.C (Y.L (lk.e i)).doubleChart.P.J j' ξ ξe (admissibleMonomial (Y.L (lk.e i)).doubleChart.zc.C ξ) ρ ∧
        (∀ c, Vp.v (β c) < 1) ∧ IsPointOfBasicOpen (Y.τ (lk.e i)) ρ (fun c => Ideal.Quotient.mk _ (β c)) ρB ∧
        (∃ (jQ : (Y.L (lk.e i)).doubleChart.zc.S →+* WittVector p O) (τQ : Fin (Y.L (lk.e i)).doubleChart.zc.n → O),
          Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift (Y.L (lk.e i)).doubleChart.zc (AlgHom.id Λ KV) Q.1 jQ τQ ∧
          IsAdmissible Vp (Y.L (lk.e i)).doubleChart.zc.C τQ ξ ∧
          IsReductionOnTorsorAlgebra (Y.L (lk.e i)).doubleChart.zc.C (Y.L (lk.e i)).doubleChart.P.J jQ ξ ξe (admissibleMonomial (Y.L (lk.e i)).doubleChart.zc.C ξ)
            (ρB.comp (Y.τ (lk.e i)).tau)) ∧
        ∃ ζQ ζ' : TubeTiltPoint Vp (bundledFrame Y.FY c pp), (∀ a : (atlasChartPairData At).A i, ∃ c : O, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζQ.1 a c) ∧
          (∀ a, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζQ.1 ((atlasChartPairData At).X a) (Sum.elim (fun l => ξ l.1) ξe (labelEquiv Y At lk i a))) ∧
          LiesOver TD.T.toCompletionTiltPair TD.ι Y.ib ζQ.1 Q.1 ∧ LiesOver TD.T.toCompletionTiltPair TD.ι Y.ib ζ'.1 P'.1 ∧
          Relation.ReflTransGen (fun y y' : TubeTiltPoint Vp (bundledFrame Y.FY c pp) =>
            ∃ i', IsOpenMove Vp ((atlasChartPairData At).A i') (atlasChartPairData At).tor y.1 y'.1) ζQ ζ' := by
  intro P P' hmv
  obtain ⟨a, j', τ₀, ξ, ξe, ρ, β, ρB, Q, h1, h2, h3, h4, h5, h6, h7, h8, ζQ, ζ', h9, h10, h11, h12, h13⟩ :=
    hOm P P' hmv
  obtain ⟨i, rfl⟩ := lk.e.surjective a
  refine ⟨i, j', τ₀, ξ, ξe, ρ, β, ρB, Q, h1, h2, h3, h4, h5, h6, h7, h8, ζQ, ζ', ?_,
    (hasValue_tiltCoord_iff_hasValue_coord Y At lk i ζQ.1 ξ ξe).1 h10, h11, h12, ?_⟩
  · intro x
    have hx : (x : KY) ∈ Y.A (lk.e i) := by rw [← lk.hA i]; exact x.2
    exact h9 ⟨x, hx⟩
  · refine Relation.ReflTransGen.mono (fun z z' hz => ?_) _ _ h13
    obtain ⟨a', hm⟩ := hz
    obtain ⟨i', rfl⟩ := lk.e.surjective a'
    refine ⟨i', ?_⟩
    show IsOpenMove Vp (At.Y i').A At.tor z.1 z'.1
    rw [lk.hA i']
    exact hm

end

end ChartPairDictionary

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
