import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.GradedExpansionOfWindow
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.BoundaryPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.DeltaAtBoundaryPointsBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.MonomialNormAlongMoves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SupremumConstantAlongOpenMoves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.ChartLocalExpansionData
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

universe u

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem supTConstAlongOpenMovesOfLevel_of_chartData (hIso : SupInvariantUnderMovesOnChartData Λ p κ red s t φ) (hTau : ChartLocalExpansionDataExistsOfWindow Λ p κ red s t φ) (hΔ : TiltChartAtlas.ExistsDeltaAtBoundaryPoints p Λ κ)
    (hP : ValuativePointProperties Λ) (hM : ModelProperties Λ) (hV : VarietyProperties Λ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.SupTConstAlongOpenMovesOfLevel Λ p κ red s t φ := by
  intro hB K K' _ _ _ _ _ _ _ _ F₀ N l X' O _ _ _ Vp hPrem hSupConstancy hBig hAC V T r₀ hW I hStab P hPZ Q hQ
  have hN1 : 1 ≤ N := (hPrem.2.1 N rfl).1
  have hStd : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.StandingHypotheses p F₀ X' V Vp N := ⟨hW.2.1, hW.2.2.1, hW.2.2.2.1, hW.1⟩
  have hTC := hTau hB K K' F₀ N l X' O Vp hPrem hSupConstancy hBig hAC V T r₀ hW
  have hC : UntiltFieldIsValued Vp := hPrem.2.2.2.1
  obtain ⟨W, hWm, hVW⟩ := id hW.1
  have hTm : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsInvertibleMonomialIdeal X'.F V T := hW.2.2.2.2.2.1
  have hTπ := hW.2.2.2.2.2.2.1
  have hPT : ∀ P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube (V := Vp) (t := t) X'.F V,
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V (pullback X'.F.X X'.F.π) P < Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V T P ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V T P < 1 := by
    intro P' hP'
    obtain ⟨hPR, h1, ⟨R, hR, hc⟩, hlt⟩ := hP'
    have hT1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V T P' < 1 :=
      BoundaryComponentGluing.untiltIdealNorm_lt_one_of_pow_eq_boundaryIdeal hC hP hM hV hWm hVW hTm hTπ hlt hR hc
    refine ⟨?_, hT1⟩
    obtain ⟨m, hm, hTR⟩ := hTm.2.2 R hR
    have hmR : m ∈ R := hm.1
    have hbd := BoundaryComponentGluing.one_notMem_pullback_of_untiltIdealNorm_lt_one hC hP hM hWm hlt (hVW.1 hR) hc
    have hr2 : 2 ≤ r₀ := by
      obtain ⟨δ, hδ⟩ := hΔ red t X'.F V T r₀ ⟨e, s, φ, hB⟩ (X'.pEq.trans F₀.pe) hSupConstancy
        ⟨hW.1, hW.2.1, hW.2.2.1, trivial, hW.2.2.2.2⟩ R hR hbd
      have h1 := TiltChartAtlas.DimensionPDegree.one_le_of_dimAddPDegreeEq hm.2.1 hmR (hTπ R hR m hTR) hbd hδ
      have h2 := hW.2.2.2.2.2.2.2 R hR hbd δ hδ
      omega
    have hVv : IsNormalVariety V := hV.openVar K' V W (hM.var hWm).1 hVW ⟨R, hR⟩
    set w := UntiltPointSubalgebra.toLocalSeminorm hC P'
    have e1 : idealNorm V T w = w.v m := by
      obtain ⟨⟨g, hg, e⟩, -⟩ := hP.norm (W := V) (J := T) (w := w) (T := {m}) hVv hR hc (Set.finite_singleton m)
        (Set.singleton_nonempty m) (Set.singleton_subset_iff.mpr hmR) hTR
      rw [Set.mem_singleton_iff.mp hg] at e
      exact e
    have e2 : idealNorm V (pullback X'.F.X X'.F.π) w = w.v (m ^ r₀) := by
      obtain ⟨⟨g, hg, e⟩, -⟩ := hP.norm (W := V) (J := pullback X'.F.X X'.F.π) (w := w) (T := {m ^ r₀}) hVv hR hc
        (Set.finite_singleton _) (Set.singleton_nonempty _) (Set.singleton_subset_iff.mpr (pow_mem hmR r₀))
        (hTπ R hR m hTR)
      rw [Set.mem_singleton_iff.mp hg] at e
      exact e
    have hmw : m ∈ w.R := hc.1 hmR
    have hcos : IsCosupportedIn V T (pullback X'.F.X X'.F.π) := by
      intro R' hR' f hf
      obtain ⟨m', hm', hTR'⟩ := hTm.2.2 R' hR'
      rw [hTπ R' hR' m' hTR'] at hf
      have hm'R : m' ∈ R' := hm'.1
      have hfR : f ∈ R' := BoundaryIdealNormUnderMoves.spanIn_subset (Set.singleton_subset_iff.mpr (pow_mem hm'R r₀)) hf
      refine ⟨hfR, 1, ?_⟩
      rw [pow_one, hTR', show spanIn R' (spanIn R' {m'}) = spanIn R' {m'} by unfold spanIn; rw [Submodule.span_eq]]
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hf
      refine Submodule.mem_span_singleton.mpr ⟨a * ⟨m' ^ (r₀ - 1), pow_mem hm'R _⟩, ?_⟩
      rw [mul_smul]
      congr 1
      change m' ^ (r₀ - 1) * m' = m' ^ r₀
      rw [← pow_succ]
      congr 1
      omega
    have hpos : 0 < idealNorm V T w := hM.pos hWm hVW hTm.1 hcos ⟨hPR, h1, R, hR, hc⟩
    rw [e1] at hpos
    have hlt1 : w.v m < 1 := by
      have e5 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V T P' = idealNorm V T w := rfl
      rw [e5, e1] at hT1
      exact hT1
    have e6 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V (pullback X'.F.X X'.F.π) P' = idealNorm V (pullback X'.F.X X'.F.π) w := rfl
    have e7 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V T P' = idealNorm V T w := rfl
    rw [e6, e7, e1, e2, BoundaryComponentGluing.toFun_pow w hmw]
    exact pow_lt_self_of_lt_one₀ hpos hlt1 (by omega)
  exact (hIso hB K K' F₀ N X' V I T hN1 hTm O Vp hTC hAC hStd (hPrem.2.1 N rfl) hPrem.2.2.1 hC hStab hPT P
    hPZ.1).1 Q hQ

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
