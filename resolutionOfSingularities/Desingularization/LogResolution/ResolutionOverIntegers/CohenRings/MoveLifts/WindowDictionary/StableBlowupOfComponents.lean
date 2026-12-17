import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.StableIdealOfComponents
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BoundaryComponentGluing

universe u

namespace BoundaryComponentGluing

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {tt : Fin mt → k}
variable {j n : ℕ} {F : EquivariantBoundaryVariety k K j} {W V : PointSpace k K} {C : Fin n → PointSpace k K} {om : UntiltPointRel Vp k K tt} {T : IdealSheaf k K}

theorem isCenter_of_dominates {P : UntiltPoint Vp k K tt} {R R' : Subalgebra k K} (hP : IsCenter P R') (hd : Dominates R' R) :
    IsCenter P R := by
  refine ⟨le_trans hd.1 hP.1, fun f hf => ⟨(hP.2 f (hd.1 hf)).1, ?_⟩⟩
  rw [(hP.2 f (hd.1 hf)).2]
  constructor
  · intro h hu; exact h ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩
  · intro h hu; exact (hd.2 ⟨hf, h⟩).2 hu

theorem normalizedBlowup_mono {V' : PointSpace k K} (h : V' ⊆ V) (J : IdealSheaf k K) : normalizedBlowup V' J ⊆ normalizedBlowup V J := by
  rintro R' ⟨R, hR, j, hj, hj0, A, hA, hR'A, hd⟩
  exact ⟨R, h hR, j, hj, hj0, A, hA, hR'A, hd⟩

theorem exists_dominates_of_mem_normalizedBlowup {V' : PointSpace k K} {J : IdealSheaf k K} {R' : Subalgebra k K} (h : R' ∈ normalizedBlowup V' J) :
    ∃ R ∈ V', Dominates R' R ∧ ∃ A, R' ∈ spec A := by
  obtain ⟨R, hR, j, hj, hj0, A, hA, hR'A, hd⟩ := h
  exact ⟨R, hR, hd, A, hR'A⟩

theorem mem_normalizedBlowup_of_isCenter (E : ComponentSetting F om W V T) {V' : PointSpace k K} (h : V' ⊆ V) {J J' : IdealSheaf k K} (hJ : ∀ R ∈ V', J' R = J R)
    {P : UntiltPoint Vp k K tt} {R0 : Subalgebra k K} (hR0 : R0 ∈ V') (hc0 : IsCenter P R0) {R' : Subalgebra k K}
    (hR' : R' ∈ normalizedBlowup V J) (hc : IsCenter P R') : R' ∈ normalizedBlowup V' J' := by
  obtain ⟨R, hR, j, hj, hj0, A, hA, hR'A, hd⟩ := hR'
  have e : R = R0 := isCenter_unique E.hC E.hP E.isNormalVariety (E.hVW.1 hR) (E.hVW.1 (h hR0)) (isCenter_of_dominates hc hd) hc0
  subst e
  refine ⟨R, hR0, j, ?_, hj0, A, ?_, hR'A, hd⟩
  · rw [hJ R hR0]; exact hj
  · rw [hJ R hR0]; exact hA

theorem pullback_eq_of_isOpenSubspace (E : ComponentSetting F om W V T) (hB : ChartAxioms k) {V' : PointSpace k K} (hV' : IsOpenSubspace V' V) {J : IdealSheaf k K}
    {R R' : Subalgebra k K} (hR : R ∈ V') (hd : Dominates R' R) (A : Subalgebra k K) (hA : R' ∈ spec A) :
    pullback V J R' = pullback V' J R' := by
  have hloc : IsLocalSubalgebra R' := (hB.spec_iff.mp hA).1
  have hVv : IsNormalVariety V := E.hV.openVar K V W E.isNormalVariety E.hVW ⟨R, hV'.1 hR⟩
  have hV'v : IsNormalVariety V' := E.hV.openVar K V' W E.isNormalVariety (isOpenSubspace_trans hV' E.hVW) ⟨R, hR⟩
  rw [E.hI.pull_at hVv (hV'.1 hR) hloc hd, E.hI.pull_at hV'v hR hloc hd]

theorem isPrincipalAt_congr {J J' : IdealSheaf k K} {R : Subalgebra k K} (h : J R = J' R) : IsPrincipalAt J R ↔ IsPrincipalAt J' R := by
  unfold IsPrincipalAt; rw [h]

theorem isInvertibleMonomialIdeal_of_subset {V' : PointSpace k K} (h : V' ⊆ V) {a : IdealSheaf k K} (ha : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsInvertibleMonomialIdeal F V a) : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsInvertibleMonomialIdeal F V' a :=
  ⟨fun A hA hs => ha.1 A hA (hs.trans h), fun A hA hi hs => ha.2.1 A hA hi (hs.trans h),
    fun R hR => ha.2.2 R (h hR)⟩

theorem existsStableBlowupOfNormRatio_of_components (E : ComponentSetting F om W V T) (hB : ChartAxioms k) (hD : IsBoundaryComponentDecomposition F V C) (hinv : F.G.IsCoveredByHomogeneousCharts V)
    (hc : ∀ i, ExistsStableBlowupOfNormRatio F om (withoutOtherPieces V C i) T) : ExistsStableBlowupOfNormRatio F om V T := by
  intro J I₀ aa bb x' x hJ hI₀ haa hbb hxx
  have hop : ∀ i, IsOpenSubspace (withoutOtherPieces V C i) V := fun i => (hD.2.2.2 i).1
  have h := fun i => hc i J I₀ aa bb x' x (isMonomialRadiusStable_restrict E (hop i) hJ) (isMonomialRadiusStable_restrict E (hop i) hI₀)
    (isInvertibleMonomialIdeal_of_subset (hop i).1 haa) (isInvertibleMonomialIdeal_of_subset (hop i).1 hbb) hxx
  choose I hIs hIp using h
  have hIi : ∀ i, IsCoherentIdeal (withoutOtherPieces V C i) (I i) := fun i => (hIs i).1
  have hIc : ∀ i, IsCosupportedIn (withoutOtherPieces V C i) (I i) (pullback F.X F.π) := fun i => (hIs i).2.2.1
  refine ⟨gluedIdeal C I, isMonomialRadiusStable_gluedIdeal E hD hinv hIs, fun P hPt hpi hyp => ?_⟩
  obtain ⟨i, hPi⟩ := exists_mem_boundaryPoints_withoutOtherPieces E.hC E.hP E.hM hD E.hW E.hVW.1 hPt
  obtain ⟨R0, hR0, hc0⟩ := hPi.1.2.2.1
  have hres : ∀ a : IdealSheaf k K, untiltIdealNorm (withoutOtherPieces V C i) a P = untiltIdealNorm V a P :=
    fun a => untiltIdealNorm_eq_of_subset E.hC E.hP E.isNormalVariety (hop i).1 E.hVW.1 ⟨R0, hR0, hc0⟩ a
  have hpl : ∀ R', R' ∈ normalizedBlowup (withoutOtherPieces V C i) I₀ ∨ R' ∈ normalizedBlowup (withoutOtherPieces V C i) (I i) →
      pullback V J R' = pullback (withoutOtherPieces V C i) J R' := by
    intro R' hR'
    rcases hR' with h1 | h1 <;>
    · obtain ⟨R, hR, hd, A, hA⟩ := exists_dominates_of_mem_normalizedBlowup h1
      exact pullback_eq_of_isOpenSubspace E hB (hop i) hR hd A hA
  have hyp' : untiltIdealNorm (withoutOtherPieces V C i) aa P ≤ x * untiltIdealNorm (withoutOtherPieces V C i) bb P →
      ∀ R₀ ∈ normalizedBlowup (withoutOtherPieces V C i) I₀, IsCenter P R₀ → IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R₀ ∧ IsPrincipalAt (pullback (withoutOtherPieces V C i) J) R₀ := by
    intro hax R₀ hR₀ hcR₀
    rw [hres, hres] at hax
    obtain ⟨h1, h2⟩ := hyp hax R₀ (normalizedBlowup_mono (hop i).1 I₀ hR₀) hcR₀
    exact ⟨h1, (isPrincipalAt_congr (hpl R₀ (Or.inl hR₀))).mp h2⟩
  obtain ⟨hA1, hA2⟩ := hIp i P hPi hpi hyp'
  refine ⟨fun R hR hcR => ?_, fun hax => ?_⟩
  · have hRi : R ∈ normalizedBlowup (withoutOtherPieces V C i) (I i) :=
      mem_normalizedBlowup_of_isCenter E (hop i).1 (fun R hR => (gluedIdeal_apply_eq_of_mem hD i (hIi i) (hIc i) hR).symm) hR0 hc0 hR hcR
    obtain ⟨h1, h2⟩ := hA1 R hRi hcR
    exact ⟨h1, (isPrincipalAt_congr (hpl R (Or.inr hRi))).mpr h2⟩
  · rw [← hres, ← hres] at hax
    obtain ⟨hB1, hB2⟩ := hA2 hax
    refine ⟨fun Q ⟨R, hR, hsg, hm⟩ => ?_, fun Q ⟨R, hR, hsg, hm⟩ => ?_⟩
    · have hRi : R ∈ normalizedBlowup (withoutOtherPieces V C i) I₀ := mem_normalizedBlowup_of_isCenter E (hop i).1 (fun _ _ => rfl) hR0 hc0 hR hsg.1
      obtain ⟨R1, hR1, hd1, -⟩ := exists_dominates_of_mem_normalizedBlowup hRi
      have e := hB1 Q ⟨R, hRi, hsg, hm⟩
      rw [untiltIdealNorm_gluedIdeal E hD i (hIi i) (hIc i) ⟨R1, hR1, isCenter_of_dominates hsg.2.1 hd1⟩,
        untiltIdealNorm_gluedIdeal E hD i (hIi i) (hIc i) ⟨R0, hR0, hc0⟩]
      exact e
    · have hRi : R ∈ normalizedBlowup (withoutOtherPieces V C i) (I i) :=
        mem_normalizedBlowup_of_isCenter E (hop i).1 (fun R hR => (gluedIdeal_apply_eq_of_mem hD i (hIi i) (hIc i) hR).symm) hR0 hc0 hR hsg.1
      obtain ⟨R1, hR1, hd1, -⟩ := exists_dominates_of_mem_normalizedBlowup hRi
      have e := hB2 Q ⟨R, hRi, hsg, hm⟩
      rw [← untiltIdealNorm_eq_of_subset E.hC E.hP E.isNormalVariety (hop i).1 E.hVW.1 ⟨R1, hR1, isCenter_of_dominates hsg.2.1 hd1⟩, ← hres]
      exact e

end
end BoundaryComponentGluing
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
