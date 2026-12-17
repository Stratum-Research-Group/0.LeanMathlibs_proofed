import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.StableBlowupOfComponents
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BoundaryComponentGluing

universe u

namespace BoundaryComponentGluing

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {tt : Fin mt → k}
variable {j n : ℕ} {F : EquivariantBoundaryVariety k K j} {W V : PointSpace k K} {C : Fin n → PointSpace k K} {om : UntiltPointRel Vp k K tt} {T : IdealSheaf k K}

theorem normalization_eq_self (hB : ChartAxioms k) {R : Subalgebra k K} (hpt : IsChartPoint R) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization R = R := by
  have hN : IsNormal R := (hB.pt hpt).2.1
  apply le_antisymm
  · exact Algebra.adjoin_le (fun x hx => hN x hx)
  · intro x hx
    have hint : IsIntegral R (algebraMap R K ⟨x, hx⟩) := isIntegral_algebraMap
    exact Algebra.subset_adjoin hint

theorem normalizedBlowupChart_one (hB : ChartAxioms k) {R : Subalgebra k K} (hpt : IsChartPoint R) : normalizedBlowupChart R {1} 1 = R := by
  have e1 : ((R : Set K) ∪ (fun f => f / (1 : K)) '' {1}) = (R : Set K) := by
    ext x
    constructor
    · rintro (h | ⟨y, hy, rfl⟩)
      · exact h
      · rw [Set.mem_singleton_iff.mp hy]
        show (1 : K) / 1 ∈ R
        rw [div_one]
        exact R.one_mem
    · intro h
      exact Or.inl h
  unfold normalizedBlowupChart
  rw [e1, Algebra.adjoin_eq]
  exact normalization_eq_self hB hpt

theorem mem_of_mem_normalizedBlowup_of_apply_eq_top (E : ComponentSetting F om W V T) (hB : ChartAxioms k) (hN : NormalizedBlowupProperties k) {J : IdealSheaf k K} (hJ : IsCoherentIdeal V J)
    {R1 : Subalgebra k K} (hR1 : R1 ∈ V) (h1 : J R1 = (R1 : Set K)) {R : Subalgebra k K} (hR : R ∈ normalizedBlowup V J)
    (hle : R1 ≤ R) : R ∈ V := by
  have hVv : IsNormalVariety V := E.hV.openVar K V W E.isNormalVariety E.hVW ⟨R1, hR1⟩
  obtain ⟨s, hs, -, hRs⟩ := (hN.at_pt (S := {1}) hVv hJ hR1 (by rw [h1, spanIn_one])).mp ⟨hR, hle⟩
  rw [Set.mem_singleton_iff.mp hs] at hRs
  obtain ⟨A, hA, hRA, -⟩ := E.hVW.2 R1 hR1
  rw [normalizedBlowupChart_one hB ⟨A, hA, hRA⟩] at hRs
  exact ((E.hV.gen hVv hR1).mp hRs).1

theorem existsStableResolvingBlowup_of_components (E : ComponentSetting F om W V T) (hB : ChartAxioms k) (hN : NormalizedBlowupProperties k) (hD : IsBoundaryComponentDecomposition F V C) (hinv : F.G.IsCoveredByHomogeneousCharts V)
    (hc : ∀ i, ExistsStableResolvingBlowup F om (withoutOtherPieces V C i) T) : ExistsStableResolvingBlowup F om V T := by
  intro J hJ
  have hop : ∀ i, IsOpenSubspace (withoutOtherPieces V C i) V := fun i => (hD.2.2.2 i).1
  have h := fun i => hc i J (isMonomialRadiusStable_restrict E (hop i) hJ)
  choose I hIs hI1 hI2 using h
  have hIi : ∀ i, IsCoherentIdeal (withoutOtherPieces V C i) (I i) := fun i => (hIs i).1
  have hIc : ∀ i, IsCosupportedIn (withoutOtherPieces V C i) (I i) (pullback F.X F.π) := fun i => (hIs i).2.2.1
  refine ⟨gluedIdeal C I, isMonomialRadiusStable_gluedIdeal E hD hinv hIs, fun R hR => ?_, fun P hPt hJc => ?_⟩
  · have hR' := hR
    obtain ⟨R1, hR1, j0, hj, hj0, A, hA, hRA, hd⟩ := hR'
    by_cases hex : ∃ i, R1 ∈ withoutOtherPieces V C i
    · obtain ⟨i, hi⟩ := hex
      have e := gluedIdeal_apply_eq_of_mem hD i (hIi i) (hIc i) hi
      have hRi : R ∈ normalizedBlowup (withoutOtherPieces V C i) (I i) := by
        refine ⟨R1, hi, j0, ?_, hj0, A, ?_, hRA, hd⟩
        · rw [← e]; exact hj
        · rw [← e]; exact hA
      obtain ⟨h1, h2⟩ := hI1 i R hRi
      exact ⟨h1, (isPrincipalAt_congr (pullback_eq_of_isOpenSubspace E hB (hop i) hi hd A hRA)).mpr h2⟩
    · push Not at hex
      have he := isEmpty_of_forall_notMem_withoutOtherPieces hD hR1 hex
      have hRV : R ∈ V := mem_of_mem_normalizedBlowup_of_apply_eq_top E hB hN (isCoherentIdeal_gluedIdeal E hD hIi hIc) hR1 (gluedIdeal_of_isEmpty he I R1) hR hd.1
      have hVv : IsNormalVariety V := E.hV.openVar K V W E.isNormalVariety E.hVW ⟨R, hRV⟩
      have h1 : (1 : K) ∈ pullback F.X F.π R := by
        by_contra h0
        obtain ⟨i, -⟩ := hD.2.1 R ⟨hRV, h0⟩
        exact he.false i
      refine ⟨E.snc R hRV, 1, ?_⟩
      rw [E.hI.pull_self hVv hJ.1 hRV, eq_top_of_isCosupportedIn_of_one_mem (isOpenSubspace_self E.hVW) hJ.1 hJ.2.2.1 hRV h1, spanIn_one]
  · obtain ⟨i, hPi⟩ := exists_mem_boundaryPoints_withoutOtherPieces E.hC E.hP E.hM hD E.hW E.hVW.1 hPt
    obtain ⟨R0, hR0, hc0⟩ := hPi.1.2.2.1
    have hJi : IsConstOnUnitBall F (withoutOtherPieces V C i) (withoutOtherPieces V C i) J P := by
      rintro Q ⟨R, hR, hsg, hm⟩
      have e := hJc Q ⟨R, (hop i).1 hR, hsg, hm⟩
      rw [untiltIdealNorm_eq_of_subset E.hC E.hP E.isNormalVariety (hop i).1 E.hVW.1 ⟨R, hR, hsg.2.1⟩ J,
        untiltIdealNorm_eq_of_subset E.hC E.hP E.isNormalVariety (hop i).1 E.hVW.1 ⟨R0, hR0, hc0⟩ J]
      exact e
    have hIc2 := hI2 i P hPi hJi
    rintro Q ⟨R, hR, hsg, hm⟩
    have e : R = R0 := isCenter_unique E.hC E.hP E.isNormalVariety (E.hVW.1 hR) (E.hVW.1 ((hop i).1 hR0)) hsg.1 hc0
    have hRi : R ∈ withoutOtherPieces V C i := by rw [e]; exact hR0
    have hQ := hIc2 Q ⟨R, hRi, hsg, hm⟩
    rw [untiltIdealNorm_gluedIdeal E hD i (hIi i) (hIc i) ⟨R, hRi, hsg.2.1⟩, untiltIdealNorm_gluedIdeal E hD i (hIi i) (hIc i) ⟨R0, hR0, hc0⟩]
    exact hQ

end
end BoundaryComponentGluing
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
