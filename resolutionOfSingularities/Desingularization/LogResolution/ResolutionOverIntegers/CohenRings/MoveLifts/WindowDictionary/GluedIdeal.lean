import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ComponentSetting
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BoundaryComponentGluing

universe u

namespace BoundaryComponentGluing

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {tt : Fin mt → k}
variable {j n : ℕ} {F : EquivariantBoundaryVariety k K j} {V : PointSpace k K} {C : Fin n → PointSpace k K}

theorem pullback_boundaryIdeal_subset (hV : VarietyProperties k) (R : Subalgebra k K) : pullback F.X F.π R ⊆ R := by
  apply spanIn_subset
  rintro f ⟨R0, hR0, hd, hf⟩
  exact hd.1 (apply_subset_of_isCoherentIdeal (W' := F.X) ⟨subset_rfl, fun R hR => hV.pt F.var hR⟩ F.idl hR0 hf)

theorem gluedIdeal_apply_eq_of_mem (hD : IsBoundaryComponentDecomposition F V C) {J : Fin n → IdealSheaf k K} (i : Fin n) (hJ : IsCoherentIdeal (withoutOtherPieces V C i) (J i))
    (hJc : IsCosupportedIn (withoutOtherPieces V C i) (J i) (pullback F.X F.π)) {R : Subalgebra k K} (hR : R ∈ withoutOtherPieces V C i) :
    gluedIdeal C J R = J i R := by
  have ho : IsOpenSubspace (withoutOtherPieces V C i) (withoutOtherPieces V C i) := isOpenSubspace_self (hD.2.2.2 i).1
  by_cases hRC : R ∈ C i
  · ext f
    refine ⟨fun h => h.2 i hRC, fun hf => ⟨apply_subset_of_isCoherentIdeal ho hJ hR hf, fun i' hi' => ?_⟩⟩
    by_cases e : i' = i
    · subst e; exact hf
    · exact absurd hi' (hR.2 i' e)
  · have hnC : ∀ i', R ∉ C i' := fun i' hi' => by
      by_cases e : i' = i
      · subst e; exact hRC hi'
      · exact hR.2 i' e hi'
    have h1 : (1 : K) ∈ pullback F.X F.π R := by
      by_contra h
      obtain ⟨i', hi'⟩ := hD.2.1 R ⟨hR.1, h⟩
      exact hnC i' hi'
    rw [eq_top_of_isCosupportedIn_of_one_mem ho hJ hJc hR h1]
    ext f
    exact ⟨fun h => h.1, fun h => ⟨h, fun i' hi' => absurd hi' (hnC i')⟩⟩

theorem isEmpty_of_forall_notMem_withoutOtherPieces (hD : IsBoundaryComponentDecomposition F V C) {R : Subalgebra k K} (hR : R ∈ V) (h : ∀ i, R ∉ withoutOtherPieces V C i) :
    IsEmpty (Fin n) := by
  refine ⟨fun i => ?_⟩
  by_cases hc : ∃ i', R ∈ C i'
  · obtain ⟨i', hi'⟩ := hc
    exact h i' (mem_withoutOtherPieces_of_mem hD hR hi')
  · exact h i ⟨hR, fun i' _ hi' => hc ⟨i', hi'⟩⟩

theorem gluedIdeal_of_isEmpty (he : IsEmpty (Fin n)) (J : Fin n → IdealSheaf k K) (R : Subalgebra k K) :
    gluedIdeal C J R = (R : Set K) := by
  ext f
  exact ⟨fun h => h.1, fun h => ⟨h, fun i => isEmptyElim i⟩⟩

variable {W : PointSpace k K} {om : UntiltPointRel Vp k K tt} {T : IdealSheaf k K}

theorem isCoherentIdeal_gluedIdeal (E : ComponentSetting F om W V T) (hD : IsBoundaryComponentDecomposition F V C) {J : Fin n → IdealSheaf k K}
    (hJ : ∀ i, IsCoherentIdeal (withoutOtherPieces V C i) (J i)) (hJc : ∀ i, IsCosupportedIn (withoutOtherPieces V C i) (J i) (pullback F.X F.π)) :
    IsCoherentIdeal V (gluedIdeal C J) := by
  apply E.hI.loc
  intro R hR
  by_cases h : ∃ i, R ∈ withoutOtherPieces V C i
  · obtain ⟨i, hi⟩ := h
    obtain ⟨A, hA, hRA, hsub⟩ := (hD.2.2.2 i).1.2 R hi
    obtain ⟨S, -, hSA, hne, hJS⟩ := hJ i A hA hsub
    exact ⟨A, S, hA, hRA, ⟨hSA, fun R' hR' => (gluedIdeal_apply_eq_of_mem hD i (hJ i) (hJc i) (hsub hR')).trans (hJS R' hR')⟩, hne⟩
  · push Not at h
    have he := isEmpty_of_forall_notMem_withoutOtherPieces hD hR h
    obtain ⟨A, hA, hRA, hsub⟩ := E.hVW.2 R hR
    refine ⟨A, {1}, hA, hRA, ⟨Set.singleton_subset_iff.mpr A.one_mem, fun R' _ => ?_⟩, ⟨1, rfl, one_ne_zero⟩⟩
    rw [gluedIdeal_of_isEmpty he, spanIn_one]

theorem isHomogeneousIdeal_gluedIdeal (E : ComponentSetting F om W V T) (hD : IsBoundaryComponentDecomposition F V C) (hinv : F.G.IsCoveredByHomogeneousCharts V) {J : Fin n → IdealSheaf k K}
    (hJ : ∀ i, IsCoherentIdeal (withoutOtherPieces V C i) (J i)) (hJc : ∀ i, IsCosupportedIn (withoutOtherPieces V C i) (J i) (pullback F.X F.π))
    (hJi : ∀ i, F.G.IsHomogeneousIdeal (withoutOtherPieces V C i) (J i)) : F.G.IsHomogeneousIdeal V (gluedIdeal C J) := by
  apply E.hI.inv_loc
  intro R hR
  by_cases h : ∃ i, R ∈ withoutOtherPieces V C i
  · obtain ⟨i, hi⟩ := h
    obtain ⟨A, hA, hAi, hRA, hsub⟩ := (hD.2.2.2 i).2.1 R hi
    obtain ⟨S, hSA, hSh, hJS⟩ := hJi i A hA hAi hsub
    exact ⟨A, S, hA, hAi, hRA, ⟨hSA, fun R' hR' => (gluedIdeal_apply_eq_of_mem hD i (hJ i) (hJc i) (hsub hR')).trans (hJS R' hR')⟩,
      hSh⟩
  · push Not at h
    have he := isEmpty_of_forall_notMem_withoutOtherPieces hD hR h
    obtain ⟨A, hA, hAi, hRA, hsub⟩ := hinv R hR
    refine ⟨A, {1}, hA, hAi, hRA, ⟨Set.singleton_subset_iff.mpr A.one_mem, fun R' _ => ?_⟩, ?_⟩
    · rw [gluedIdeal_of_isEmpty he, spanIn_one]
    · intro f hf
      rw [Set.mem_singleton_iff.mp hf]
      exact ⟨0, F.G.one⟩

theorem isCosupportedIn_gluedIdeal (E : ComponentSetting F om W V T) (hD : IsBoundaryComponentDecomposition F V C) {J : Fin n → IdealSheaf k K}
    (hJ : ∀ i, IsCoherentIdeal (withoutOtherPieces V C i) (J i)) (hJc : ∀ i, IsCosupportedIn (withoutOtherPieces V C i) (J i) (pullback F.X F.π)) :
    IsCosupportedIn V (gluedIdeal C J) (pullback F.X F.π) := by
  intro R hR
  by_cases h : ∃ i, R ∈ withoutOtherPieces V C i
  · obtain ⟨i, hi⟩ := h
    rw [gluedIdeal_apply_eq_of_mem hD i (hJ i) (hJc i) hi]
    exact hJc i R hi
  · push Not at h
    have he := isEmpty_of_forall_notMem_withoutOtherPieces hD hR h
    rw [gluedIdeal_of_isEmpty he]
    intro f hf
    have hfR := pullback_boundaryIdeal_subset E.hV R hf
    exact ⟨hfR, 1, by rw [pow_one]; exact Submodule.subset_span hfR⟩

theorem untiltIdealNorm_congr {W' : PointSpace k K} {I J : IdealSheaf k K} (h : ∀ R ∈ W', I R = J R) (P : UntiltPoint Vp k K tt) :
    untiltIdealNorm W' I P = untiltIdealNorm W' J P := by
  unfold untiltIdealNorm
  congr 1
  ext t
  constructor
  · rintro ⟨R, hR, hc, f, hf, rfl⟩
    exact ⟨R, hR, hc, f, (h R hR) ▸ hf, rfl⟩
  · rintro ⟨R, hR, hc, f, hf, rfl⟩
    exact ⟨R, hR, hc, f, (h R hR).symm ▸ hf, rfl⟩

theorem untiltIdealNorm_gluedIdeal (E : ComponentSetting F om W V T) (hD : IsBoundaryComponentDecomposition F V C) {J : Fin n → IdealSheaf k K} (i : Fin n)
    (hJ : IsCoherentIdeal (withoutOtherPieces V C i) (J i)) (hJc : IsCosupportedIn (withoutOtherPieces V C i) (J i) (pullback F.X F.π)) {P : UntiltPoint Vp k K tt}
    (hc : ∃ R ∈ withoutOtherPieces V C i, IsCenter P R) : untiltIdealNorm V (gluedIdeal C J) P = untiltIdealNorm (withoutOtherPieces V C i) (J i) P := by
  rw [← untiltIdealNorm_eq_of_subset E.hC E.hP E.isNormalVariety (hD.2.2.2 i).1.1 E.hVW.1 hc]
  exact untiltIdealNorm_congr (fun R hR => gluedIdeal_apply_eq_of_mem hD i hJ hJc hR) P

theorem isMonomialRadiusStable_gluedIdeal (E : ComponentSetting F om W V T) (hD : IsBoundaryComponentDecomposition F V C) (hinv : F.G.IsCoveredByHomogeneousCharts V) {J : Fin n → IdealSheaf k K}
    (hJs : ∀ i, IsMonomialRadiusStable F om (withoutOtherPieces V C i) T (withoutOtherPieces V C i) (J i)) : IsMonomialRadiusStable F om V T V (gluedIdeal C J) := by
  have hJ : ∀ i, IsCoherentIdeal (withoutOtherPieces V C i) (J i) := fun i => (hJs i).1
  have hJc : ∀ i, IsCosupportedIn (withoutOtherPieces V C i) (J i) (pullback F.X F.π) := fun i => (hJs i).2.2.1
  refine ⟨isCoherentIdeal_gluedIdeal E hD hJ hJc, isHomogeneousIdeal_gluedIdeal E hD hinv hJ hJc (fun i => (hJs i).2.1), isCosupportedIn_gluedIdeal E hD hJ hJc,
    fun P hPt Q hmv => ?_⟩
  obtain ⟨i, hPi⟩ := exists_mem_boundaryPoints_withoutOtherPieces E.hC E.hP E.hM hD E.hW E.hVW.1 hPt
  have hmv' := isMonomialRadiusMove_restrict_of_isOpenSubspace E (hD.2.2.2 i).1 hPi hmv
  have hQi : Q ∈ boundaryPoints (Vp := Vp) (t := tt) F (withoutOtherPieces V C i) := hmv'.2
  rw [untiltIdealNorm_gluedIdeal E hD i (hJ i) (hJc i) hQi.1.2.2.1, untiltIdealNorm_gluedIdeal E hD i (hJ i) (hJc i) hPi.1.2.2.1]
  exact (hJs i).2.2.2 P hPi Q hmv'

end
end BoundaryComponentGluing
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
