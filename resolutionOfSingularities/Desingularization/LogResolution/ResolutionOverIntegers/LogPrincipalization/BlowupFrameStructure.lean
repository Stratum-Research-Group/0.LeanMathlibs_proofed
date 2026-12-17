import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalizedBlowupFrame
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.BlowupFrames
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem isStrictNormalCrossingsPrincipal_congr {π π' : IdealSheaf k K} {R : Subalgebra k K} (h : π R = π' R) (hs : IsStrictNormalCrossingsPrincipal π R) : IsStrictNormalCrossingsPrincipal π' R := by
  unfold IsStrictNormalCrossingsPrincipal IsSncAt at *
  rw [← h]; exact hs

theorem exists_isOpen_blowupFrame_subset (hI : IdealSheafProperties k) (hV : VarietyProperties k) (hM : ModelProperties k) (hP : ValuativePointProperties k) (F : EquivariantBoundaryVariety k K 0)
    {U : Set (LocalSeminorm k K)} (hU : @IsOpen _ F.topology U) {w0 : LocalSeminorm k K} (hw0 : w0 ∈ U)
    (hc0 : ∃ R ∈ normalizedBlowup F.X F.π, w0.IsCentredAt R) :
    ∃ U' : Set (LocalSeminorm k K), @IsOpen _ (normalizedBlowupBoundaryFrame hI hM F).topology U' ∧ w0 ∈ U' ∧
      ∀ w ∈ U', (∃ R ∈ normalizedBlowup F.X F.π, w.IsCentredAt R) → w ∈ U := by
  classical
  have hn : U ∈ @nhds _ F.topology w0 := @IsOpen.mem_nhds _ F.topology _ _ hU hw0
  have e : @nhds _ F.topology w0 = ⨅ J : {J : IdealSheaf k K // IsCoherentIdeal F.X J ∧ IsCosupportedIn F.X J F.π},
      Filter.comap (idealNorm F.X J.1) (nhds (idealNorm F.X J.1 w0)) := by
    show @nhds _ (⨅ J : {J : IdealSheaf k K // IsCoherentIdeal F.X J ∧ IsCosupportedIn F.X J F.π},
      TopologicalSpace.induced (idealNorm F.X J.1) inferInstance) w0 = _
    rw [nhds_iInf]
    congr 1
    funext J
    exact nhds_induced _ _
  rw [e, Filter.mem_iInf] at hn
  obtain ⟨s, hs, Vs, hVs, hU_eq⟩ := hn
  have key : ∀ i : s, ∃ t : Set ℝ, IsOpen t ∧ idealNorm F.X i.1.1 w0 ∈ t ∧ idealNorm F.X i.1.1 ⁻¹' t ⊆ Vs i := by
    intro i
    obtain ⟨t, ht, hsub⟩ := Filter.mem_comap.1 (hVs i)
    obtain ⟨t', ht't, ho, hm⟩ := mem_nhds_iff.1 ht
    exact ⟨t', ho, hm, fun x hx => hsub (ht't hx)⟩
  choose t ho hm hsub using key
  have hnorm : ∀ (i : s) (w : LocalSeminorm k K), (∃ R ∈ normalizedBlowup F.X F.π, w.IsCentredAt R) →
      idealNorm (normalizedBlowup F.X F.π) (pullback F.X i.1.1) w = idealNorm F.X i.1.1 w := fun i w hc =>
    hP.norm_pull F.var (normalizedBlowup_isNormalVariety_and_isModification hM F).1 (normalizedBlowup_isNormalVariety_and_isModification hM F).2.2.1.1 i.1.2.1 hc
  have hmem : ∀ i : s, IsCoherentIdeal (normalizedBlowup F.X F.π) (pullback F.X i.1.1) ∧
      IsCosupportedIn (normalizedBlowup F.X F.π) (pullback F.X i.1.1) (pullback F.X F.π) := fun i =>
    have h := hI.pull_idl F.var (CoherentIdeal.isOpenSubspace_self hV (normalizedBlowup_isNormalVariety_and_isModification hM F).1) (normalizedBlowup_isNormalVariety_and_isModification hM F).2.2.1.1 i.1.2.1
    ⟨h.1, h.2.1 F.π i.1.2.2⟩
  refine ⟨⋂ i : s, idealNorm (normalizedBlowup F.X F.π) (pullback F.X i.1.1) ⁻¹' t i, ?_, ?_, ?_⟩
  · have : Finite s := hs.to_subtype
    refine @isOpen_iInter_of_finite _ _ (normalizedBlowupBoundaryFrame hI hM F).topology _ _ fun i => ?_
    have hle : (normalizedBlowupBoundaryFrame hI hM F).topology ≤
        TopologicalSpace.induced (idealNorm (normalizedBlowup F.X F.π) (pullback F.X i.1.1)) inferInstance :=
      iInf_le (fun J : {J : IdealSheaf k K // IsCoherentIdeal (normalizedBlowupBoundaryFrame hI hM F).X J ∧
        IsCosupportedIn (normalizedBlowupBoundaryFrame hI hM F).X J (normalizedBlowupBoundaryFrame hI hM F).π} =>
          TopologicalSpace.induced (idealNorm (normalizedBlowupBoundaryFrame hI hM F).X J.1) inferInstance) ⟨_, hmem i⟩
    exact TopologicalSpace.le_def.1 hle _ (isOpen_induced (ho i))
  · refine Set.mem_iInter.2 fun i => ?_
    show idealNorm _ _ w0 ∈ t i
    rw [hnorm i w0 hc0]; exact hm i
  · intro w hw hc
    rw [hU_eq]
    refine Set.mem_iInter.2 fun i => hsub i ?_
    show idealNorm F.X _ w ∈ t i
    rw [← hnorm i w hc]; exact Set.mem_iInter.1 hw i

theorem exists_sncModelStructure_openSubset_eq (hB : ChartAxioms k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hN2 : NormalizedBlowupCalculus k) (hM : ModelProperties k)
    (F : EquivariantBoundaryVariety k K 0) (σ : SncModelStructure F) : ∃ σ' : SncModelStructure (normalizedBlowupBoundaryFrame hI hM F), σ'.V = σ.V := by
  obtain ⟨J, hJ, hW⟩ := σ.model
  have mv := hM.var σ.model
  have hWv : IsNormalVariety σ.W := mv.1
  have hπW : IsCoherentIdeal σ.W (pullback F.X F.π) := mv.2.2.2.1.1
  have hVv : IsNormalVariety σ.V := hV.openVar K σ.V σ.W hWv σ.op σ.ne
  have hπV : IsCoherentIdeal σ.V (pullback F.X F.π) := fun A hA hAV => hπW A hA (hAV.trans σ.op.1)
  have nv := hN.var hVv hπV
  have hVeq : normalizedBlowup σ.V (pullback F.X F.π) = σ.V := by
    refine hV.eq_of_over nv.1 hVv nv.2.1.1 ?_
    intro R hR
    exact ⟨R, (hN.of_princ hVv hπV hR).2 (σ.snc R hR).2, le_rfl, fun _ h => h⟩
  have hop : IsOpenSubspace σ.V (normalizedBlowup σ.W (pullback F.X F.π)) := by
    have := (hN.res hWv hπW σ.op).2
    rwa [hVeq] at this
  have hm1 := hN2.mul F.var F.idl hJ.1
  have hm2 := hN2.mul F.var hJ.1 F.idl
  have hW' : normalizedBlowup (normalizedBlowup F.X F.π) (pullback F.X J) = normalizedBlowup σ.W (pullback F.X F.π) := by
    rw [← hm1.1, hm1.2, hm2.1, hW]
  have hpt : ∀ R ∈ σ.V, IsChartPoint R := fun R hR => by
    obtain ⟨A, hA, hRA, -⟩ := hV.pt hWv (σ.op.1 hR)
    exact ⟨A, hA, hRA⟩
  have hoverX : LiesOver σ.V F.X := fun R hR => mv.2.2.1.1 R (σ.op.1 hR)
  have hover' : LiesOver σ.V (normalizedBlowup F.X F.π) :=
    (hN2.over_iff F.var F.idl hpt hoverX).1 (fun R hR => (σ.snc R hR).2)
  have hq : F.IsAdmissibleIdeal (normalizedBlowup F.X F.π) (pullback F.X J) :=
    hM.pullbackIdealQuasiCoherent K 0 F _ _ J (isBlowupModel_normalizedBlowup hM F) (CoherentIdeal.isOpenSubspace_self hV (normalizedBlowup_isNormalVariety_and_isModification hM F).1) hJ
  refine ⟨SncModelStructure.mk (normalizedBlowup (normalizedBlowup F.X F.π) (pullback F.X J)) σ.V ⟨pullback F.X J, (isAdmissibleIdeal_blowupFrame_iff hI hM F _).2 hq, rfl⟩
    (hW' ▸ hop) σ.ne σ.inv (fun R hR => ?_), rfl⟩
  have e : pullback (normalizedBlowup F.X F.π) (pullback F.X F.π) R = pullback F.X F.π R :=
    hI.pull_pull F.var (normalizedBlowup_isNormalVariety_and_isModification hM F).1 (normalizedBlowup_isNormalVariety_and_isModification hM F).2.2.1.1 (hB.pt (hpt R hR)).1 (hover' R hR)
  show IsStrictNormalCrossingsPrincipal (pullback (normalizedBlowup F.X F.π) (pullback F.X F.π)) R
  exact isStrictNormalCrossingsPrincipal_congr e.symm (σ.snc R hR)

theorem hasStructureNearEveryPoint_blowupFrame (hB : ChartAxioms k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hN2 : NormalizedBlowupCalculus k) (hP : ValuativePointProperties k)
    (hM : ModelProperties k) (F : EquivariantBoundaryVariety k K 0) (h : HasStructureNearEveryPoint F) : HasStructureNearEveryPoint (normalizedBlowupBoundaryFrame hI hM F) := by
  intro w hw
  obtain ⟨σ, -, U, hUo, hwU, hUL⟩ := h w (normSphere_blowupFrame_subset hI hM F hP hw)
  obtain ⟨σ', hσ'⟩ := exists_sncModelStructure_openSubset_eq hB hV hI hN hN2 hM F σ
  obtain ⟨U', hU'o, hwU', hU'U⟩ := exists_isOpen_blowupFrame_subset hI hV hM hP F hUo (hwU (Set.mem_singleton w)) hw.1.2.2
  refine ⟨σ', Set.singleton_subset_iff.2 hw, U', hU'o, Set.singleton_subset_iff.2 hwU', ?_⟩
  rintro x ⟨hxU', hxL⟩
  rw [hσ', tube_normalizedBlowupBoundaryFrame]
  exact hUL ⟨hU'U x hxU' hxL.1.2.2, normSphere_blowupFrame_subset hI hM F hP hxL⟩

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.BlowupFrames
