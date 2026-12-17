import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StableModelGoodNearStructure
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereGermAxioms
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Set
universe u
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K]

theorem dominates_self (R : Subalgebra Λ K) : Dominates R R := ⟨le_refl _, subset_refl _⟩

theorem subset_pullback {X : PointSpace Λ K} {J : IdealSheaf Λ K} {R : Subalgebra Λ K} (hR : R ∈ X) : J R ⊆ pullback X J R :=
  fun _ hf => Submodule.subset_span ⟨R, hR, dominates_self R, hf⟩

theorem isCosupportedIn_boundaryIdeal_of_pullback {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) {J : IdealSheaf Λ K} (h : IsCosupportedIn F.X J (pullback F.X F.π)) :
    IsCosupportedIn F.X J F.π :=
  fun R hR f hf => h R hR (subset_pullback hR hf)

theorem continuous_idealNorm {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) {J : IdealSheaf Λ K} (hJ : IsCoherentIdeal F.X J) (hc : IsCosupportedIn F.X J F.π) :
    @Continuous _ _ F.topology _ (idealNorm F.X J) := by
  unfold EquivariantBoundaryVariety.topology
  exact continuous_iInf_dom (i := ⟨J, hJ, hc⟩) continuous_induced_dom

theorem isOpenSubspace_self {X : PointSpace Λ K} (hX : IsNormalVariety X) : IsOpenSubspace X X := by
  refine ⟨subset_refl _, fun R hR => ?_⟩
  obtain ⟨⟨s, -, -, hch, hXs⟩, -⟩ := hX
  have hR' := hR
  rw [hXs] at hR'
  simp only [mem_iUnion] at hR'
  obtain ⟨A, hA, hRA⟩ := hR'
  exact ⟨A, hch A hA, hRA, by rw [hXs]; exact subset_biUnion_of_mem hA⟩

theorem idealNorm_pos (hM : ModelProperties Λ) [FaithfulSMul Λ K] (F : EquivariantBoundaryVariety Λ K 0) {J : IdealSheaf Λ K} (hJ : F.IsAdmissibleIdeal F.X J)
    (w : NormSphere F) : 0 < idealNorm F.X J w.1 :=
  hM.pos (hM.self F).1 (isOpenSubspace_self F.var) hJ.1 hJ.2.2 w.2.1

theorem compactSpace_normSphere (hL : SeminormSpaceCompactTubesClosed Λ) [FaithfulSMul Λ K] (F : EquivariantBoundaryVariety Λ K 0) : @CompactSpace (NormSphere F) (NormSphere.topology F) := by
  letI := F.topology
  exact isCompact_iff_compactSpace.mp (hL K 0 F).1

theorem normSphere_isHausdorff (hL : SeminormSpaceCompactTubesClosed Λ) [FaithfulSMul Λ K] (F : EquivariantBoundaryVariety Λ K 0) : @T2Space (NormSphere F) (NormSphere.topology F) := by
  have h1 : @R1Space (LocalSeminorm Λ K) F.topology := R1Space.iInf (fun _ => R1Space.induced _)
  letI := F.topology
  letI : TopologicalSpace (NormSphere F) := NormSphere.topology F
  have h2 : R1Space (NormSphere F) := R1Space.induced _
  have h3 : T0Space (NormSphere F) := by
    refine ⟨fun x y hxy => Subtype.ext ?_⟩
    exact (hL K 0 F).2.1 x.1 x.2 y.1 y.2 (hxy.map continuous_subtype_val)
  infer_instance

theorem continuous_logNorm (hM : ModelProperties Λ) [FaithfulSMul Λ K] (F : EquivariantBoundaryVariety Λ K 0) (a : RationalIdeal F) :
    @Continuous _ _ (NormSphere.topology F) _ (logNorm a) := by
  letI := F.topology
  letI : TopologicalSpace (NormSphere F) := NormSphere.topology F
  have hc : Continuous (fun w : NormSphere F => idealNorm F.X a.J w.1) :=
    (continuous_idealNorm F a.hJ.1 (isCosupportedIn_boundaryIdeal_of_pullback F a.hJ.2.2)).comp continuous_subtype_val
  unfold logNorm
  exact (hc.log (fun w => (idealNorm_pos hM F a.hJ w).ne')).div_const _

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereGermAxioms
