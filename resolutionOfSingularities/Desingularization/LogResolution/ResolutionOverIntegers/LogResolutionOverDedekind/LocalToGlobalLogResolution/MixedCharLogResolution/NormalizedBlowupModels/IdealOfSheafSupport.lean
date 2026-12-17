import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.StrictTransformProperties
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.IdealSheafSections.NoetherianIdealSheaf
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.IdealSheafSections.IdealSheafPullback
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.IdealSheafSections.PullbackOfDominates
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.IdealSheafSections.DominatedPointUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.IdealSheafSections.IntegrallyClosedStalk
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IdealSheafSupport
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

namespace LogResolutionPrincipalBoundary

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isSncAt_congr {π π' : IdealSheaf k K} {R : Subalgebra k K} (h : π R = π' R) (hs : IsSncAt π R) : IsSncAt π' R := by
  unfold IsSncAt at hs ⊢
  rw [← h]
  exact hs

theorem boundaryIdealWithDivisors_congr {π π' : IdealSheaf k K} {R : Subalgebra k K} (h : π R = π' R) {m : ℕ} (D : Fin m → Set (Subalgebra k K)) :
    Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D R = Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π' D R := by
  first
    | (unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors idealMul; rw [h])
    | (unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.mulI; rw [h])
    | (unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors; rw [h])
    | (simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors, h])

theorem isSncWithDivisors_congr {π π' : IdealSheaf k K} {R : Subalgebra k K} (h : π R = π' R) {m : ℕ} {D : Fin m → Set (Subalgebra k K)}
    (hs : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors π D R) : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors π' D R :=
  ⟨isSncAt_congr (boundaryIdealWithDivisors_congr h D) hs.1, hs.2⟩

theorem isPrincipalAt_congr {J J' : IdealSheaf k K} {R : Subalgebra k K} (h : J R = J' R) (hs : IsPrincipalAt J R) : IsPrincipalAt J' R := by
  unfold IsPrincipalAt at hs ⊢
  rw [← h]
  exact hs

theorem pullback_congr {W : PointSpace k K} {J J' : IdealSheaf k K} (h : ∀ R ∈ W, J R = J' R) : pullback W J = pullback W J' := by
  funext R'
  unfold pullback
  congr 1
  ext f
  constructor
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, h R hR ▸ hf⟩
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, (h R hR).symm ▸ hf⟩

theorem mem_piece_zero (G : TorusGrading k K 0) (x : K) : x ∈ G.pc 0 := by
  obtain ⟨a, ha, b, hb, -, rfl⟩ := G.frac x
  have hsup : (⨆ l, G.pc l) = G.pc 0 :=
    le_antisymm (iSup_le fun l => by rw [Subsingleton.elim l 0]) (le_iSup G.pc 0)
  rw [hsup] at ha hb
  have h2 := G.mul 0 (-0) a b⁻¹ ha (G.inv 0 b hb)
  rw [Subsingleton.elim (0 + -0 : Fin 0 → ℤ) 0] at h2
  rwa [div_eq_mul_inv]

theorem isHomogeneousIdeal_zero_of_isCoherentIdeal (G : TorusGrading k K 0) {V : PointSpace k K} {J : IdealSheaf k K} (h : IsCoherentIdeal V J) : G.IsHomogeneousIdeal V J := by
  intro A hA _ hAV
  obtain ⟨S, -, hS, -, e⟩ := h A hA hAV
  exact ⟨S, hS, fun f _ => ⟨0, mem_piece_zero G f⟩, e⟩

theorem exists_fin_injective_range_eq {α : Type*} {T : Set α} (hT : T.Finite) :
    ∃ (N : ℕ) (e : Fin N → α), Function.Injective e ∧ Set.range e = T := by
  classical
  refine ⟨hT.toFinset.card, fun j => ((hT.toFinset.equivFin).symm j).1, ?_, ?_⟩
  · intro a b hab
    exact (hT.toFinset.equivFin).symm.injective (Subtype.ext hab)
  · ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact hT.mem_toFinset.1 ((hT.toFinset.equivFin).symm j).2
    · intro hx
      refine ⟨hT.toFinset.equivFin ⟨x, hT.mem_toFinset.2 hx⟩, ?_⟩
      simp

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

theorem dominatedPointUnique : FunctionFieldModels.NormalizedBlowupModel.DominatedPointUnique k := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.NormalizedBlowupModel.dominatedPointUnique k
theorem pointIsLocal : FunctionFieldModels.NormalizedBlowupModel.PointIsLocal k := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.NormalizedBlowupModel.pointIsLocal k

theorem point_injective : ∀ x y : S, M.point x = M.point y → x = y := fun _ _ h => FunctionFieldModels.NormalizedBlowupModel.PullbackPrincipality.eq_of_point_eq M pointIsLocal dominatedPointUnique h

theorem one_mem_idealOfSheaf_iff_not_mem_support (I : S.IdealSheafData) (x : S) : (1 : K) ∈ M.idealOfSheaf I (M.point x) ↔ x ∉ I.support :=
  ⟨FunctionFieldModels.NormalizedBlowupModel.notMemSupportOfOneMem k K S M I x, fun h => FunctionFieldModels.NormalizedBlowupModel.PullbackPrincipality.one_mem_idealOfSheaf_of_not_mem_support M h⟩

theorem spanIn_idealOfSheaf (I : S.IdealSheafData) (x : S) : spanIn (M.point x) (M.idealOfSheaf I (M.point x)) = M.idealOfSheaf I (M.point x) := by
  rw [FunctionFieldModels.NormalizedBlowupModel.PullbackPrincipality.idealOfSheaf_point_eq_spanIn_germGenerators M (point_injective M)]
  exact FunctionFieldModels.NormalizedBlowupModel.PullbackPrincipality.spanIn_spanIn_of_le le_rfl _

theorem pullback_pointSpace_idealOfSheaf (I : S.IdealSheafData) (x : S) : pullback M.pointSpace (M.idealOfSheaf I) (M.point x) = M.idealOfSheaf I (M.point x) := by
  rw [FunctionFieldModels.NormalizedBlowupModel.PullbackPrincipality.pullback_eq_spanIn_of_dominates M dominatedPointUnique (pointIsLocal K S M x) (FunctionFieldModels.NormalizedBlowupModel.PullbackPrincipality.dominates_refl _), spanIn_idealOfSheaf]

theorem idealOfSheaf_mono {I I' : S.IdealSheafData} (h : I ≤ I') (R : Subalgebra k K) : M.idealOfSheaf I R ⊆ M.idealOfSheaf I' R := by
  rintro f ⟨x, hx, hf⟩
  refine ⟨x, hx, Submodule.span_mono ?_ hf⟩
  refine Set.iUnion_mono fun U => Set.iUnion_mono fun hU => Set.image_mono ?_
  exact h U

theorem idealOfSheaf_subset_radicalIn_of_support_subset {J P : S.IdealSheafData} (h : (J.support : Set S) ⊆ P.support) (x : S) :
    M.idealOfSheaf P (M.point x) ⊆ radicalIn (M.point x) (M.idealOfSheaf J (M.point x)) := by
  have h1 := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.isCosupportedInOfSupportSubset k K S M J P.support h (M.point x) ⟨x, rfl⟩
  refine subset_trans (idealOfSheaf_mono M ?_ _) h1
  exact Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.1 le_rfl

theorem support_subset_of_idealOfSheaf_subset_radicalIn {J P : S.IdealSheafData} (h : ∀ x, M.idealOfSheaf P (M.point x) ⊆ radicalIn (M.point x) (M.idealOfSheaf J (M.point x))) :
    (J.support : Set S) ⊆ P.support := by
  intro x hx
  by_contra hP
  obtain ⟨-, n, hn⟩ := h x ((one_mem_idealOfSheaf_iff_not_mem_support M P x).2 hP)
  rw [one_pow, spanIn_idealOfSheaf] at hn
  exact (one_mem_idealOfSheaf_iff_not_mem_support M J x).1 hn hx

theorem closure_closureOfPoint_diff_support (P : S.IdealSheafData) (O : Subalgebra k K) (h1 : (1 : K) ∈ M.idealOfSheaf P O) :
    closure (((closureOfPoint M O : Closeds S) : Set S) \ (P.support : Set S)) = closureOfPoint M O := by
  apply subset_antisymm
  · exact closure_minimal Set.sdiff_subset (closureOfPoint M O).2
  · refine closure_mono fun x hx => ⟨subset_closure hx, ?_⟩
    have hx' : M.point x = O := hx
    exact (one_mem_idealOfSheaf_iff_not_mem_support M P x).1 (hx' ▸ h1)

include M in
theorem natCast_eq_zero_of_natCast_field_eq_zero (n : ℕ) (h : (n : K) = 0) : (n : Γ(S, ⊤)) = 0 := by
  have hinj : Function.Injective (M.φ.comp (S.presheaf.germ ⊤ (genericPoint S) trivial).hom) :=
    M.bij.1.comp (germ_injective_of_isIntegral S (U := ⊤) (genericPoint S) trivial)
  apply hinj
  rw [map_natCast, map_zero, h]

theorem idealOfSheaf_point_subset (I : S.IdealSheafData) (x : S) : M.idealOfSheaf I (M.point x) ⊆ M.point x := by
  rw [FunctionFieldModels.NormalizedBlowupModel.PullbackPrincipality.idealOfSheaf_point_eq_spanIn_germGenerators M (point_injective M)]
  exact FunctionFieldModels.NormalizedBlowupModel.PullbackPrincipality.spanIn_subset_of_subset (FunctionFieldModels.NormalizedBlowupModel.PullbackPrincipality.germGenerators_subset_point M I x)

theorem isPrincipalAt_of_one_mem {I : S.IdealSheafData} {x : S} (h : (1 : K) ∈ M.idealOfSheaf I (M.point x)) :
    IsPrincipalAt (M.idealOfSheaf I) (M.point x) := by
  refine ⟨1, subset_antisymm ?_ ?_⟩
  · intro f hf
    have hfR : f ∈ M.point x := idealOfSheaf_point_subset M I x hf
    have e : f = (⟨f, hfR⟩ : M.point x) • (1 : K) := by
      rw [Subalgebra.smul_def, smul_eq_mul, mul_one]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [← spanIn_idealOfSheaf]
    exact Submodule.span_mono (Set.singleton_subset_iff.2 h)

theorem isIntegrallyClosed_point (hn : Desingularization.LogResolution.ExistenceOfResolution.IsNormalScheme S) (x : S) : IsIntegrallyClosed (M.point x) :=
  (FunctionFieldModels.NormalizedBlowupModel.NormalizationModel.isIntegrallyClosed_stalk_iff_point M x).1 (hn x).2

end

end LogResolutionPrincipalBoundary

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties
