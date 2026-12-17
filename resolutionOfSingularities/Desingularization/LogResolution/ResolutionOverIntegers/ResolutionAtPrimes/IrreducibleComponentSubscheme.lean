import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition

theorem isIso_stalkMap_subschemeι_of_eq_ker {X : Scheme.{u}} (V : X.Opens) [QuasiCompact V.ι] (I : X.IdealSheafData)
    (hI : I = V.ι.ker) (y : I.subscheme) (hy : I.subschemeι y ∈ V) :
    IsIso (I.subschemeι.stalkMap y) := by
  subst hI
  let v : V.toScheme := ⟨V.ι.ker.subschemeι y, hy⟩
  have hv : V.ι.toImage v = y := by
    apply V.ι.imageι.isEmbedding.injective
    rw [← Scheme.Hom.comp_apply, V.ι.toImage_imageι]; rfl
  rw [← hv]
  have h2 : IsIso ((V.ι.toImage ≫ V.ι.imageι).stalkMap v) := by
    rw [Scheme.Hom.stalkMap_congr_hom _ _ V.ι.toImage_imageι]; infer_instance
  have hm0 : Mono ((V.ι.toImage ≫ V.ι.imageι).stalkMap v) := @IsIso.mono_of_iso _ _ _ _ _ h2
  have hm : Mono (V.ι.imageι.stalkMap (V.ι.toImage v)) :=
    @mono_of_mono_fac _ _ _ _ _ _ _ _ hm0 (Scheme.Hom.stalkMap_comp V.ι.toImage V.ι.imageι v).symm
  rw [ConcreteCategory.isIso_iff_bijective]
  exact ⟨ConcreteCategory.injective_of_mono_of_preservesPullback _,
    V.ι.imageι.stalkMap_surjective _⟩

section

variable (X : Scheme.{u}) [IsNoetherian X] (Z : Set X) (hZ : Z ∈ irreducibleComponents X)
include hZ

theorem isReduced_irreducibleComponent [IsReduced X] : IsReduced (X.irreducibleComponent Z hZ) := by
  let I := X.irreducibleComponentIdeal Z hZ
  let V := X.irreducibleComponentOpen Z
  have hI0 : X.irreducibleComponentIdeal Z hZ = V.ι.ker := Scheme.irreducibleComponentIdeal_def X Z hZ
  have hred : ∀ U : X.affineOpens, _root_.IsReduced (Γ(X, U) ⧸ I.ideal U) := by
    intro U
    have hI : I.ideal U = RingHom.ker (V.ι.app U).hom := by
      show (X.irreducibleComponentIdeal Z hZ).ideal U = _
      rw [hI0]
      exact Scheme.Hom.ker_apply V.ι U
    rw [hI]
    exact isReduced_of_injective _ (RingHom.kerLift_injective (V.ι.app U).hom)
  have : ∀ U, IsReduced (I.subschemeCover.openCover.X U) := fun (U : X.affineOpens) => by
    have := hred U
    show IsReduced (Spec (.of (Γ(X, U) ⧸ I.ideal U)))
    infer_instance
  exact IsReduced.of_openCover _ I.subschemeCover.openCover

theorem isIntegral_irreducibleComponent [IsReduced X] : IsIntegral (X.irreducibleComponent Z hZ) :=
  haveI := isReduced_irreducibleComponent X Z hZ
  isIntegral_of_irreducibleSpace_of_isReduced _

theorem range_irreducibleComponentι : Set.range (X.irreducibleComponentι Z hZ) = Z := by
  exact Scheme.IdealSheafData.range_subschemeι _

theorem irreducibleComponentOpen_subset : (X.irreducibleComponentOpen Z : Set X) ⊆ Z := by
  have h := closure_sUnion_irreducibleComponents_sdiff_singleton
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents Z hZ
  have h2 : (⋃₀ (irreducibleComponents X \ {Z}))ᶜ ⊆ closure (⋃₀ (irreducibleComponents X \ {Z}))ᶜ :=
    subset_closure
  rw [h] at h2; exact h2

theorem irreducibleComponentOpen_nonempty : (X.irreducibleComponentOpen Z : Set X).Nonempty := by
  have h := closure_sUnion_irreducibleComponents_sdiff_singleton
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents Z hZ
  rw [Set.nonempty_iff_ne_empty]
  intro he
  have h2 : closure ((X.irreducibleComponentOpen Z : Set X)) = Z := h
  rw [he, closure_empty] at h2
  exact hZ.1.nonempty.ne_empty h2.symm

theorem isIso_stalkMap_irreducibleComponentι (y : X.irreducibleComponent Z hZ)
    (hy : X.irreducibleComponentι Z hZ y ∈ X.irreducibleComponentOpen Z) :
    IsIso ((X.irreducibleComponentι Z hZ).stalkMap y) :=
  isIso_stalkMap_subschemeι_of_eq_ker _ _ (Scheme.irreducibleComponentIdeal_def X Z hZ) y hy

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition
