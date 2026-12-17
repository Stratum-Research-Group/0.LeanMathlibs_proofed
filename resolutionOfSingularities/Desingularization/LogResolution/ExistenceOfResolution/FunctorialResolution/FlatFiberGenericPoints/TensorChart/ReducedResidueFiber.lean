import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.Basic
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.MinimalPrimesOfFiber
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.ReducedResidueFiber
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology TensorProduct

universe u

section

variable {X X' : Scheme.{u}} (f : X' ⟶ X) {U : X.Opens} (hU : IsAffineOpen U) {ξ : X} (hξU : ξ ∈ U)
  {V : X'.Opens} (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.residueFieldAlgHom :
    letI : Algebra Γ(X, U) (X.residueField ξ) := (X.presheaf.germ U ξ hξU ≫ X.residue ξ).hom.toAlgebra
    (hU.primeIdealOf ⟨ξ, hξU⟩).asIdeal.ResidueField →ₐ[Γ(X, U)] X.residueField ξ :=
  letI : Algebra Γ(X, U) (X.residueField ξ) := (X.presheaf.germ U ξ hξU ≫ X.residue ξ).hom.toAlgebra
  letI := X.presheaf.algebra_section_stalk ⟨ξ, hξU⟩
  haveI := hU.isLocalization_stalk ⟨ξ, hξU⟩
  let p := (hU.primeIdealOf ⟨ξ, hξU⟩).asIdeal
  let eL : Localization.AtPrime p ≃ₐ[Γ(X, U)] X.presheaf.stalk ξ :=
    IsLocalization.algEquiv p.primeCompl _ _
  { toRingHom := (IsLocalRing.ResidueField.mapEquiv eL.toRingEquiv).toRingHom
    commutes' := fun c => by
      show IsLocalRing.ResidueField.mapEquiv eL.toRingEquiv (algebraMap Γ(X, U) p.ResidueField c) =
        IsLocalRing.residue _ (X.presheaf.germ U ξ hξU c)
      rw [IsScalarTower.algebraMap_apply Γ(X, U) (Localization.AtPrime p) p.ResidueField c,
        IsLocalRing.ResidueField.algebraMap_eq]
      erw [IsLocalRing.ResidueField.map_residue]
      congr 1
      exact eL.commutes c }

include hV hVU in
lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.isReduced_residueField_tensor_of_fiber [Flat f] (hred : IsReduced (f.fiber ξ)) :
    letI := (f.appLE U V hVU).hom.toAlgebra
    IsReduced ((hU.primeIdealOf ⟨ξ, hξU⟩).asIdeal.ResidueField ⊗[Γ(X, U)] Γ(X', V)) := by
  have hfl : (f.appLE U V hVU).hom.Flat := HasRingHomProperty.appLE @Flat f ‹_› ⟨U, hU⟩ ⟨V, hV⟩ hVU
  let _ : Algebra Γ(X, U) Γ(X', V) := (f.appLE U V hVU).hom.toAlgebra
  have : Module.Flat Γ(X, U) Γ(X', V) := hfl
  letI : Algebra Γ(X, U) (X.residueField ξ) := (X.presheaf.germ U ξ hξU ≫ X.residue ξ).hom.toAlgebra
  have : IsReduced (pullback f (X.fromSpecResidueField ξ)) := hred
  have sqF : IsPullback (pullback.fst f (X.fromSpecResidueField ξ)) (pullback.snd f (X.fromSpecResidueField ξ)) f
      (X.fromSpecResidueField ξ) := IsPullback.of_hasPullback _ _
  have e1 : Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) Γ(X', V))) ≫ hU.fromSpec = hV.fromSpec ≫ f :=
    IsAffineOpen.SpecMap_appLE_fromSpec f hU hV hVU
  have e2 : Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) (X.residueField ξ))) ≫ hU.fromSpec =
      𝟙 (Spec (.of (X.residueField ξ))) ≫ X.fromSpecResidueField ξ := by
    rw [Category.id_comp, Scheme.fromSpecResidueField, ← hU.fromSpecStalk_eq_fromSpecStalk hξU]
    show Spec.map (X.presheaf.germ U ξ hξU ≫ X.residue ξ) ≫ hU.fromSpec =
      Spec.map (X.residue ξ) ≫ Spec.map (X.presheaf.germ U ξ hξU) ≫ hU.fromSpec
    rw [Spec.map_comp_assoc]
  have : IsReduced (Spec (.of (Γ(X', V) ⊗[Γ(X, U)] X.residueField ξ))) :=
    isReduced_of_isOpenImmersion (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.tensorChart sqF Γ(X, U) Γ(X', V) (X.residueField ξ) hU.fromSpec hV.fromSpec
      (𝟙 _) e1 e2)
  have hR : _root_.IsReduced (Γ(X', V) ⊗[Γ(X, U)] X.residueField ξ) :=
    isReduced_of_injective (Scheme.ΓSpecIso (.of (Γ(X', V) ⊗[Γ(X, U)] X.residueField ξ))).inv.hom
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv).1
  let h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.residueFieldAlgHom hU hξU
  let m := Algebra.TensorProduct.map h (AlgHom.id Γ(X, U) Γ(X', V))
  have hm : ∀ z, m z = LinearMap.rTensor Γ(X', V) h.toLinearMap z := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hinj : Function.Injective m := by
    have := Module.Flat.rTensor_preserves_injective_linearMap (M := Γ(X', V)) h.toLinearMap
      h.toRingHom.injective
    intro z w hzw
    exact this (by rw [← hm, ← hm]; exact hzw)
  let ψ := ((Algebra.TensorProduct.comm Γ(X, U) (X.residueField ξ) Γ(X', V)).toAlgHom.comp m).toRingHom
  exact isReduced_of_injective ψ (fun z w hzw =>
    hinj ((Algebra.TensorProduct.comm Γ(X, U) (X.residueField ξ) Γ(X', V)).injective hzw))

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.ReducedResidueFiber
