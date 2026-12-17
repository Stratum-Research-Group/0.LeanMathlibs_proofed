import Desingularization.FunctorialResolution.FlatPullbackGenericPoints.MinimalPrimes
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology TensorProduct

universe u

namespace Desingularization.FunctorialResolution.FlatPullbackGenericPoints

variable {X X' : Scheme.{u}} (f : X' ⟶ X) {U : X.Opens} (hU : IsAffineOpen U) {ξ : X} (hξU : ξ ∈ U)
  {V : X'.Opens} (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U)

noncomputable def residueFieldHom :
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
lemma isReduced_fiber_chart [Flat f] (hred : IsReduced (f.fiber ξ)) :
    letI := (f.appLE U V hVU).hom.toAlgebra
    IsReduced ((hU.primeIdealOf ⟨ξ, hξU⟩).asIdeal.ResidueField ⊗[Γ(X, U)] Γ(X', V)) := by
  letI : Algebra Γ(X, U) Γ(X', V) := (f.appLE U V hVU).hom.toAlgebra
  letI : Algebra Γ(X, U) (X.residueField ξ) :=
    (X.presheaf.germ U ξ hξU ≫ X.residue ξ).hom.toAlgebra
  have e1 : Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) (X.residueField ξ))) ≫ hU.fromSpec =
      𝟙 (Spec (X.residueField ξ)) ≫ X.fromSpecResidueField ξ := by
    rw [Category.id_comp, Scheme.fromSpecResidueField, ← hU.fromSpecStalk_eq_fromSpecStalk hξU,
      IsAffineOpen.fromSpecStalk, ← Spec.map_comp_assoc]
    rfl
  have e2 : Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) Γ(X', V))) ≫ hU.fromSpec =
      hV.fromSpec ≫ f := hU.SpecMap_appLE_fromSpec f hV hVU
  have sq : IsPullback (pullback.snd f (X.fromSpecResidueField ξ))
      (pullback.fst f (X.fromSpecResidueField ξ)) (X.fromSpecResidueField ξ) f :=
    (IsPullback.of_hasPullback _ _).flip
  haveI : IsReduced (pullback f (X.fromSpecResidueField ξ)) := hred
  have hS : IsReduced (Spec (.of (X.residueField ξ ⊗[Γ(X, U)] Γ(X', V)))) :=
    isReduced_of_isOpenImmersion
      (tensorChart sq Γ(X, U) (X.residueField ξ) Γ(X', V) hU.fromSpec (𝟙 _) hV.fromSpec e1 e2)
  haveI : _root_.IsReduced (X.residueField ξ ⊗[Γ(X, U)] Γ(X', V)) :=
    (affine_isReduced_iff _).mp hS
  have hbij : Function.Bijective (residueFieldHom hU hξU) :=
    (IsLocalRing.ResidueField.mapEquiv _).bijective
  let e := Algebra.TensorProduct.congr (AlgEquiv.ofBijective (residueFieldHom hU hξU) hbij)
    (AlgEquiv.refl : Γ(X', V) ≃ₐ[Γ(X, U)] Γ(X', V))
  exact isReduced_of_injective e.toRingEquiv.toRingHom e.injective

end Desingularization.FunctorialResolution.FlatPullbackGenericPoints
