import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.FibreDimension
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.SmoothDimension
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.spec_stalk_ringKrullDim_eq_height (R : CommRingCat.{u}) (y : Spec R) :
    ringKrullDim ((Spec R).presheaf.stalk y) = y.asIdeal.height := by
  have : y.asIdeal.IsPrime := y.isPrime
  let _ : Algebra R ((Spec R).presheaf.stalk y) := StructureSheaf.stalkAlgebra R y
  have : IsLocalization.AtPrime ((Spec R).presheaf.stalk y) y.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk R y
  exact IsLocalization.AtPrime.ringKrullDim_eq_height y.asIdeal ((Spec R).presheaf.stalk y)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.spec_stalk_ringKrullDim_le_add_of_standardSmooth {R S : CommRingCat.{u}} (φ : R ⟶ S) (n : ℕ) [IsNoetherianRing R]
    (hφ : RingHom.IsStandardSmoothOfRelativeDimension n φ.hom) (y : Spec S) :
    ringKrullDim ((Spec S).presheaf.stalk y) ≤ ringKrullDim ((Spec R).presheaf.stalk (Spec.map φ y)) + n := by
  classical
  let _ : Algebra R S := φ.hom.toAlgebra
  obtain ⟨ι, σ, _, _, P, hP⟩ := hφ.out
  let κ : Type := ((Set.range P.map)ᶜ : Set ι)
  have hκ : Nat.card κ = n := by
    rw [← hP]
    have h1 := Set.ncard_add_ncard_compl (Set.range P.map)
    rw [Set.ncard_range_of_injective P.map_inj] at h1
    change Nat.card (((Set.range P.map)ᶜ : Set ι)) = Nat.card ι - Nat.card σ
    rw [Nat.card_coe_set_eq]
    omega
  let ψ : MvPolynomial κ R →+* S := MvPolynomial.eval₂Hom φ.hom (fun k => P.val k.1)
  have hψC : ψ.comp MvPolynomial.C = φ.hom := MvPolynomial.eval₂Hom_comp_C _ _
  let _ : Algebra (MvPolynomial κ R) S := ψ.toAlgebra
  have : IsScalarTower R (MvPolynomial κ R) S := IsScalarTower.of_algebraMap_eq (fun r => by
    change φ.hom r = ψ (MvPolynomial.C r)
    rw [← hψC]; rfl)
  have hunr : Algebra.FormallyUnramified (MvPolynomial κ R) S := by
    constructor
    have hsurj := KaehlerDifferential.map_surjective R (MvPolynomial κ R) S
    have hzero : KaehlerDifferential.map R (MvPolynomial κ R) S S = 0 := by
      refine P.basisKaehler.ext (fun k => ?_)
      rw [P.basisKaehler_apply, KaehlerDifferential.map_D, LinearMap.zero_apply]
      have : P.val k = algebraMap (MvPolynomial κ R) S (MvPolynomial.X k) := by
        change P.val k = ψ (MvPolynomial.X k)
        simp [ψ]
      rw [this, Algebra.algebraMap_self, RingHom.id_apply, Derivation.map_algebraMap]
    refine ⟨fun a b => ?_⟩
    obtain ⟨a', rfl⟩ := hsurj a
    obtain ⟨b', rfl⟩ := hsurj b
    simp [hzero]
  have hft : Algebra.FiniteType R S := by
    have := Algebra.Presentation.finitePresentation_of_isFinite P.toPresentation
    infer_instance
  have hψft : ψ.FiniteType :=
    RingHom.FiniteType.of_comp_finiteType (f := MvPolynomial.C) (by rw [hψC]; exact hft)
  have i1 : FormallyUnramified (Spec.map (CommRingCat.ofHom ψ)) := by
    rw [HasRingHomProperty.Spec_iff (P := @FormallyUnramified)]; exact hunr
  have i2 : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom ψ)) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]; exact hψft
  have hφeq : Spec.map φ = Spec.map (CommRingCat.ofHom ψ) ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial κ R)) := by
    rw [← Spec.map_comp]
    congr 1
    ext1
    exact hψC.symm
  set z := Spec.map (CommRingCat.ofHom ψ) y
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.stalk_ringKrullDim_le_of_formallyUnramified (Spec.map (CommRingCat.ofHom ψ)) y
  have hz : (Spec.map φ y).asIdeal = z.asIdeal.comap MvPolynomial.C := by rw [hφeq]; rfl
  have : z.asIdeal.IsPrime := z.isPrime
  have : z.asIdeal.LiesOver (z.asIdeal.comap (MvPolynomial.C : R →+* MvPolynomial κ R)) := ⟨rfl⟩
  have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.height_le_add_card_of_liesOver (z.asIdeal.comap (MvPolynomial.C : R →+* MvPolynomial κ R)) z.asIdeal
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.spec_stalk_ringKrullDim_eq_height, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.spec_stalk_ringKrullDim_eq_height] at *
  rw [hz]
  refine h1.trans ?_
  rw [hκ] at h2
  exact_mod_cast h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.stalk_ringKrullDim_eq_of_openImmersion {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] (x : X) :
    ringKrullDim (X.presheaf.stalk x) = ringKrullDim (Y.presheaf.stalk (f x)) :=
  (ringKrullDim_eq_of_ringEquiv (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.stalk_ringKrullDim_le_add_of_smooth {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ) [SmoothOfRelativeDimension n f]
    [IsLocallyNoetherian Y] (x : X) :
    ringKrullDim (X.presheaf.stalk x) ≤ ringKrullDim (Y.presheaf.stalk (f x)) + n := by
  obtain ⟨U, hU, V, hV, hx, e, hstd⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := n) (f := f) x
  obtain ⟨x', rfl⟩ : x ∈ Set.range hV.fromSpec := by rw [hV.range_fromSpec]; exact hx
  have hsq : Spec.map (f.appLE U V e) ≫ hU.fromSpec = hV.fromSpec ≫ f :=
    IsAffineOpen.SpecMap_appLE_fromSpec f hU hV e
  have : IsNoetherianRing Γ(Y, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.spec_stalk_ringKrullDim_le_add_of_standardSmooth (f.appLE U V e) n hstd x'
  have hfx : f (hV.fromSpec x') = hU.fromSpec (Spec.map (f.appLE U V e) x') := by
    rw [← Scheme.Hom.comp_apply, ← hsq, Scheme.Hom.comp_apply]
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.stalk_ringKrullDim_eq_of_openImmersion hV.fromSpec x', hfx, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.stalk_ringKrullDim_eq_of_openImmersion hU.fromSpec]
  exact h

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.SmoothDimension
