import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.BirationalModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StalkRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.ProperBirationalModels
open AlgebraicGeometry CategoryTheory TopologicalSpace Topology

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.isIntegral_of_isIso_over_dense_open {Y Z : Scheme.{u}} [IsReduced Y] [IsIntegral Z] (g : Y ⟶ Z) (U : Z.Opens)
    (hU : Dense (U : Set Z)) (hi : IsIso (g ∣_ U)) (hpre : Dense ((g ⁻¹ᵁ U : Y.Opens) : Set Y)) :
    IsIntegral Y := by
  obtain ⟨z, hz⟩ := hU.nonempty
  obtain ⟨y, hy⟩ := (g ∣_ U).surjective ⟨z, hz⟩
  have : Nonempty (g ⁻¹ᵁ U).toScheme := ⟨y⟩
  have : Nonempty U.toScheme := ⟨⟨z, hz⟩⟩
  have : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  have : IsIntegral (g ⁻¹ᵁ U).toScheme := isIntegral_of_isOpenImmersion ((g ∣_ U) ≫ U.ι)
  have h1 : IsIrreducible (((g ⁻¹ᵁ U).ι.base) '' Set.univ) :=
    (IrreducibleSpace.isIrreducible_univ _).image _ (g ⁻¹ᵁ U).ι.base.hom.continuous.continuousOn
  have h2 : ((g ⁻¹ᵁ U).ι.base) '' Set.univ = ((g ⁻¹ᵁ U : Y.Opens) : Set Y) := by
    rw [Set.image_univ, Scheme.Opens.range_ι]
  rw [h2] at h1
  have h3 : IsIrreducible (Set.univ : Set Y) := by
    have := h1.closure
    rwa [hpre.closure_eq] at this
  have : IrreducibleSpace Y := (irreducibleSpace_def Y).mpr h3
  exact isIntegral_of_irreducibleSpace_of_isReduced Y

end

section

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] (R : CommRingCat.{u}) [IsDomain R]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.functionFieldEquivOfFractions (e : R →+* K) (he : Function.Injective e) (hfr : ∀ x : K, ∃ a b : R, x = e a / e b) :
    (Spec R).functionField ≃+* K := by
  letI : Algebra R K := e.toAlgebra
  have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).2 he
  have : IsFractionRing R K := IsFractionRing.of_field R K hfr
  exact (IsLocalization.algEquiv (nonZeroDivisors R) (Spec R).functionField K).toRingEquiv

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.functionFieldEquivOfFractions_germ (e : R →+* K) (he : Function.Injective e) (hfr : ∀ x : K, ∃ a b : R, x = e a / e b) (a : R) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.functionFieldEquivOfFractions R e he hfr ((Spec R).presheaf.germ ⊤ (genericPoint (Spec R)) trivial ((Scheme.ΓSpecIso R).inv a)) =
      e a := by
  letI : Algebra R K := e.toAlgebra
  have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).2 he
  have : IsFractionRing R K := IsFractionRing.of_field R K hfr
  show (IsLocalization.algEquiv (nonZeroDivisors R) (Spec R).functionField K) (algebraMap R _ a) = algebraMap R K a
  exact AlgEquiv.commutes _ a

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.specDomainModel (s0 : Spec R ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType s0] [IsSeparated s0]
    (e : R →+* K) (he : Function.Injective e) (hfr : ∀ x : K, ∃ a b : R, x = e a / e b)
    (hk : ∀ f g : k →+* K, f = g) : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel (Spec R) k K where
  s := s0
  ft := inferInstance
  qc := (quasiCompact_iff_compactSpace s0).mpr inferInstance
  sep := inferInstance
  φ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.functionFieldEquivOfFractions R e he hfr).toRingHom
  bij := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.functionFieldEquivOfFractions R e he hfr).bijective
  kcomp := fun c => RingHom.congr_fun (hk ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.functionFieldEquivOfFractions R e he hfr).toRingHom.comp
    (((Spec R).presheaf.germ ⊤ (genericPoint (Spec R)) trivial).hom.comp
      (s0.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom))) (algebraMap k K)) c

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.specDomainModel_apply_germ (s0 : Spec R ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType s0] [IsSeparated s0]
    (e : R →+* K) (he : Function.Injective e) (hfr : ∀ x : K, ∃ a b : R, x = e a / e b)
    (hk : ∀ f g : k →+* K, f = g) (x : Spec R) (a : R) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.specDomainModel R s0 e he hfr hk).φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField x).hom ((Spec R).presheaf.germ ⊤ x trivial ((Scheme.ΓSpecIso R).inv a))) =
      e a := by
  have h : (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField x).hom ((Spec R).presheaf.germ ⊤ x trivial ((Scheme.ΓSpecIso R).inv a)) =
      (Spec R).presheaf.germ ⊤ (genericPoint (Spec R)) trivial ((Scheme.ΓSpecIso R).inv a) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.StalkImages.stalkToFunctionField_germ x ⊤ trivial _
  rw [h]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.functionFieldEquivOfFractions_germ R e he hfr a

end

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.germ_global_eq_stalkMap {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) (c : Γ(Y, ⊤)) :
    (X.presheaf.germ ⊤ x trivial) (f.appTop c) = f.stalkMap x ((Y.presheaf.germ ⊤ (f.base x) trivial) c) :=
  (f.germ_stalkMap_apply ⊤ x trivial c).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.exists_model_of_proper_birational {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] (R : CommRingCat.{u})
    [IsDomain R] (s0 : Spec R ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType s0] [IsSeparated s0]
    (e : R →+* K) (he : Function.Injective e) (hfr : ∀ x : K, ∃ a b : R, x = e a / e b)
    (hk : ∀ f g : k →+* K, f = g)
    {Y Z : Scheme.{u}} [IsReduced Y] (g : Y ⟶ Z) [IsProper g] (U : Z.Opens) (hU : Dense (U : Set Z))
    (hi : IsIso (g ∣_ U)) (hpre : Dense ((g ⁻¹ᵁ U : Y.Opens) : Set Y)) (i0 : Z ≅ Spec R) :
    ∃ (_ : IsIntegral Y) (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel Y k K), ∀ (y : Y) (a : R),
      M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField y).hom ((Y.presheaf.germ ⊤ y trivial) ((g ≫ i0.hom).appTop ((Scheme.ΓSpecIso R).inv a)))) =
        e a := by
  have : Nonempty Z := ⟨i0.inv.base (genericPoint (Spec R))⟩
  have : IsIntegral Z := isIntegral_of_isOpenImmersion i0.hom
  have hY : IsIntegral Y := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.isIntegral_of_isIso_over_dense_open g U hU hi hpre
  let M0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.specDomainModel R s0 e he hfr hk
  have hd : Dense ((⊤ : (Spec R).Opens) : Set (Spec R)) := by simp
  let M1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel Z k K := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.DominatingMorphisms.birationalModel M0 i0.hom ⊤ hd
  let M2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel Y k K := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.DominatingMorphisms.birationalModel M1 g U hU
  refine ⟨hY, M2, fun y a => ?_⟩
  have c2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.DominatingMorphisms.isFunctionFieldCompatible_birationalModel M1 g U hU
  have c1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.DominatingMorphisms.isFunctionFieldCompatible_birationalModel M0 i0.hom ⊤ hd
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.germ_global_eq_stalkMap, Scheme.Hom.stalkMap_comp]
  erw [c2 y]
  erw [c1 (g.base y)]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.specDomainModel_apply_germ R s0 e he hfr hk _ a

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.ProperBirationalModels
