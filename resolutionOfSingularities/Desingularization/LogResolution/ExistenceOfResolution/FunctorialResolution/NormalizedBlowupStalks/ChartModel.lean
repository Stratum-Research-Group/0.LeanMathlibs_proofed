import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.OpenModel
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.ChartModel
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

section

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.isFractionRing_of_chart_subalgebra {A : Subalgebra k K} (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) : IsFractionRing A K := by
  refine IsFractionRing.of_field A K ?_
  intro z
  obtain ⟨a, ha, b, hb, -, rfl⟩ := hA.2.1 z
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩

variable (X : Scheme.{u}) [IsAffine X]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.isDomain_global_sections (A : Subalgebra k K) (ψ0 : Γ(X, ⊤) ≃+* A) : IsDomain Γ(X, ⊤) :=
  Function.Injective.isDomain ((A.val : A →+* K).comp ψ0.toRingHom) (Subtype.val_injective.comp ψ0.injective)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.structureMapOfChart (A : Subalgebra k K) (ψ0 : Γ(X, ⊤) ≃+* A) : X ⟶ Spec (CommRingCat.of k) :=
  X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ((ψ0.symm : A →+* Γ(X, ⊤)).comp (algebraMap k A)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.structureMapOfChart_app_top (A : Subalgebra k K) (ψ0 : Γ(X, ⊤) ≃+* A) (c : k) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.structureMapOfChart X A ψ0).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c) =
    ψ0.symm (algebraMap k A c) := by
  have h := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom ((ψ0.symm : A →+* Γ(X, ⊤)).comp (algebraMap k A)))
  change X.toSpecΓ.appTop.hom ((Spec.map (CommRingCat.ofHom ((ψ0.symm : A →+* Γ(X, ⊤)).comp
    (algebraMap k A)))).appTop.hom _) = _
  rw [Scheme.toSpecΓ_appTop, ← CommRingCat.comp_apply]
  erw [h]
  simp

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] (X : Scheme.{u}) [IsAffine X] [IsIntegral X]
  (A : Subalgebra k K) (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (ψ0 : Γ(X, ⊤) ≃+* A)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.nonempty_top_opens : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.functionFieldEquiv : X.functionField ≃+* K :=
  letI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.isFractionRing_of_chart_subalgebra hA
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.nonempty_top_opens X
  letI := functionField_isFractionRing_of_isAffineOpen X ⊤ (isAffineOpen_top X)
  IsFractionRing.ringEquivOfRingEquiv ψ0

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.functionFieldEquiv_germ (a : Γ(X, ⊤)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.functionFieldEquiv X A hA ψ0 ((X.presheaf.germ ⊤ (genericPoint X) trivial).hom a) = (ψ0 a : K) := by
  letI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.isFractionRing_of_chart_subalgebra hA
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.nonempty_top_opens X
  letI := functionField_isFractionRing_of_isAffineOpen X ⊤ (isAffineOpen_top X)
  exact IsFractionRing.ringEquivOfRingEquiv_algebraMap ψ0 a

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.locallyOfFiniteType_structureMapOfChart (hfg : A.FG) : LocallyOfFiniteType (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.structureMapOfChart X A ψ0) := by
  have hF : ((ψ0.symm : A →+* Γ(X, ⊤)).comp (algebraMap k A)).FiniteType := by
    refine RingHom.FiniteType.comp (RingHom.FiniteType.of_surjective _ ψ0.symm.surjective) ?_
    rw [RingHom.finiteType_algebraMap]
    exact (Subalgebra.fg_iff_finiteType _).1 hfg
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom ((ψ0.symm : A →+* Γ(X, ⊤)).comp
      (algebraMap k A)))) := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2 hF
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.structureMapOfChart; infer_instance

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.modelOfChart : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel X k K where
  s := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.structureMapOfChart X A ψ0
  ft := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.locallyOfFiniteType_structureMapOfChart X A ψ0 hA.1
  qc := inferInstance
  sep := inferInstance
  φ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.functionFieldEquiv X A hA ψ0).toRingHom
  bij := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.functionFieldEquiv X A hA ψ0).bijective
  kcomp := by
    intro c
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.structureMapOfChart_app_top]
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.functionFieldEquiv X A hA ψ0 _ = _
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.functionFieldEquiv_germ]
    simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.modelOfChart_map_germ (a : Γ(X, ⊤)) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.modelOfChart X A hA ψ0).φ ((X.presheaf.germ ⊤ (genericPoint X) trivial).hom a) = (ψ0 a : K) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.functionFieldEquiv_germ X A hA ψ0 a

end
end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.ChartModel
