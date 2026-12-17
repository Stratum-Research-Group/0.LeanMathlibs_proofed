import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchParameters.PatchParameters
import Desingularization.FunctorialResolution.JetTubes.JetSetup.DescentOfInvariants
import Desingularization.FunctorialResolution.ClosedSubsetDescent.DescentOfIdeals
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes.ChartGluing

open TensorProduct Desingularization.SemistableReduction.BallPresentations

theorem exists_local_lift_of_flat_surjective {C B Λ : Type u} [CommRing C] [CommRing B] [CommRing Λ] [IsLocalRing Λ]
    (φ : C →+* B) (hfl : φ.Flat) (hs : Function.Surjective (PrimeSpectrum.comap φ)) (y : C →+* Λ) :
    ∃ (Λ' : Type u) (_ : CommRing Λ') (_ : IsLocalRing Λ') (ι : Λ →+* Λ') (g : B →+* Λ'),
      Function.Injective ι ∧ g.comp φ = ι.comp y := by
  let : Algebra C B := φ.toAlgebra
  let : Algebra C Λ := y.toAlgebra
  have : Module.Flat C B := hfl
  have : Module.FaithfullyFlat C B := Module.FaithfullyFlat.of_comap_surjective hs
  obtain ⟨Q, hQ⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := Λ) (B := TensorProduct C Λ B)
    (IsLocalRing.closedPoint Λ)
  have hQ' : Q.asIdeal.comap (algebraMap Λ (TensorProduct C Λ B)) = IsLocalRing.maximalIdeal Λ :=
    congrArg PrimeSpectrum.asIdeal hQ
  have : IsLocalHom (algebraMap Λ (Localization.AtPrime Q.asIdeal)) := by
    refine ⟨fun a ha => ?_⟩
    by_contra hna
    have hm : a ∈ IsLocalRing.maximalIdeal Λ := hna
    rw [← hQ', Ideal.mem_comap] at hm
    rw [IsScalarTower.algebraMap_apply Λ (TensorProduct C Λ B) (Localization.AtPrime Q.asIdeal)] at ha
    exact (IsLocalization.AtPrime.isUnit_to_map_iff _ Q.asIdeal _).mp ha hm
  have : Module.Flat Λ (Localization.AtPrime Q.asIdeal) :=
    Module.Flat.trans Λ (TensorProduct C Λ B) (Localization.AtPrime Q.asIdeal)
  have : Module.FaithfullyFlat Λ (Localization.AtPrime Q.asIdeal) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  refine ⟨Localization.AtPrime Q.asIdeal, inferInstance, inferInstance,
    algebraMap Λ (Localization.AtPrime Q.asIdeal),
    (algebraMap (TensorProduct C Λ B) (Localization.AtPrime Q.asIdeal)).comp
      (Algebra.TensorProduct.includeRight : B →ₐ[C] TensorProduct C Λ B).toRingHom,
    FaithfulSMul.algebraMap_injective _ _, ?_⟩
  ext c
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have h1 : (Algebra.TensorProduct.includeRight : B →ₐ[C] TensorProduct C Λ B) (φ c) =
      algebraMap Λ (TensorProduct C Λ B) (y c) := by
    change (Algebra.TensorProduct.includeRight : B →ₐ[C] TensorProduct C Λ B) (algebraMap C B c) =
      algebraMap Λ (TensorProduct C Λ B) (algebraMap C Λ c)
    rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
  rw [h1, ← IsScalarTower.algebraMap_apply]

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_image_val (R : Subalgebra k K) (X : Set R) :
    _root_.Desingularization.LogRegularModels.spanIn R (Subtype.val '' X) = (Algebra.linearMap R K) '' (Ideal.span X : Set R) := by
  change ((Submodule.span R (Subtype.val '' X) : Submodule R K) : Set K) = _
  rw [Ideal.span, ← Submodule.map_coe, Submodule.map_span]
  rfl

theorem spanIn_image_eq_of_map_eq (R : Subalgebra k K) {C C' : Type*} [CommRing C] [CommRing C'] (f : C →+* R)
    (f' : C' →+* R) (I : Ideal C) (I' : Ideal C') (h : I.map f = I'.map f') :
    _root_.Desingularization.LogRegularModels.spanIn R ((fun z => (f z : K)) '' (I : Set C)) = _root_.Desingularization.LogRegularModels.spanIn R ((fun z => (f' z : K)) '' (I' : Set C')) := by
  have e1 : (fun z => (f z : K)) '' (I : Set C) = Subtype.val '' (f '' (I : Set C)) := by
    rw [Set.image_image]
  have e2 : (fun z => (f' z : K)) '' (I' : Set C') = Subtype.val '' (f' '' (I' : Set C')) := by
    rw [Set.image_image]
  rw [e1, e2, spanIn_image_val, spanIn_image_val]
  change _ '' ((I.map f : Ideal R) : Set R) = _ '' ((I'.map f' : Ideal R) : Set R)
  rw [h]

end Desingularization.FunctorialResolution.JetTubes.ChartGluing
