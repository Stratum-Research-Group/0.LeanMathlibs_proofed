import Desingularization.FunctorialResolution.JetTubes.JetSetup.CoactionProperties
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open TensorProduct Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.FunctorialResolution.JetTubes.CoefficientExtension

noncomputable section

namespace WeightComponents

theorem exists_local_lift {A B Λ : Type u} [CommRing A] [CommRing B] [CommRing Λ] [IsLocalRing Λ]
    (φ : A →+* B) (hφ : φ.Flat) (hs : Function.Surjective (PrimeSpectrum.comap φ)) (y : A →+* Λ) :
    ∃ (Λ' : Type u) (_ : CommRing Λ') (_ : IsLocalRing Λ') (ι : Λ →+* Λ') (ξ : B →+* Λ'),
      Function.Injective ι ∧ ξ.comp φ = ι.comp y := by
  classical
  let _ : Algebra A B := φ.toAlgebra
  let _ : Algebra A Λ := y.toAlgebra
  have : Module.Flat A B := hφ
  have : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_comap_surjective hs
  obtain ⟨P, hP⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := Λ) (B := TensorProduct A Λ B)
    ⟨IsLocalRing.maximalIdeal Λ, inferInstance⟩
  let T := TensorProduct A Λ B
  let Λ' := Localization.AtPrime P.asIdeal
  have : Module.Flat Λ Λ' := Module.Flat.trans Λ T Λ'
  have : IsLocalHom (algebraMap Λ Λ') := by
    refine ⟨fun x hx => ?_⟩
    rw [IsScalarTower.algebraMap_apply Λ T Λ'] at hx
    have h1 : algebraMap Λ T x ∉ P.asIdeal :=
      (IsLocalization.AtPrime.isUnit_to_map_iff Λ' P.asIdeal _).mp hx
    have h2 : x ∉ IsLocalRing.maximalIdeal Λ := by
      intro hm
      apply h1
      have h3 : x ∈ (PrimeSpectrum.comap (algebraMap Λ T) P).asIdeal := by rw [hP]; exact hm
      exact h3
    by_contra hne
    exact h2 ((IsLocalRing.mem_maximalIdeal x).mpr hne)
  have : Module.FaithfullyFlat Λ Λ' := Module.FaithfullyFlat.of_flat_of_isLocalHom
  refine ⟨Λ', inferInstance, inferInstance, algebraMap Λ Λ',
    (algebraMap T Λ').comp (Algebra.TensorProduct.includeRight : B →ₐ[A] T).toRingHom,
    FaithfulSMul.algebraMap_injective Λ Λ', ?_⟩
  refine RingHom.ext fun a => ?_
  change algebraMap T Λ' (Algebra.TensorProduct.includeRight (algebraMap A B a)) =
    algebraMap Λ Λ' (algebraMap A Λ a)
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply Λ T Λ', ← IsScalarTower.algebraMap_apply A Λ T]

end WeightComponents

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

theorem IsCoordinateCompatible.map_algebraMap {h : MvPolynomial (Fin S.L) k}
    {φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))} (hL : S.IsCoordinateCompatible h φ)
    (c : k) :
    φ (algebraMap k (S.DilatationPolynomialRing h) c) = algebraMap k _ c := by
  have h1 := hL.1 (algebraMap k _ c)
  rw [AlgHom.commutes] at h1
  rw [IsScalarTower.algebraMap_apply k S.ParameterRing
    (Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))), ← h1]
  congr 1

theorem point_lifting : S.LocalPointsLift := by
  intro h hh φ hc hsm hsurj Λ _ _ _ y
  obtain ⟨Λ', _, _, ι, ξ₀, hι, hcomm⟩ :=
    WeightComponents.exists_local_lift (A := S.DilatationPolynomialRing h)
      (B := Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))) (Λ := Λ)
      φ hsm.flat hsurj (y : S.DilatationPolynomialRing h →+* Λ)
  let _ : Algebra k Λ' := (ι.comp (algebraMap k Λ)).toAlgebra
  let ιk : Λ →ₐ[k] Λ' := { ι with commutes' := fun c => rfl }
  have hξk : ∀ c : k, ξ₀ (algebraMap k _ c) = algebraMap k Λ' c := by
    intro c
    rw [← IsCoordinateCompatible.map_algebraMap S hc c]
    have h1 := congrArg (fun f => f (algebraMap k (S.DilatationPolynomialRing h) c)) hcomm
    simp only [RingHom.comp_apply] at h1
    rw [h1]
    change ι (y (algebraMap k _ c)) = ι (algebraMap k Λ c)
    rw [y.commutes]
  let ξ : S.ParameterRing →ₐ[k] Λ' :=
    { ξ₀.comp (algebraMap S.ParameterRing _) with
      commutes' := fun c => by
        change ξ₀ (algebraMap S.ParameterRing _ (algebraMap k S.ParameterRing c)) = _
        rw [← IsScalarTower.algebraMap_apply]
        exact hξk c }
  have hu : IsUnit (ξ (S.parameterSubstitution ((MvPolynomial.rename Sum.inl) h))) :=
    (IsLocalization.Away.algebraMap_isUnit _).map ξ₀
  refine ⟨Λ', inferInstance, inferInstance, inferInstance, ιk, ξ, hu, hι, ?_⟩
  have hlift : IsLocalization.Away.lift (S.parameterSubstitution ((MvPolynomial.rename Sum.inl) h)) hu = ξ₀ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (S.parameterSubstitution ((MvPolynomial.rename Sum.inl) h)))
    rw [IsLocalization.Away.lift, IsLocalization.lift_comp]
  rw [hlift]
  exact hcomm

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
