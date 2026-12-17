import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeAndFrameChartAlgebras
import Desingularization.FunctorialResolution.NormalizationBaseChange.NormalizationUnderSmoothBaseChange
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

noncomputable section

namespace IntegrallyClosedCharts

theorem isIntegrallyClosed_of_smooth (P B : Type u) [CommRing P] [IsDomain P] [IsNoetherianRing P] [IsIntegrallyClosed P]
    [CommRing B] [Algebra P B] [Algebra.Smooth P B] : IsIntegrallyClosed B := by
  have h := Desingularization.FunctorialResolution.NormalizationBaseChange.normalization_smooth_base_change P B
  have hbot : integralClosure P (FractionRing P) = ⊥ :=
    (IsIntegrallyClosed.integralClosure_eq_bot_iff (FractionRing P)).mpr inferInstance
  let e1 : integralClosure P (FractionRing P) ≃ₐ[P] P :=
    (Subalgebra.equivOfEq _ _ hbot).trans
      (Algebra.botEquivOfInjective (IsFractionRing.injective P (FractionRing P)))
  let e2 : TensorProduct P B (integralClosure P (FractionRing P)) ≃ₐ[P] B :=
    (Algebra.TensorProduct.congr AlgEquiv.refl e1).trans (Algebra.TensorProduct.rid P P B)
  exact IsIntegrallyClosed.of_equiv e2.toRingEquiv

theorem isIntegrallyClosed_mvPolynomial (R : Type u) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] (σ : Type) [Fintype σ] :
    IsIntegrallyClosed (MvPolynomial σ R) := by
  refine Fintype.induction_empty_option (P := fun σ _ => IsIntegrallyClosed (MvPolynomial σ R)) ?_ ?_ ?_ σ
  · intro α β _ e h
    exact IsIntegrallyClosed.of_equiv (MvPolynomial.renameEquiv R e).toRingEquiv
  · exact IsIntegrallyClosed.of_equiv (MvPolynomial.isEmptyAlgEquiv R PEmpty).toRingEquiv.symm
  · intro α _ h
    exact IsIntegrallyClosed.of_equiv (MvPolynomial.optionEquivLeft R α).toRingEquiv.symm

theorem isIntegrallyClosed_integralClosure {L : Type u} [CommRing L] [IsDomain L] [IsIntegrallyClosed L] {R : Type u} [CommRing R]
    [Algebra R L] (S' : Subalgebra R L) : IsIntegrallyClosed (integralClosure S' L) := by
  have : FaithfulSMul (integralClosure S' L) L :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr Subtype.val_injective
  exact IsIntegrallyClosed.of_isIntegrallyClosed_of_isIntegrallyClosedIn (R := integralClosure S' L) (S := L)

def restrictScalarsRingEquiv {A L : Type u} [CommRing A] [CommRing L] [Algebra A L] {S' : Subalgebra A L} (C : Subalgebra S' L) :
    C ≃+* (C.restrictScalars A) where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem integralClosure_away_isDomain_integrallyClosed {A : Type u} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] {e : A} (he : e ≠ 0)
    (S' : Subalgebra A (Localization.Away e)) :
    IsDomain ((integralClosure S' (Localization.Away e)).restrictScalars A) ∧
      IsIntegrallyClosed ((integralClosure S' (Localization.Away e)).restrictScalars A) := by
  have hM : Submonoid.powers e ≤ nonZeroDivisors A := powers_le_nonZeroDivisors_of_noZeroDivisors he
  haveI : IsDomain (Localization.Away e) := IsLocalization.isDomain_localization hM
  haveI : IsIntegrallyClosed (Localization.Away e) :=
    isIntegrallyClosed_of_isLocalization (Localization.Away e) (Submonoid.powers e) hM
  haveI := isIntegrallyClosed_integralClosure (L := Localization.Away e) S'
  exact ⟨inferInstance, IsIntegrallyClosed.of_equiv (restrictScalarsRingEquiv _)⟩

theorem isIntegrallyClosed_of_etale_over_polynomial {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A] {n : ℕ} (v : Fin n → A)
    (he : @Algebra.Etale (MvPolynomial (Fin n) k) A _ _ (MvPolynomial.aeval (R := k) v).toRingHom.toAlgebra) :
    IsIntegrallyClosed A := by
  letI := (MvPolynomial.aeval (R := k) v).toRingHom.toAlgebra
  haveI : Algebra.Smooth (MvPolynomial (Fin n) k) A := {}
  exact isIntegrallyClosed_of_smooth (MvPolynomial (Fin n) k) A

end IntegrallyClosedCharts

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

attribute [local instance] chartAlgebra tubeRingAlgebra

variable {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}
  (TA : S.TubeChart i j h₁ h₂) (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords)

theorem tubeChartRing_algebraMap_injective : Function.Injective (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j)) :=
  IsLocalization.injective (M := Submonoid.powers
      (MvPolynomial.X (some i) * MvPolynomial.X (some j) : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank)) (S.TubeRing i j)
    (powers_le_nonZeroDivisors_of_noZeroDivisors (mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)))

theorem tubeChartRing_isDomain : IsDomain (S.TubeRing i j) :=
  IsLocalization.isDomain_localization (M := Submonoid.powers
      (MvPolynomial.X (some i) * MvPolynomial.X (some j) : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank))
    (powers_le_nonZeroDivisors_of_noZeroDivisors (mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)))

theorem tubeChartRing_parameter_ne_zero : TA.embeddingData.parameter ≠ 0 := by
  rw [TA.embeddingData_parameter]
  intro h
  refine MvPolynomial.X_ne_zero (R := powerSubalgebra k Q.baseIdeal q) (none : Option (Fin S.jetData.rank)) (S.tubeChartRing_algebraMap_injective (i := i) (j := j) ?_)
  rw [h, map_zero]

theorem scale_det_ne_zero (R : Type u) [CommRing R] [IsDomain R] : S.frameDeterminant R ≠ 0 := by
  unfold frameDeterminant
  refine mul_ne_zero ?_ (MvPolynomial.X_ne_zero _)
  have hmap : (Matrix.of fun i j : Fin S.jetData.rank => (MvPolynomial.X (Sum.inl (i, j)) : MvPolynomial S.FrameVariables R)) =
      (MvPolynomial.rename (R := R) (Sum.inl : Fin S.jetData.rank × Fin S.jetData.rank → S.FrameVariables)).toRingHom.mapMatrix
        (Matrix.mvPolynomialX (Fin S.jetData.rank) (Fin S.jetData.rank) R) := by
    ext a b; simp [Matrix.mvPolynomialX]
  rw [hmap, ← RingHom.map_det]
  intro h
  exact Matrix.det_mvPolynomialX_ne_zero (Fin S.jetData.rank) R
    (MvPolynomial.rename_injective _ Sum.inl_injective
      (by rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h; rw [h, map_zero]))

theorem blowupChart_isDomain_integrallyClosed (he : TA.embeddingData.parameter * TA.embeddingData.jacobianDet g Jm ≠ 0) [IsDomain (S.TubeRing i j)] [IsIntegrallyClosed (S.TubeRing i j)] :
    IsDomain (S.TubeChartAlgebra TA g Jm) ∧ IsIntegrallyClosed (S.TubeChartAlgebra TA g Jm) := by
  unfold TubeChartAlgebra EtaleCoordinateChart.ambientChartAt EtaleCoordinateChart.ambientChart
  dsimp only
  exact IntegrallyClosedCharts.integralClosure_away_isDomain_integrallyClosed he _

theorem normalizedChart_trivial_of_discriminant_zero (hδ : TA.embeddingData.jacobianDet g Jm = 0) : (1 : S.FrameChartAlgebra TA g Jm) = 0 := by
  have h0 : (0 : S.TubeRing i j) ∈ Submonoid.powers (TA.embeddingData.parameter * TA.embeddingData.jacobianDet g Jm) := ⟨1, by simp [hδ]⟩
  haveI : Subsingleton (Localization.Away (TA.embeddingData.parameter * TA.embeddingData.jacobianDet g Jm)) := IsLocalization.subsingleton h0
  have h1 : (1 : S.TubeChartAlgebra TA g Jm) = 0 :=
    Subtype.ext (Subsingleton.elim (α := Localization.Away (TA.embeddingData.parameter * TA.embeddingData.jacobianDet g Jm)) _ _)
  have h2 : (1 : MvPolynomial S.FrameVariables (S.TubeChartAlgebra TA g Jm)) = 0 := by
    rw [← MvPolynomial.C_1, h1, MvPolynomial.C_0]
  have h3 := congrArg (algebraMap (MvPolynomial S.FrameVariables (S.TubeChartAlgebra TA g Jm)) (S.FrameChartAlgebra TA g Jm)) h2
  rwa [map_one, map_zero] at h3

theorem blowupChart_algebraMap_injective (he : TA.embeddingData.parameter * TA.embeddingData.jacobianDet g Jm ≠ 0) [IsDomain (S.TubeRing i j)] :
    Function.Injective (algebraMap (S.TubeRing i j) (S.TubeChartAlgebra TA g Jm)) := by
  intro x y hxy
  have := congrArg Subtype.val hxy
  exact IsLocalization.injective (Localization.Away (TA.embeddingData.parameter * TA.embeddingData.jacobianDet g Jm))
    (powers_le_nonZeroDivisors_of_noZeroDivisors he) this

theorem normalizedChart_isDomain_integrallyClosed : Nontrivial (S.FrameChartAlgebra TA g Jm) →
    IsDomain (S.FrameChartAlgebra TA g Jm) ∧ IsIntegrallyClosed (S.FrameChartAlgebra TA g Jm) ∧ S.tubeParameter TA g Jm ≠ 0 := by
  intro hnt
  haveI := S.tubeChartRing_isDomain (i := i) (j := j)
  haveI : IsIntegrallyClosed (S.TubeRing i j) := IntegrallyClosedCharts.isIntegrallyClosed_of_etale_over_polynomial _ TA.embeddingData.etale_coordinates
  have hT := S.tubeChartRing_parameter_ne_zero TA
  by_cases hδ : TA.embeddingData.jacobianDet g Jm = 0
  · exact absurd (S.normalizedChart_trivial_of_discriminant_zero TA g Jm hδ) one_ne_zero
  have he : TA.embeddingData.parameter * TA.embeddingData.jacobianDet g Jm ≠ 0 := mul_ne_zero hT hδ
  obtain ⟨hD1, hI1⟩ := S.blowupChart_isDomain_integrallyClosed TA g Jm he
  haveI : IsDomain (S.TubeChartAlgebra TA g Jm) := hD1
  haveI : IsIntegrallyClosed (S.TubeChartAlgebra TA g Jm) := hI1
  haveI : IsIntegrallyClosed (MvPolynomial S.FrameVariables (S.TubeChartAlgebra TA g Jm)) := IntegrallyClosedCharts.isIntegrallyClosed_mvPolynomial _ _
  have hM := powers_le_nonZeroDivisors_of_noZeroDivisors (S.scale_det_ne_zero (S.TubeChartAlgebra TA g Jm))
  haveI hD2 : IsDomain (S.FrameChartAlgebra TA g Jm) := IsLocalization.isDomain_localization hM
  refine ⟨hD2, isIntegrallyClosed_of_isLocalization (S.FrameChartAlgebra TA g Jm) _ hM, ?_⟩
  intro h0
  apply hT
  apply S.blowupChart_algebraMap_injective TA g Jm he
  apply MvPolynomial.C_injective
  apply IsLocalization.injective (S.FrameChartAlgebra TA g Jm) hM
  simp only [map_zero]
  exact h0

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
