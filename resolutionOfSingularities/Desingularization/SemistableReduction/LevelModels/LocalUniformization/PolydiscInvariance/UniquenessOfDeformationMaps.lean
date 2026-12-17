import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.TrivialPresentation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExtensionFixing
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type}

theorem hasCoeffsIn_mul {R : Subalgebra vk.integer K} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F)
    (hG : HasCoeffsIn (R : Set K) G) : HasCoeffsIn (R : Set K) (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  exact R.sum_mem fun p _ => R.mul_mem (hF _) (hG _)

theorem scalesByUnit_mul_isUnitIn {R : Subalgebra vk.integer K} {τ : PowerSeriesHom vk K σ} (hmv : IsDeformationMap τ) (hk : MapsCoeffsInto τ (R : Set K)) {x u : K}
    (hx : ScalesByUnit (R : Set K) τ x) (hu : IsUnitIn R u) : ScalesByUnit (R : Set K) τ (x * u) := by
  obtain ⟨U, hU, hU0, hUx⟩ := hx
  refine ⟨U * (C u⁻¹ * τ u), hasCoeffsIn_mul hU ?_, ?_, ?_⟩
  · intro d
    rw [coeff_C_mul]
    exact R.mul_mem hu.2.2 (hk u hu.1 d)
  · rw [map_mul, hU0, map_mul, constantCoeff_C, hmv u, one_mul, inv_mul_cancel₀ hu.2.1]
  · have e : τ u = C u * (C u⁻¹ * τ u) := by
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hu.2.1, map_one, one_mul]
    rw [map_mul, hUx, map_mul,
      show C x * C u * (U * (C u⁻¹ * τ u)) = C x * U * (C u * (C u⁻¹ * τ u)) by ring, ← e]

section
variable {η : SeminormPoint vk K}

theorem preservesCoordinates_of_ring_eq_of_isUnitIn_div {C₁ C₂ : FramedSemistableRing η} (hR : C₂.R = C₁.R) (h : C₂.r = C₁.r)
    (hx : ∀ i, IsUnitIn C₁.R (C₂.x i / C₁.x (Fin.cast h i))) {τ : PowerSeriesHom vk K σ} (hmv : IsDeformationMap τ) (hk : C₁.PreservesCoordinates τ)
    (hx' : ∀ j, ScalesByUnit (C₁.R : Set K) τ (C₂.x' j)) :
    C₂.PreservesCoordinates τ := by
  refine ⟨by rw [hR]; exact hk.1, fun i => ?_, fun j => by rw [hR]; exact hx' j⟩
  have hne := C₁.x_ne (Fin.cast h i)
  have e : C₂.x i = C₁.x (Fin.cast h i) * (C₂.x i / C₁.x (Fin.cast h i)) := by field_simp
  rw [hR, e]
  exact scalesByUnit_mul_isUnitIn hmv hk.1 (hk.2.1 _) (hx i)

theorem isMonomial_of_ring_eq_of_isUnitIn_div {C₁ C₂ : FramedSemistableRing η} (hR : C₂.R = C₁.R) (h : C₂.r = C₁.r)
    (hx : ∀ i, IsUnitIn C₁.R (C₂.x i / C₁.x (Fin.cast h i)))
    (hs : C₁.s = 0) {f : K} (hf : C₁.IsMonomial f) : C₂.IsMonomial f := by
  obtain ⟨γ, a, b, hγ, ha⟩ := hf
  haveI : IsEmpty (Fin C₁.s) := by rw [hs]; infer_instance
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at ha
  refine ⟨γ, fun i => a (Fin.cast h i), 0, hγ, ?_⟩
  simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one, mul_one]
  have hγ' : algebraMap k K γ ≠ 0 := (map_ne_zero _).2 hγ
  have e1 : ∏ j, C₁.x j ^ a j = ∏ i, C₁.x (Fin.cast h i) ^ a (Fin.cast h i) :=
    (Fintype.prod_equiv (finCongr h) _ _ (fun i => rfl)).symm
  have hQ : ∏ i, (C₁.x (Fin.cast h i) / C₂.x i) ^ a (Fin.cast h i) =
      (∏ i, C₁.x (Fin.cast h i) ^ a (Fin.cast h i)) / ∏ i, C₂.x i ^ a (Fin.cast h i) := by
    rw [← Finset.prod_div_distrib]
    simp_rw [div_zpow]
  have hP1 : (∏ i, C₁.x (Fin.cast h i) ^ a (Fin.cast h i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (C₁.x_ne _)
  have hP2 : (∏ i, C₂.x i ^ a (Fin.cast h i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (C₂.x_ne _)
  have key : f / (algebraMap k K γ * ∏ i, C₂.x i ^ a (Fin.cast h i)) =
      f / (algebraMap k K γ * ∏ i, C₁.x (Fin.cast h i) ^ a (Fin.cast h i)) *
        ∏ i, (C₁.x (Fin.cast h i) / C₂.x i) ^ a (Fin.cast h i) := by
    rw [hQ]
    field_simp
  rw [key, ← e1, hR]
  refine isUnitIn_mul ha (isUnitIn_prod _ _ fun i _ => isUnitIn_zpow ?_ _)
  rw [← inv_div]
  exact isUnitIn_inv (hx i)

theorem isMonomial_boundaryCoord (C₁ : FramedSemistableRing η) (i : Fin C₁.r) : C₁.IsMonomial (C₁.x i) := by
  classical
  refine ⟨1, Pi.single i 1, 0, one_ne_zero, ?_⟩
  have e : ∏ j, C₁.x j ^ (Pi.single i 1 : Fin C₁.r → ℤ) j = C₁.x i := by
    rw [Finset.prod_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zpow_zero]) (by simp)]
    rw [Pi.single_eq_same, zpow_one]
  simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one, mul_one, map_one, one_mul]
  rw [e, div_self (C₁.x_ne i)]
  exact isUnitIn_one _

end

theorem algHom_ext_of_adjoin_eq_top {L : Type*} [CommRing L] [Algebra k L] (S : Set K) (hS : IntermediateField.adjoin k S = ⊤)
    (φ ψ : K →ₐ[k] L) (h : ∀ f ∈ S, φ f = ψ f) : φ = ψ := by
  let E : IntermediateField k K := Subalgebra.toIntermediateField (AlgHom.equalizer φ ψ) (fun x hx => by
    show φ x⁻¹ = ψ x⁻¹
    have hx' : φ x = ψ x := hx
    by_cases h0 : x = 0
    · rw [h0, inv_zero, map_zero, map_zero]
    · have e1 : ψ x * ψ x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
      have e2 : φ x⁻¹ * φ x = 1 := by rw [← map_mul, inv_mul_cancel₀ h0, map_one]
      calc φ x⁻¹ = φ x⁻¹ * (ψ x * ψ x⁻¹) := by rw [e1, mul_one]
        _ = (φ x⁻¹ * φ x) * ψ x⁻¹ := by rw [hx']; ring
        _ = ψ x⁻¹ := by rw [e2, one_mul])
  have hle : IntermediateField.adjoin k S ≤ E := IntermediateField.adjoin_le_iff.2 h
  ext x
  have hx : x ∈ IntermediateField.adjoin k S := by rw [hS]; exact IntermediateField.mem_top
  exact hle hx

noncomputable def constantCoeffAlgHom (τ : PowerSeriesHom vk K σ) : K →ₐ[k] K :=
  { (constantCoeff : MvPowerSeries σ K →+* K).comp τ.toRingHom with
    commutes' := fun c => by simp [MvPowerSeries.algebraMap_apply] }

theorem isDeformationMap_of_adjoin_eq_top (S : Set K) (hS : IntermediateField.adjoin k S = ⊤) (τ : PowerSeriesHom vk K σ)
    (h : ∀ f ∈ S, constantCoeff (τ f) = f) : IsDeformationMap τ := by
  have e := algHom_ext_of_adjoin_eq_top S hS (constantCoeffAlgHom τ) (AlgHom.id k K) h
  intro f
  exact DFunLike.congr_fun e f

section
variable {K' : Type u} [Field K'] [Algebra k K'] {ι : Type}

theorem isExtensionFixing_unique {i : K →ₐ[k] K'} {v : ι → K'} (hV : IsPurelyTranscendentalBy i v) {τ : K → MvPowerSeries σ K}
    {τ₁ τ₂ : PowerSeriesHom vk K' σ} (h₁ : IsExtensionFixing i v τ τ₁) (h₂ : IsExtensionFixing i v τ τ₂) : τ₁ = τ₂ := by
  refine algHom_ext_of_adjoin_eq_top _ hV.2 τ₁ τ₂ ?_
  rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
  · ext d
    rw [h₁.1, h₂.1]
  · rw [h₁.2, h₂.2]

theorem isDeformationMap_of_isExtensionFixing {i : K →ₐ[k] K'} {v : ι → K'} (hV : IsPurelyTranscendentalBy i v) {τ : K → MvPowerSeries σ K}
    (hτ : IsDeformationMap τ) {τ₁ : PowerSeriesHom vk K' σ} (h₁ : IsExtensionFixing i v τ τ₁) : IsDeformationMap τ₁ := by
  refine isDeformationMap_of_adjoin_eq_top _ hV.2 τ₁ ?_
  rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
  · rw [← coeff_zero_eq_constantCoeff_apply, h₁.1, coeff_zero_eq_constantCoeff_apply, hτ]
  · rw [h₁.2, constantCoeff_C]

theorem isVariableTorus_unique {s : ℕ} {i : K →ₐ[k] K'} {v : Fin s → K'} (hV : IsPurelyTranscendentalBy i v) {b : Fin s}
    {τ₁ τ₂ : PowerSeriesHom vk K' Unit} (h₁ : IsVariableTorus i v b τ₁) (h₂ : IsVariableTorus i v b τ₂) : τ₁ = τ₂ := by
  refine algHom_ext_of_adjoin_eq_top _ hV.2 τ₁ τ₂ ?_
  rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
  · rw [h₁.1, h₂.1]
  · rw [h₁.2, h₂.2]

theorem isDeformationMap_of_isVariableTorus {i : K →ₐ[k] K'} {s : ℕ} {v : Fin s → K'} (hV : IsPurelyTranscendentalBy i v) {b : Fin s}
    {τ₁ : PowerSeriesHom vk K' Unit} (h₁ : IsVariableTorus i v b τ₁) : IsDeformationMap τ₁ := by
  refine isDeformationMap_of_adjoin_eq_top _ hV.2 τ₁ ?_
  rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
  · rw [h₁.1, constantCoeff_C]
  · rw [h₁.2]
    split_ifs <;> simp

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExtensionFixing
