import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.ConstantMove
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ExtOfPthPowerGenerators
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExtensionFixingPresentations
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

theorem hasCoeffsIn_mul {R : Subalgebra k K} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F)
    (hG : HasCoeffsIn (R : Set K) G) : HasCoeffsIn (R : Set K) (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  exact R.sum_mem fun p _ => R.mul_mem (hF _) (hG _)

theorem isUnitMultiple_mul_isUnitIn {R : Subalgebra k K} {τ : PowerSeriesHom k K σ} (hmv : IsConstantCoeffSection τ) (hk : Preserves τ (R : Set K)) {x u : K}
    (hx : IsUnitMultiple (R : Set K) τ x) (hu : IsUnitIn R u) : IsUnitMultiple (R : Set K) τ (x * u) := by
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
variable {η : SeminormPoint k K}

theorem preservesRingAndMonomials_of_associated {C₁ C₂ : LogRegularLocalRing η} (hR : C₂.R = C₁.R) (h : C₂.r = C₁.r)
    (hx : ∀ i, IsUnitIn C₁.R (C₂.x i / C₁.x (Fin.cast h i))) {τ : PowerSeriesHom k K σ} (hmv : IsConstantCoeffSection τ) (hk : C₁.PreservesRingAndMonomials τ) :
    C₂.PreservesRingAndMonomials τ := by
  refine ⟨by rw [hR]; exact hk.1, fun i => ?_⟩
  have hne := C₁.x_ne (Fin.cast h i)
  have e : C₂.x i = C₁.x (Fin.cast h i) * (C₂.x i / C₁.x (Fin.cast h i)) := by field_simp
  rw [hR, e]
  exact isUnitMultiple_mul_isUnitIn hmv hk.1 (hk.2 _) (hx i)

theorem isMonomial_of_associated {C₁ C₂ : LogRegularLocalRing η} (hR : C₂.R = C₁.R) (h : C₂.r = C₁.r)
    (hx : ∀ i, IsUnitIn C₁.R (C₂.x i / C₁.x (Fin.cast h i))) {f : K} (hf : C₁.IsMonomial f) : C₂.IsMonomial f := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨fun i => a (Fin.cast h i), ?_⟩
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
  have key : f / ∏ i, C₂.x i ^ a (Fin.cast h i) =
      f / (∏ i, C₁.x (Fin.cast h i) ^ a (Fin.cast h i)) *
        ∏ i, (C₁.x (Fin.cast h i) / C₂.x i) ^ a (Fin.cast h i) := by
    rw [hQ]
    field_simp
  rw [key, ← e1, hR]
  refine isUnitIn_mul ha (isUnitIn_prod _ _ fun i _ => isUnitIn_zpow ?_ _)
  rw [← inv_div]
  exact isUnitIn_inv (hx i)

theorem isMonomial_logCoord (C₁ : LogRegularLocalRing η) (i : Fin C₁.r) : C₁.IsMonomial (C₁.x i) := by
  classical
  refine ⟨Pi.single i 1, ?_⟩
  have e : ∏ j, C₁.x j ^ (Pi.single i 1 : Fin C₁.r → ℤ) j = C₁.x i := by
    rw [Finset.prod_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zpow_zero]) (by simp)]
    rw [Pi.single_eq_same, zpow_one]
  rw [e, div_self (C₁.x_ne i)]
  exact isUnitIn_one _

end

theorem isConstantCoeffSection_of_adjoin_eq_top (S : Set K) (hS : IntermediateField.adjoin k S = ⊤) (τ : PowerSeriesHom k K σ)
    (hk : ∀ c : k, constantCoeff (τ (algebraMap k K c)) = algebraMap k K c)
    (h : ∀ f ∈ S, constantCoeff (τ f) = f) : IsConstantCoeffSection τ := by
  intro f
  exact Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesHomExtension.ringHom_eqOn_adjoin S ((constantCoeff : MvPowerSeries σ K →+* K).comp τ.toRingHom)
    (RingHom.id K) hk h f (by rw [hS]; trivial)

theorem powerSeriesHom_ext_of_adjoin_eq_top {K₀ : Type u} [Field K₀] [Algebra k K₀] (i : K₀ →ₐ[k] K) (S : Set K)
    (hS : IntermediateField.adjoin k S = ⊤) (hiS : Set.range i ⊆ S) (φ ψ : PowerSeriesHom k K σ)
    (h : ∀ f ∈ S, φ f = ψ f) : φ = ψ := by
  ext1 f
  refine Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesHomExtension.ringHom_eqOn_adjoin S φ.toRingHom ψ.toRingHom (fun c => ?_) h f (by rw [hS]; trivial)
  rw [← i.commutes c]
  exact h _ (hiS ⟨_, rfl⟩)

section
variable {K' : Type u} [Field K'] [Algebra k K'] {ι : Type}

theorem isExtensionFixing_unique {i : K →ₐ[k] K'} {v : ι → K'} (hV : IsPureTranscendentalBy i v) {τ : K → MvPowerSeries σ K}
    {τ₁ τ₂ : PowerSeriesHom k K' σ} (h₁ : IsExtensionFixing i v τ τ₁) (h₂ : IsExtensionFixing i v τ τ₂) : τ₁ = τ₂ := by
  refine powerSeriesHom_ext_of_adjoin_eq_top i _ hV.2 Set.subset_union_left τ₁ τ₂ ?_
  rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
  · ext d
    rw [h₁.1, h₂.1]
  · rw [h₁.2, h₂.2]

theorem isConstantCoeffSection_of_isExtensionFixing {i : K →ₐ[k] K'} {v : ι → K'} (hV : IsPureTranscendentalBy i v) {τ : K → MvPowerSeries σ K}
    (hτ : IsConstantCoeffSection τ) {τ₁ : PowerSeriesHom k K' σ} (h₁ : IsExtensionFixing i v τ τ₁) : IsConstantCoeffSection τ₁ := by
  have hi : ∀ f, constantCoeff (τ₁ (i f)) = i f := fun f => by
    rw [← coeff_zero_eq_constantCoeff_apply, h₁.1, coeff_zero_eq_constantCoeff_apply, hτ]
  refine isConstantCoeffSection_of_adjoin_eq_top _ hV.2 τ₁ (fun c => by rw [← i.commutes c]; exact hi _) ?_
  rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
  · exact hi f
  · rw [h₁.2, constantCoeff_C]

theorem isTorusOfVariable_unique {s : ℕ} {i : K →ₐ[k] K'} {v : Fin s → K'} (hV : IsPureTranscendentalBy i v) {b : Fin s}
    {τ₁ τ₂ : PowerSeriesHom k K' Unit} (h₁ : IsTorusOfVariable i v b τ₁) (h₂ : IsTorusOfVariable i v b τ₂) : τ₁ = τ₂ := by
  refine powerSeriesHom_ext_of_adjoin_eq_top i _ hV.2 Set.subset_union_left τ₁ τ₂ ?_
  rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
  · rw [h₁.1, h₂.1]
  · rw [h₁.2, h₂.2]

theorem isConstantCoeffSection_of_isTorusOfVariable {i : K →ₐ[k] K'} {s : ℕ} {v : Fin s → K'} (hV : IsPureTranscendentalBy i v) {b : Fin s}
    {τ₁ : PowerSeriesHom k K' Unit} (h₁ : IsTorusOfVariable i v b τ₁) : IsConstantCoeffSection τ₁ := by
  refine isConstantCoeffSection_of_adjoin_eq_top _ hV.2 τ₁ (fun c => by rw [← i.commutes c, h₁.1, constantCoeff_C]) ?_
  rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
  · rw [h₁.1, constantCoeff_C]
  · rw [h₁.2]
    split_ifs <;> simp

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExtensionFixingPresentations
