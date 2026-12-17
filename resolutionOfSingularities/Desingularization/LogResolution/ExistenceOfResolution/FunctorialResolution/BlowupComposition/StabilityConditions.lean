import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CompositeBlowups
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.FiniteOverBlowup.EventualFiniteness
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.LocallyPrincipalNonZeroDivisor
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupComp
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupComposition.StabilityConditions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupComposition.ComapKernelOfPowMulEq : Prop :=
  ∀ (X W₁ : Scheme.{u}) [IsNoetherian X] (π₁ : W₁ ⟶ X) (I : X.IdealSheafData) (J : W₁.IdealSheafData),
    IsReduced X → IsNowhereDense (I.support : Set X) → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π₁ I →
    ∃ d₀ : ℕ, ∀ d ≥ d₀, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J d).comap π₁ = (I.comap π₁) ^ d * J

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupComposition.LocallyPrincipalComapOfBlowup : Prop :=
  ∀ (S W : Scheme.{u}) (π : W ⟶ S) (J L : S.IdealSheafData), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π J →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor L → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (L.comap π)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupComposition.KernelOfPowMulStable : Prop :=
  ∀ (X W₁ : Scheme.{u}) [IsNoetherian X] (π₁ : W₁ ⟶ X) (I : X.IdealSheafData) (J : W₁.IdealSheafData),
    IsReduced X → IsNowhereDense (I.support : Set X) → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π₁ I →
    ∃ d₀ : ℕ, ∀ d ≥ d₀, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J (d + 1) = I * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J d

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupComposition.isLocallyPrincipal_comap_left_of_mul {X T : Scheme.{u}} (g : T ⟶ X) (A B : X.IdealSheafData)
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor ((A * B).comap g)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (A.comap g) := by
  intro w
  obtain ⟨V, a, _, hw, -, -, ha, hA⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.FiniteOverBlowup.exists_affine_principal_generators g (𝟙 T) A (A * B) B h
    (by rwa [Category.id_comp]) le_rfl rfl w
  exact ⟨V, a, hw, ha, hA⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupComposition.blowup_comp_of_comap_of_locally_principal_of_stable (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupComposition.ComapKernelOfPowMulEq.{u}) (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupComposition.LocallyPrincipalComapOfBlowup.{u}) (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupComposition.KernelOfPowMulStable.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CompositeOfBlowupsIsBlowup.{u} := by
  intro X W₁ W₂ _ π₁ π₂ I J hred hI _ h₁ h₂
  obtain ⟨d₁, hd₁⟩ := hP X W₁ π₁ I J hred hI h₁
  obtain ⟨d₂, hd₂⟩ := hM X W₁ π₁ I J hred hI h₁
  refine ⟨max d₁ d₂ + 1, fun d hd => ?_⟩
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have hKe : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J (e + 1) = I * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J e := hd₂ e (by omega)
  have hKp : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J (e + 1)).comap π₁ = (I.comap π₁) ^ (e + 1) * J := hd₁ (e + 1) (by omega)
  have hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (I.comap π₁) := h₁.1
  show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong (π₂ ≫ π₁) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J (e + 1))
  refine ⟨?_, fun T g hg => ?_⟩
  · rw [Scheme.IdealSheafData.comap_comp, hKp, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul,
      _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isLocallyPrincipalNonZeroDivisor_mul (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isLocallyPrincipalNonZeroDivisor_pow (hE W₁ W₂ π₂ J _ h₂ hL) _) h₂.1
  · have hIg : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (I.comap g) :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupComposition.isLocallyPrincipal_comap_left_of_mul g I (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J e) (by rw [← hKe]; exact hg)
    obtain ⟨k₁, hk₁, hu₁⟩ := h₁.2 T g hIg
    have hJ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (J.comap k₁) := by
      have h0 := hg
      rw [← hk₁, Scheme.IdealSheafData.comap_comp, hKp, mul_comm] at h0
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupComposition.isLocallyPrincipal_comap_left_of_mul k₁ J _ h0
    obtain ⟨k₂, hk₂, hu₂⟩ := h₂.2 T k₁ hJ'
    refine ⟨k₂, show k₂ ≫ π₂ ≫ π₁ = g by rw [← Category.assoc, hk₂, hk₁], fun h hh => ?_⟩
    have : h ≫ π₂ = k₁ := hu₁ _ (show (h ≫ π₂) ≫ π₁ = g by rw [Category.assoc]; exact hh)
    exact hu₂ _ this

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupComposition.StabilityConditions
