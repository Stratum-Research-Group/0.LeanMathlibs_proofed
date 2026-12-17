import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.GaussNormMultiplicative
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussNorms

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras

universe u

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem forall_isNonarchimedeanMulSeminorm_toFun : ∀ {K : Type u} [Field K] [Algebra k K] {w : SeminormPoint k K} {R : Subalgebra k K}, w.HasCenterOn R → IsNonarchimedeanMulSeminorm R w.v :=
  fun hw => isNonarchimedeanMulSeminorm_toFun hw

theorem forall_apply_le_of_mem_spanIn_or_integralClosureIdeal : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {ν : K → ℝ} {S : Set K} {t : ℝ}, IsNonarchimedeanMulSeminorm R ν → S ⊆ R → 0 ≤ t →
    (∀ s ∈ S, ν s ≤ t) → (∀ f ∈ spanIn R S, ν f ≤ t) ∧ ∀ f ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R S, f ∈ R → ν f ≤ t :=
  fun h hS ht hb => apply_le_of_mem_spanIn_or_integralClosureIdeal h hS ht hb

theorem forall_coeff_le_gaussNorm_and_le_one : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {R : Subalgebra k K} {ν : K → ℝ} {F : MvPowerSeries σ K}, IsNonarchimedeanMulSeminorm R ν →
    HasCoeffsIn R F → (∀ d, ν (coeff d F) ≤ gaussNorm ν F) ∧ gaussNorm ν F ≤ 1 ∧ 0 ≤ gaussNorm ν F :=
  fun h hF => coeff_le_gaussNorm_and_le_one h hF

theorem forall_exists_gaussNorm_eq_coeff : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {R : Subalgebra k K} {ν : K → ℝ} {F : MvPowerSeries σ K},
    IsNoetherianRing R → IsNonarchimedeanMulSeminorm R ν → HasCoeffsIn R F → ∃ d, gaussNorm ν F = ν (coeff d F) :=
  fun hN h hF => exists_gaussNorm_eq_coeff hN h hF

theorem gaussNorm_mul_and_add_le : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] {R : Subalgebra k K} {ν : K → ℝ} {F G : MvPowerSeries σ K},
    IsNoetherianRing R → IsNonarchimedeanMulSeminorm R ν → HasCoeffsIn R F → HasCoeffsIn R G →
    gaussNorm ν (F * G) = gaussNorm ν F * gaussNorm ν G ∧ gaussNorm ν (F + G) ≤ max (gaussNorm ν F) (gaussNorm ν G) :=
  fun hN h hF hG => gaussNorm_mul_and_gaussNorm_add_le hN h hF hG

theorem isNonarchimedeanMulSeminorm_gaussNorm_comp : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] {R : Subalgebra k K} {ν : K → ℝ} (τ : PowerSeriesHom k K σ),
    IsNoetherianRing R → IsNonarchimedeanMulSeminorm R ν → Preserves τ R → IsNonarchimedeanMulSeminorm R fun f => gaussNorm ν (τ f) :=
  fun τ hN h hk => isNonarchimedeanMulSeminorm_gaussNorm_comp_of_preserves τ hN h hk

theorem forall_gaussNorm_le_iff_coeffSpan_le : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {R : Subalgebra k K} {ν : K → ℝ} (τ : K → MvPowerSeries σ K) {I : Set K} {t : ℝ},
    IsNonarchimedeanMulSeminorm R ν → Preserves τ R → I ⊆ R → 0 ≤ t → ((∀ f ∈ I, gaussNorm ν (τ f) ≤ t) ↔ ∀ g ∈ coeffSpan R τ I, ν g ≤ t) := by
  intro K _ _ σ R ν τ I t h hk hI ht
  exact gaussNorm_le_iff_coeffSpan_le τ h hk hI ht

theorem forall_gaussNorm_compExpansion : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} {R : Subalgebra k K} {ν : K → ℝ} (τ₁ : K → MvPowerSeries σ K)
    (τ₂ : K → MvPowerSeries σ' K), IsNonarchimedeanMulSeminorm R ν → Preserves τ₁ R → Preserves τ₂ R → ∀ f ∈ R,
    gaussNorm ν (compExpansion τ₁ τ₂ f) = gaussNorm (fun g => gaussNorm ν (τ₁ g)) (τ₂ f) :=
  fun τ₁ τ₂ h h1 h2 f hf => gaussNorm_compExpansion τ₁ τ₂ h h1 h2 f hf

theorem forall_gaussNorm_eq_of_isUnitMultiple : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {R : Subalgebra k K} {ν : K → ℝ} {τ : K → MvPowerSeries σ K} {m : K},
    IsNonarchimedeanMulSeminorm R ν → m ∈ R → IsUnitMultiple R τ m → gaussNorm ν (τ m) = ν m :=
  fun h hm hs => gaussNorm_eq_of_isUnitMultiple h hm hs

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussNorms
