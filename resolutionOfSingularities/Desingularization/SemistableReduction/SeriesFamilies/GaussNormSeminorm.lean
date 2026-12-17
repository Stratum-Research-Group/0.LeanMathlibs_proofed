import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.GaussNormMul
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.GaussNorm
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem forall_isNonarchimedeanMulSeminorm_toFun : ∀ {K : Type u} [Field K] [Algebra k K] {w : Desingularization.LogRegularModels.SeminormPoint k K} {R : Subalgebra k K}, w.HasCenter R → IsNonarchimedeanMulSeminorm R w.v :=
  fun hw => isNonarchimedeanMulSeminorm_toFun_of_hasCenter hw

theorem le_of_mem_span_or_integralClosure_forall_field : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {ν : K → ℝ} {S : Set K} {t : ℝ}, IsNonarchimedeanMulSeminorm R ν → S ⊆ R → 0 ≤ t →
    (∀ s ∈ S, ν s ≤ t) → (∀ f ∈ Desingularization.LogRegularModels.spanIn R S, ν f ≤ t) ∧ ∀ f ∈ Desingularization.LogRegularModels.integralClosureIdeal R S, f ∈ R → ν f ≤ t :=
  fun h hS ht hb => le_of_mem_span_or_integralClosure h hS ht hb

theorem gaussNorm_bounds_forall_field : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {R : Subalgebra k K} {ν : K → ℝ} {F : MvPowerSeries σ K}, IsNonarchimedeanMulSeminorm R ν →
    HasCoeffsIn R F → (∀ d, ν (coeff d F) ≤ gaussNorm ν F) ∧ gaussNorm ν F ≤ 1 ∧ 0 ≤ gaussNorm ν F :=
  fun h hF => gaussNorm_bounds h hF

theorem exists_gaussNorm_eq_coeff_forall_field : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {R : Subalgebra k K} {ν : K → ℝ} {F : MvPowerSeries σ K},
    IsNoetherianRing R → IsNonarchimedeanMulSeminorm R ν → HasCoeffsIn R F → ∃ d, gaussNorm ν F = ν (coeff d F) :=
  fun hN h hF => exists_gaussNorm_eq_coeff hN h hF

theorem gaussNorm_mul_and_add_le_forall_field : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] {R : Subalgebra k K} {ν : K → ℝ} {F G : MvPowerSeries σ K},
    IsNoetherianRing R → IsNonarchimedeanMulSeminorm R ν → HasCoeffsIn R F → HasCoeffsIn R G →
    gaussNorm ν (F * G) = gaussNorm ν F * gaussNorm ν G ∧ gaussNorm ν (F + G) ≤ max (gaussNorm ν F) (gaussNorm ν G) :=
  fun hN h hF hG => gaussNorm_mul_and_add_le hN h hF hG

theorem isNonarchimedeanMulSeminorm_gaussNorm_comp_forall_field : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] {R : Subalgebra k K} {ν : K → ℝ} (τ : SeriesAlgHom k K σ),
    IsNoetherianRing R → IsNonarchimedeanMulSeminorm R ν → PreservesCoeffs τ R → IsNonarchimedeanMulSeminorm R fun f => gaussNorm ν (τ f) :=
  fun τ hN h hk => isNonarchimedeanMulSeminorm_gaussNorm_comp τ hN h hk

theorem gaussNorm_le_iff_coeffSpan_le_forall_field : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {R : Subalgebra k K} {ν : K → ℝ} (τ : K → MvPowerSeries σ K) {I : Set K} {t : ℝ},
    IsNonarchimedeanMulSeminorm R ν → PreservesCoeffs τ R → I ⊆ R → 0 ≤ t → ((∀ f ∈ I, gaussNorm ν (τ f) ≤ t) ↔ ∀ g ∈ coeffSpan R τ I, ν g ≤ t) :=
  by intro K _ _ σ R ν τ I t h hk hI ht; exact gaussNorm_le_iff_coeffSpan_le τ h hk hI ht

theorem gaussNorm_compExpand_forall_field : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} {R : Subalgebra k K} {ν : K → ℝ} (τ₁ : K → MvPowerSeries σ K)
    (τ₂ : K → MvPowerSeries σ' K), IsNonarchimedeanMulSeminorm R ν → PreservesCoeffs τ₁ R → PreservesCoeffs τ₂ R → ∀ f ∈ R,
    gaussNorm ν (compExpand τ₁ τ₂ f) = gaussNorm (fun g => gaussNorm ν (τ₁ g)) (τ₂ f) :=
  fun τ₁ τ₂ h h1 h2 f hf => gaussNorm_compExpand τ₁ τ₂ h h1 h2 f hf

theorem gaussNorm_eq_of_mapsToUnitMultiple_forall_field : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {R : Subalgebra k K} {ν : K → ℝ} {τ : K → MvPowerSeries σ K} {m : K},
    IsNonarchimedeanMulSeminorm R ν → m ∈ R → MapsToUnitMultiple R τ m → gaussNorm ν (τ m) = ν m :=
  fun h hm hs => gaussNorm_eq_of_mapsToUnitMultiple h hm hs

end Desingularization.SemistableReduction.BallFamilies.GaussNorm
