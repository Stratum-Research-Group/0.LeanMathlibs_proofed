import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.GaussNormAndCarriers
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IdealSheafAndIntegralClosureProperties
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CoefficientLifting
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

theorem hasCoeffsIn_mul {R : Subalgebra k K} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F)
    (hG : HasCoeffsIn (R : Set K) G) : HasCoeffsIn (R : Set K) (F * G) := by
  classical
  intro d
  rw [MvPowerSeries.coeff_mul]
  exact Subalgebra.sum_mem _ fun p _ => Subalgebra.mul_mem _ (hF _) (hG _)

theorem hasCoeffsIn_spanIn_mul {R : Subalgebra k K} {T : Set K} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F)
    (hG : HasCoeffsIn (spanIn R T) G) : HasCoeffsIn (spanIn R T) (F * G) := by
  classical
  intro d
  rw [MvPowerSeries.coeff_mul]
  refine Submodule.sum_mem _ fun p _ => ?_
  have e : coeff p.1 F * coeff p.2 G = (⟨_, hF p.1⟩ : R) • coeff p.2 G := rfl
  rw [e]
  exact Submodule.smul_mem _ _ (hG p.2)

theorem preserves_and_radius_mem_of_isAdaptedToChart {p : LocalPresentation k K} {A : Subalgebra k K} (h : p.IsAdaptedToChart A) : Preserves p.τ A ∧ p.T ∈ A :=
  ⟨h.2.1, h.1⟩

theorem hasCoeffsIn_spanIn_of_mem_spanIn (τ : PowerSeriesHom k K σ) {R : Subalgebra k K} {S T : Set K} (hR : Preserves τ R)
    (hS : ∀ f ∈ S, HasCoeffsIn (spanIn R T) (τ f)) : ∀ f ∈ spanIn R S, HasCoeffsIn (spanIn R T) (τ f) := by
  intro f hf
  change f ∈ Submodule.span R S at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => intro d; rw [map_zero, map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => intro d; rw [map_add, map_add]; exact Submodule.add_mem _ (hx d) (hy d)
  | smul a x _ hx => change HasCoeffsIn _ (τ ((a : K) * x)); rw [map_mul]; exact hasCoeffsIn_spanIn_mul (hR _ a.2) hx

theorem hasCoeffsIn_of_mem_adjoin (τ : PowerSeriesHom k K σ) {B : Subalgebra k K} {S : Set K}
    (hk : ∀ c : k, HasCoeffsIn (B : Set K) (τ (algebraMap k K c))) (h : ∀ f ∈ S, HasCoeffsIn (B : Set K) (τ f)) :
    ∀ f ∈ Algebra.adjoin k S, HasCoeffsIn (B : Set K) (τ f) := by
  intro f hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap r => exact hk r
  | add x y _ _ hx hy => intro d; rw [map_add, map_add]; exact B.add_mem (hx d) (hy d)
  | mul x y _ _ hx hy => rw [map_mul]; exact hasCoeffsIn_mul hx hy

theorem isUnitMultiple_of_isNormal (hIc : BirationalSubalgebras.IntegralClosureProperties k) (τ : PowerSeriesHom k K σ) {R : Subalgebra k K} {g : K} (hτ : IsConstantCoeffSection τ) (hR : IsNormal R)
    (hg0 : g ≠ 0) (h : HasCoeffsIn (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (spanIn R {g})) (τ g)) : IsUnitMultiple R τ g := by
  refine ⟨C g⁻¹ * τ g, fun d => ?_, ?_, ?_⟩
  · rw [MvPowerSeries.coeff_C_mul]
    have hd := h d
    rw [(hIc.span (R := R) (I := {g})).2.1, hIc.princ hR] at hd
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hd
    rw [← hr]
    have e : g⁻¹ * (r • g) = r := by
      change g⁻¹ * ((r : K) * g) = r
      field_simp
    rw [e]; exact r.2
  · rw [map_mul, constantCoeff_C, hτ g, inv_mul_cancel₀ hg0]
  · rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hg0, map_one, one_mul]

theorem preserves_of_isLocalizationOf (hA : PowerSeriesMapProperties k) (τ : PowerSeriesHom k K σ) {A R : Subalgebra k K} (hτ : IsConstantCoeffSection τ) (hk : Preserves τ A)
    (hl : IsLocalizationOf A R) : Preserves τ R := by
  intro x hx
  obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hl.2 x hx
  have hb0 : b ≠ 0 := hbU.2.1
  have hbR : HasCoeffsIn (R : Set K) (τ b) := fun d => hl.1 (hk b hb d)
  have hc : IsUnitIn R (constantCoeff (τ b)) := by rw [hτ b]; exact hbU
  obtain ⟨hinv, hmul⟩ := hA.coefIn_inv hbR hc
  have h1 : τ b * τ b⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hb0, map_one]
  have e : τ b⁻¹ = (τ b)⁻¹ := by
    calc τ b⁻¹ = (τ b * (τ b)⁻¹) * τ b⁻¹ := by rw [hmul, one_mul]
      _ = (τ b)⁻¹ * (τ b * τ b⁻¹) := by rw [mul_comm (τ b), mul_assoc]
      _ = _ := by rw [h1, mul_one]
  rw [div_eq_mul_inv, map_mul, e]
  exact hasCoeffsIn_mul (fun d => hl.1 (hk a ha d)) hinv

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CoefficientLifting
