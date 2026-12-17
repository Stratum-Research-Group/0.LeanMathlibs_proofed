import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.UnitInverseCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.UnitsWithCoeffsIn
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem hasCoeffsIn_one (z : Subalgebra vk.integer K) {σ : Type} : HasCoeffsIn (z : Set K) (1 : MvPowerSeries σ K) :=
  (hasCoeffsIn_iff_exists_map z _).2 ⟨1, map_one _⟩

def unitsWithCoeffsIn (z : Subalgebra vk.integer K) (σ : Type) : Subgroup (MvPowerSeries σ K)ˣ where
  carrier := {x | HasCoeffsIn (z : Set K) (x : MvPowerSeries σ K) ∧
    HasCoeffsIn (z : Set K) ((x⁻¹ : (MvPowerSeries σ K)ˣ) : MvPowerSeries σ K)}
  mul_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨?_, ?_⟩
    · rw [Units.val_mul]; exact hasCoeffsIn_mul z hx hy
    · rw [mul_inv_rev, Units.val_mul]; exact hasCoeffsIn_mul z hy' hx'
  one_mem' := by
    refine ⟨?_, ?_⟩
    · rw [Units.val_one]; exact hasCoeffsIn_one z
    · rw [inv_one, Units.val_one]; exact hasCoeffsIn_one z
  inv_mem' := by
    rintro x ⟨hx, hx'⟩
    exact ⟨hx', by rw [inv_inv]; exact hx⟩

theorem hasCoeffsIn_of_isLogTranslation (hTP : CommutativeAlgebra.LogCharts.TaylorMapExistsUnique vk) {π : IdealSheaf vk K} {z : Subalgebra vk.integer K} (hz : IsPoint z)
    (c : LogCoordinates z (π z)) (τ : K →ₐ[k] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K)
    (h0 : ∀ f, constantCoeff (τ f) = f) (hT : IsLogTranslation c 1 τ) : ∀ f ∈ z, HasCoeffsIn (z : Set K) (τ f) := by
  obtain ⟨τ', h0', hT', hk⟩ := (hTP K π z hz c).1 1
  have he := (hTP K π z hz c).2 τ τ' h0 h0' (fun i => by rw [hT.1 i, hT'.1 i])
    (fun i => by rw [hT.2.1 i, hT'.2.1 i]) (fun i => by rw [hT.2.2 i, hT'.2.2 i])
  rw [he]
  exact hk z.one_mem

theorem exists_eq_C_mul_of_mem_monomials (hMonomialEqUnitMulTerm : CommutativeAlgebra.LogCharts.MonomialEqUnitMulTerm vk) (hTP : CommutativeAlgebra.LogCharts.TaylorMapExistsUnique vk) {π : IdealSheaf vk K} {z : Subalgebra vk.integer K}
    (hz : IsPoint z) (c : LogCoordinates z (π z)) (τ : K →ₐ[k] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K)
    (h0 : ∀ f, constantCoeff (τ f) = f) (hT : IsLogTranslation c 1 τ) {μ : K} (hμ : μ ∈ monomials π z) :
    ∃ u, HasCoeffsIn (z : Set K) u ∧ τ μ = C μ * u := by
  have hkeep := hasCoeffsIn_of_isLogTranslation hTP hz c τ h0 hT
  let σ := Fin c.r ⊕ Fin c.c ⊕ Fin c.d
  let H := unitsWithCoeffsIn z σ
  let φ : Kˣ →* (MvPowerSeries σ K)ˣ := Units.map (τ.toRingHom : K →* MvPowerSeries σ K) *
    (Units.map ((C : K →+* MvPowerSeries σ K) : K →* MvPowerSeries σ K))⁻¹
  have hφ : ∀ x : Kˣ, ((φ x : (MvPowerSeries σ K)ˣ) : MvPowerSeries σ K) = τ x * C ((x⁻¹ : Kˣ) : K) := by
    intro x
    simp [φ]
  have hCC : ∀ x : Kˣ, (C (x : K) : MvPowerSeries σ K) * C ((x⁻¹ : Kˣ) : K) = 1 := by
    intro x
    rw [← map_mul, Units.mul_inv, map_one]
  have he : ∀ i, φ (c.e i) ∈ H := by
    intro i
    have hv : ((φ (c.e i) : (MvPowerSeries σ K)ˣ) : MvPowerSeries σ K) =
        1 + C 1 * X (Sum.inl i) := by
      rw [hφ, hT.1 i]
      calc (C (c.e i : K) * (1 + C 1 * X (Sum.inl i)) * C ((c.e i)⁻¹ : Kˣ).1 : MvPowerSeries σ K)
          = (1 + C 1 * X (Sum.inl i)) * (C (c.e i : K) * C ((c.e i)⁻¹ : Kˣ).1) := by ring
        _ = 1 + C 1 * X (Sum.inl i) := by rw [hCC, mul_one]
    have hc1 : HasCoeffsIn (z : Set K) (1 + C 1 * X (Sum.inl i) : MvPowerSeries σ K) :=
      (hasCoeffsIn_iff_exists_map z _).2 ⟨1 + C 1 * X (Sum.inl i), by
        rw [RingHom.map_add, map_one, map_mul, MvPowerSeries.map_C, map_one, MvPowerSeries.map_X]⟩
    refine ⟨by rw [hv]; exact hc1, ?_⟩
    obtain ⟨w, hw, hw1⟩ := exists_hasCoeffsIn_mul_eq_one_of_constantCoeff z hc1 (by simp)
    rw [← hv] at hw1
    rw [Units.inv_eq_of_mul_eq_one_right hw1]
    exact hw
  obtain ⟨q, -, hq0, hu⟩ := hMonomialEqUnitMulTerm K π z hz c μ hμ
  let E : Kˣ := ∏ i, c.e i ^ q.2 i
  have hEm : monomialTerm c.e q = algebraMap k K q.1 * (E : K) := rfl
  have hE : φ E ∈ H := by
    show φ (∏ i, c.e i ^ q.2 i) ∈ H
    rw [map_prod]
    exact Subgroup.prod_mem _ fun i _ => by rw [map_zpow]; exact Subgroup.zpow_mem _ (he i) _
  set P : MvPowerSeries σ K := ((φ E : (MvPowerSeries σ K)ˣ) : MvPowerSeries σ K) with hP
  have hτE : τ (E : K) = C (E : K) * P := by
    rw [hP, hφ]
    calc τ (E : K) = τ (E : K) * (C (E : K) * C ((E⁻¹ : Kˣ) : K)) := by rw [hCC, mul_one]
      _ = C (E : K) * (τ (E : K) * C ((E⁻¹ : Kˣ) : K)) := by ring
  have hs0 : algebraMap k K q.1 ≠ 0 := fun h => hq0 ((_root_.map_eq_zero _).1 h)
  have hτs : τ (algebraMap k K q.1) = C (algebraMap k K q.1) := by
    rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply]
  rw [hEm] at hu
  set u0 := μ / (algebraMap k K q.1 * (E : K)) with hu0
  have hμe : μ = u0 * (algebraMap k K q.1 * (E : K)) := by
    rw [hu0, div_mul_cancel₀ _ (mul_ne_zero hs0 (Units.ne_zero E))]
  have hinv : (C u0 : MvPowerSeries σ K) * C u0⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hu.2.1, map_one]
  refine ⟨(C u0⁻¹ * τ u0) * P, hasCoeffsIn_mul z (hasCoeffsIn_C_mul z hu.2.2 (hkeep u0 hu.1)) hE.1, ?_⟩
  rw [hμe, map_mul, map_mul, hτE, hτs, map_mul, map_mul]
  linear_combination (-(C (algebraMap k K q.1) * C (E : K) * τ u0 * P)) * hinv

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.UnitsWithCoeffsIn
