import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.BoundedOnPolydiscRescale
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussBoundRules
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ σ' : Type}

theorem isBoundedOnPolydisc_compExpansion_iff {w : SeminormPoint k K} {ρ : σ → ℝ} {ρ' : σ' → ℝ} (τ₁ : K → MvPowerSeries σ K)
    (τ₂ : K → MvPowerSeries σ' K) {f : K} {t : ℝ} : IsBoundedOnPolydisc w (Sum.elim ρ ρ') (compExpansion τ₁ τ₂ f) t ↔
    ∀ d e, coeff d (τ₁ (coeff e (τ₂ f))) ∈ w.R ∧
      w.v (coeff d (τ₁ (coeff e (τ₂ f)))) * radiusPow ρ d * radiusPow ρ' e ≤ t := by
  have hc : ∀ D : σ ⊕ σ' →₀ ℕ, coeff D (compExpansion τ₁ τ₂ f) =
      coeff (Finsupp.sumFinsuppEquivProdFinsupp D).1
        (τ₁ (coeff (Finsupp.sumFinsuppEquivProdFinsupp D).2 (τ₂ f))) := fun D => rfl
  constructor
  · rintro ⟨h1, h2⟩ d e
    have a1 := h1 (Finsupp.sumFinsuppEquivProdFinsupp.symm (d, e))
    have a2 := h2 (Finsupp.sumFinsuppEquivProdFinsupp.symm (d, e))
    rw [hc, Equiv.apply_symm_apply] at a1
    rw [hc, radiusPow_sumElim, Equiv.apply_symm_apply, ← mul_assoc] at a2
    exact ⟨a1, a2⟩
  · intro h
    refine ⟨fun D => ?_, fun D => ?_⟩
    · rw [hc]
      exact (h _ _).1
    · rw [hc, radiusPow_sumElim, ← mul_assoc]
      exact (h _ _).2

theorem isBoundedOnPolydisc_compExpansion {w : SeminormPoint k K} {ρ : σ → ℝ} {ρ' : σ' → ℝ} {τ₁ : K → MvPowerSeries σ K}
    {τ₂ : K → MvPowerSeries σ' K} {f : K} {t : ℝ} (hρ' : ∀ i, 0 ≤ ρ' i) (h1 : IsInvariantUnderPolydisc w ρ τ₁)
    (h2 : IsBoundedOnPolydisc w ρ' (τ₂ f) t) : IsBoundedOnPolydisc w (Sum.elim ρ ρ') (compExpansion τ₁ τ₂ f) t := by
  rw [isBoundedOnPolydisc_compExpansion_iff]
  intro d e
  have hb := h1 _ (h2.1 e)
  refine ⟨hb.1 d, ?_⟩
  calc _ ≤ w.v (coeff e (τ₂ f)) * radiusPow ρ' e :=
        mul_le_mul_of_nonneg_right (hb.2 d) (radiusPow_nonneg hρ' e)
    _ ≤ t := h2.2 e

theorem isInvariantUnderUnitPolydisc_wordExpansion {w : SeminormPoint k K} : ∀ (l : List (LocalPresentation k K)), (∀ p ∈ l, IsInvariantUnderUnitPolydisc w p.τ) → IsInvariantUnderUnitPolydisc w (wordExpansion l).τ
  | [], _ => by
    intro f hf
    exact isBoundedOnPolydisc_C hf
  | p :: l, h => by
    intro f hf
    have ih := isInvariantUnderUnitPolydisc_wordExpansion l (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have hp := h p (by simp)
    have := isBoundedOnPolydisc_compExpansion (fun _ => zero_le_one) hp (ih f hf)
    have e : (Sum.elim (fun _ : Fin p.N => (1:ℝ)) (fun _ : (wordExpansion l).σ => (1:ℝ))) =
        fun _ => 1 := by
      funext x
      cases x <;> rfl
    rw [e] at this
    exact this

theorem isBoundedOnPolydisc_scale_of_vanishing {w : SeminormPoint k K} {ρ : σ → ℝ} {ρ' : σ' → ℝ} {F : MvPowerSeries (σ ⊕ σ') K}
    {t c : ℝ}
    (hρ : ∀ i, 0 ≤ ρ i) (hρ' : ∀ i, 0 ≤ ρ' i) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hF : IsBoundedOnPolydisc w (Sum.elim ρ ρ') F t)
    (hz : ∀ d, (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0 → coeff d F = 0) :
    IsBoundedOnPolydisc w (Sum.elim ρ fun i => c * ρ' i) F (c * t) := by
  have ht := (toFun_constantCoeff_le_of_isBoundedOnPolydisc hF).2
  refine ⟨hF.1, fun D => ?_⟩
  by_cases h : (Finsupp.sumFinsuppEquivProdFinsupp D).2 = 0
  · rw [hz D h, toFun_zero, zero_mul]
    exact mul_nonneg hc0 ht
  · have hdeg : (Finsupp.sumFinsuppEquivProdFinsupp D).2.degree ≠ 0 :=
      fun h' => h ((Finsupp.degree_eq_zero_iff _).1 h')
    have hcp := pow_le_of_le_one hc0 hc1 hdeg
    have e1 : radiusPow (fun i => c * ρ' i) (Finsupp.sumFinsuppEquivProdFinsupp D).2 =
        c ^ (Finsupp.sumFinsuppEquivProdFinsupp D).2.degree *
          radiusPow ρ' (Finsupp.sumFinsuppEquivProdFinsupp D).2 := by
      rw [← radiusPow_const_eq_pow_degree]
      exact radiusPow_mul _ _ _
    have h0 := hF.2 D
    rw [radiusPow_sumElim] at h0
    rw [radiusPow_sumElim, e1]
    calc w.v (coeff D F) * (radiusPow ρ (Finsupp.sumFinsuppEquivProdFinsupp D).1 *
          (c ^ (Finsupp.sumFinsuppEquivProdFinsupp D).2.degree *
            radiusPow ρ' (Finsupp.sumFinsuppEquivProdFinsupp D).2))
        = c ^ (Finsupp.sumFinsuppEquivProdFinsupp D).2.degree * (w.v (coeff D F) *
          (radiusPow ρ (Finsupp.sumFinsuppEquivProdFinsupp D).1 *
            radiusPow ρ' (Finsupp.sumFinsuppEquivProdFinsupp D).2)) := by ring
      _ ≤ c * t := mul_le_mul hcp h0
          (mul_nonneg (w.nonneg _) (mul_nonneg (radiusPow_nonneg hρ _) (radiusPow_nonneg hρ' _))) hc0

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussBoundRules
