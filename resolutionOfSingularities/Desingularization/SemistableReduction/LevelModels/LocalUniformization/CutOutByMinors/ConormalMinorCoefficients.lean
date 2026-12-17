import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.ConormalMinorDeterminants
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.MinorProductIsStable
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem mul_mem_of_mem_closure {S : Subalgebra vk.integer K'} {Δ : Set K'} {w : K'} (hw : ∀ δ' ∈ Δ, w * δ' ∈ S)
    {x : K'} (hx : x ∈ AddSubmonoid.closure Δ) : w * x ∈ S := by
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx => exact hw x hx
  | zero => rw [mul_zero]; exact S.zero_mem
  | add x y _ _ hx hy => rw [mul_add]; exact S.add_mem hx hy

theorem mul_mem_mulInvSpan_of_mem_closure {S : Subalgebra vk.integer K'} {Δ : Set K'} {w : K'} (hw : ∀ δ' ∈ Δ, w * δ' ∈ S)
    {x : K'} (hx : x ∈ AddSubmonoid.closure Δ) : w * x ∈ mulInvSpan S Δ := by
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, w, hw, rfl⟩
  | zero => rw [mul_zero]; exact (Submodule.span S _).zero_mem
  | add x y _ _ hx hy => rw [mul_add]; exact (Submodule.span S _).add_mem hx hy

theorem hasCoeffsIn_mulInvSpan_conormalMinors {ξ : Subalgebra vk.integer K} (ρ : ξ →ₐ[vk.integer] K') {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K)
    (τ' : K' →ₐ[k] MvPowerSeries σ K') {c : ℕ} {y : Fin c → K} {I : Set K} {S : Subalgebra vk.integer K'}
    (h0 : ∀ f, constantCoeff (τ f) = f) (h0' : ∀ f, constantCoeff (τ' f) = f)
    (hξ : ∀ (f : ξ) d, coeff d (τ f) ∈ ξ) (hρ : ∀ (f : ξ) d, coeff d (τ' (ρ f)) = ρ ⟨_, hξ f d⟩)
    (hy : nonunitsIn ξ = span ξ (Set.range y)) (hS : ∀ f ∈ S, HasCoeffsIn S (τ' f))
    (hN : ∀ f ∈ nonunitsIn ξ, HasCoeffsIn (nonunitsIn ξ) (τ f)) (hII : ∀ f ∈ I, HasCoeffsIn I (τ f)) :
    ∀ f ∈ mulInvSpan S (conormalMinors ρ y I), HasCoeffsIn (mulInvSpan S (conormalMinors ρ y I)) (τ' f) := by
  classical
  obtain ⟨U, hU, hU0⟩ := exists_coeff_eq_sum_mul_generators τ hy h0 hN
  have hu0 := constantCoeff_det_residueCoeffMatrix ρ U hU0
  have hη := fun δ (hδ : δ ∈ conormalMinors ρ y I) d => coeff_mul_det_mem_closure_conormalMinors ρ τ τ' hξ hρ U hU hII hδ d
  set u := (residueCoeffMatrix ρ U).det with hu
  set Δ := conormalMinors ρ y I with hΔ
  have huinv : u * u⁻¹ = 1 := MvPowerSeries.mul_inv_cancel u (by rw [hu0]; exact one_ne_zero)
  have hgen : ∀ z : K', (∀ δ' ∈ Δ, z * δ' ∈ S) → ∀ δ ∈ Δ, HasCoeffsIn (mulInvSpan S Δ) (τ' (z * δ)) := by
    intro z hz
    have hfac : ∀ δ', τ' (z * δ') = (τ' z * u⁻¹) * (τ' δ' * u) := fun δ' => by
      rw [map_mul]
      calc τ' z * τ' δ' = τ' z * τ' δ' * (u * u⁻¹) := by rw [huinv, mul_one]
        _ = _ := by ring
    have hζ : ∀ d, ∀ δ' ∈ Δ, coeff d (τ' z * u⁻¹) * δ' ∈ S := by
      intro d
      induction d using WellFoundedLT.induction with
      | _ d ih =>
      intro δ' hδ'
      have htot := hS _ (hz δ' hδ') d
      rw [hfac, coeff_mul, ← Finset.add_sum_erase _ _ (show (d, 0) ∈ Finset.HasAntidiagonal.antidiagonal d from
        Finset.HasAntidiagonal.mem_antidiagonal.2 (add_zero d))] at htot
      have h00 : coeff 0 (τ' δ' * u) = δ' := by
        rw [coeff_zero_eq_constantCoeff_apply, map_mul, h0', hu0, mul_one]
      rw [h00] at htot
      have hrest : ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal d).erase (d, 0),
          coeff p.1 (τ' z * u⁻¹) * coeff p.2 (τ' δ' * u) ∈ S := by
        refine S.sum_mem fun p hp => ?_
        obtain ⟨hne, hp⟩ := Finset.mem_erase.1 hp
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        have hlt : p.1 < d := by
          refine lt_of_le_of_ne (hp ▸ le_self_add) fun h => hne ?_
          have h2 : p.2 = 0 := by
            have h3 := hp
            rw [h] at h3
            exact add_eq_left.1 h3
          exact Prod.ext h h2
        exact mul_mem_of_mem_closure (ih p.1 hlt) (hη δ' hδ' p.2)
      simpa using S.sub_mem htot hrest
    intro δ hδ d
    rw [hfac, coeff_mul]
    exact (Submodule.span S _).sum_mem fun p _ => mul_mem_mulInvSpan_of_mem_closure (hζ p.1) (hη δ hδ p.2)
  intro f hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨δ, hδ, z, hz, rfl⟩ := hx
    exact hgen z hz δ hδ
  | zero =>
    intro d
    rw [map_zero, map_zero]
    exact (Submodule.span S _).zero_mem
  | add x x' _ _ hx hx' =>
    intro d
    rw [map_add, map_add]
    exact (Submodule.span S _).add_mem (hx d) (hx' d)
  | smul a x _ hx =>
    intro d
    rw [show (a • x : K') = (a : K') * x from rfl, map_mul, coeff_mul]
    exact (Submodule.span S _).sum_mem fun p _ =>
      (Submodule.span S _).smul_mem (⟨_, hS _ a.2 p.1⟩ : S) (hx p.2)

end
end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.MinorProductIsStable
