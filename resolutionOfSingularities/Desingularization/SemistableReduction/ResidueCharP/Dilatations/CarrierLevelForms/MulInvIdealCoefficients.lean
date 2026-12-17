import Desingularization.SemistableReduction.SncBlowups.MulInvIdealCoeffs
import Desingularization.SemistableReduction.SncBlowups.JacobianCriterionDefs
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.DeltaIdealStable

variable {kk K' : Type u} [Field kk] [Field K'] [Algebra kk K']

theorem hasCoeffsIn_mulInvIdeal_of_coeff_mul_mem {σ : Type} (τ' : K' →ₐ[kk] MvPowerSeries σ K') (h0' : ∀ f, constantCoeff (τ' f) = f) {S : Subalgebra kk K'}
    (hS : ∀ f ∈ S, Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn (S : Set K') (τ' f)) {Δ : Set K'} (u : MvPowerSeries σ K') (hu0 : constantCoeff u = 1)
    (hη : ∀ δ ∈ Δ, ∀ d, coeff d (τ' δ * u) ∈ Δ) :
    ∀ f ∈ Desingularization.SemistableReduction.SingularLocusIdeals.mulInvIdeal S Δ, Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn (Desingularization.SemistableReduction.SingularLocusIdeals.mulInvIdeal S Δ) (τ' f) := by
  classical
  have huinv : u * u⁻¹ = 1 := MvPowerSeries.mul_inv_cancel u (by rw [hu0]; exact one_ne_zero)
  have hgen : ∀ z : K', (∀ δ' ∈ Δ, z * δ' ∈ S) → ∀ δ ∈ Δ, Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn (Desingularization.SemistableReduction.SingularLocusIdeals.mulInvIdeal S Δ) (τ' (z * δ)) := by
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
          have : p.2 = 0 := by
            have := hp; rw [h] at this; exact add_eq_left.1 this
          exact Prod.ext h this
        exact ih p.1 hlt _ (hη δ' hδ' p.2)
      simpa using S.sub_mem htot hrest
    intro δ hδ d
    rw [hfac, coeff_mul]
    exact (Submodule.span S _).sum_mem fun p _ => Submodule.subset_span ⟨_, hη δ hδ p.2, _, hζ p.1, rfl⟩
  intro f hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨δ, hδ, z, hz, rfl⟩ := hx
    exact hgen z hz δ hδ
  | zero => intro d; rw [map_zero, map_zero]; exact (Submodule.span S _).zero_mem
  | add x x' _ _ hx hx' => intro d; rw [map_add, map_add]; exact (Submodule.span S _).add_mem (hx d) (hx' d)
  | smul a x _ hx =>
    intro d
    rw [show (a • x : K') = (a : K') * x from rfl, map_mul, coeff_mul]
    exact (Submodule.span S _).sum_mem fun p _ =>
      (Submodule.span S _).smul_mem (⟨_, hS _ a.2 p.1⟩ : S) (hx p.2)

end Desingularization.SemistableReduction.LevelIdeals.DeltaIdealStable
