import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.TaylorPartner
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberExtension
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {p : ℕ} [Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [CharP P p] [PerfectRing P p]

theorem partner_isIntegral (hFZ : FiniteZeros.{u}) (G : GlobalFrame p j P) (β : Fin j → G.O)
    (hj : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian fun m => (β m : series j P))) {H : Type u} [NormedField H] [IsUltrametricDist H]
    [CompleteSpace H] (T₁ : G.E →+* H) (hS : ∀ x, ‖T₁ x‖ = ‖x‖) {d : ℝ} {l : P} (hl0 : l ≠ 0)
    (hdl : d ≤ ‖l‖) (hl1 : ‖l‖ < 1) (e : Fin j → H) (he_le : ∀ m, ‖e m‖ ≤ d)
    (hzero : ∀ x, evalAt e (map T₁ (G.taylor (G.ψ (β x)))) = T₁ (G.ψ (β x))) :
    ∀ m, @_root_.IsIntegral G.E H _ _ T₁.toAlgebra (e m) := by
  have hπ : ‖G.ψ (algebraMap P G.O l)‖ = ‖l‖ := norm_psi_C G l
  have hπ0 : 0 < ‖G.ψ (algebraMap P G.O l)‖ := by rw [hπ]; exact norm_pos_iff.2 hl0
  have hπ1 : ‖G.ψ (algebraMap P G.O l)‖ < 1 := by rw [hπ]; exact hl1
  have hTπ : T₁ (G.ψ (algebraMap P G.O l)) ≠ 0 := by
    intro h
    have := hS (G.ψ (algebraMap P G.O l))
    rw [h, norm_zero] at this
    linarith
  have hz1 : ∀ m, ‖e m / T₁ (G.ψ (algebraMap P G.O l))‖ ≤ 1 := fun m => by
    rw [norm_div, hS, hπ]
    exact div_le_one_of_le₀ ((he_le m).trans hdl) (norm_nonneg _)
  have hzp : (fun m => T₁ (G.ψ (algebraMap P G.O l)) *
      (e m / T₁ (G.ψ (algebraMap P G.O l)))) = e := by
    funext m
    field_simp
  have hz' : ∀ m, ‖T₁ (G.ψ (algebraMap P G.O l)) * (e m / T₁ (G.ψ (algebraMap P G.O l)))‖ < 1 :=
    fun m => by
      rw [show T₁ (G.ψ (algebraMap P G.O l)) * (e m / T₁ (G.ψ (algebraMap P G.O l))) = e m from
        congrFun hzp m]
      exact (he_le m).trans_lt (hdl.trans_lt hl1)
  have hz0 : ∀ x, evalAt (fun m => e m / T₁ (G.ψ (algebraMap P G.O l)))
      (map T₁ (DerivationExpansions.equationSystem G β (G.ψ (algebraMap P G.O l)) x)) = 0 := fun x => by
    have h := DerivationExpansions.eval_system (β := β) (hS := hS) (G.ψ (algebraMap P G.O l)) hz' x
    rw [DerivationExpansions.expansion_apply, hzp, hzero x, sub_self] at h
    exact h
  have hsep := (DerivationExpansions.finite_of_separable (β := β) (hS := hS) hFZ hj
    (G.ψ (algebraMap P G.O l)) hπ0 hπ1).2 _ hz1 hz0
  intro m
  letI : Algebra G.E H := T₁.toAlgebra
  have : e m = algebraMap G.E H (G.ψ (algebraMap P G.O l)) *
      (e m / T₁ (G.ψ (algebraMap P G.O l))) := (congrFun hzp m).symm
  rw [this]
  exact IsIntegral.mul isIntegral_algebraMap (hsep m).isIntegral

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberExtension
