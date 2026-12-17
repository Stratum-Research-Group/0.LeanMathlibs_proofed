import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.MonomialExpansion
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ReductionSetting
open MvPowerSeries

universe u

namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves

open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TateAlgebraGroebner in
theorem tateAlgebra_spec : tateAlgebra.{u} := by
  intro E _ _ _ r s M hMr _ hadd hsmul
  classical
  have hM : TateAlgebraGroebner.RestrictionClosedSubmodule M := ⟨fun x hx i => hMr x hx i, hadd, hsmul⟩
  obtain ⟨B, g, ε, hε, hε1, hgM, hg1, hgle, hgε, hdiv⟩ := exists_basis hM
  refine ⟨B.card, fun l => g (B.equivFin.symm l), fun l => hgM _ (B.equivFin.symm l).2, ?_⟩
  intro x hx
  have hreidx : ∀ c : Fin s × (Fin r →₀ ℕ) → MvPowerSeries (Fin r) E,
      ∑ l, c (B.equivFin.symm l) • g (B.equivFin.symm l) = ∑ β ∈ B, c β • g β := by
    intro c
    rw [← Finset.sum_coe_sort B]
    exact Equiv.sum_comp B.equivFin.symm (fun β : B => c β • g β)
  have hsupg : ∀ β ∈ B, ∀ i, supNorm (g β i) ≤ 1 := fun β hβ i =>
    ciSup_le fun μ => hgle β hβ (i, μ)
  by_cases hx0 : ∃ ρ, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TateAlgebraGroebner.coeff x ρ ≠ 0
  · obtain ⟨ρ0, h0⟩ := hx0
    obtain ⟨π, hπ⟩ := exists_leadingTerm (hM.restr x hx) h0
    have hN : 0 < ‖Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TateAlgebraGroebner.coeff x π‖ := norm_pos_iff.2 hπ.1
    obtain ⟨c, hcR, hcN, hxeq⟩ :=
      eq_tsum_monomial hM hε hε1 hgM hg1 hgle hgε hdiv _ hN x hx hπ.2.1
    refine ⟨fun l => c (B.equivFin.symm l), fun l => hcR _, by rw [hreidx]; exact hxeq, ?_⟩
    intro l i
    have hbdd : ∀ i', BddAbove (Set.range fun μ => ‖MvPowerSeries.coeff μ (x i')‖) := fun i' =>
      ⟨‖Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TateAlgebraGroebner.coeff x π‖, by rintro _ ⟨μ, rfl⟩; exact hπ.2.1 (i', μ)⟩
    have hNle : ‖Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TateAlgebraGroebner.coeff x π‖ ≤ ⨆ i', supNorm (x i') :=
      le_ciSup_of_le (Set.finite_range _).bddAbove π.1 (le_ciSup (hbdd π.1) π.2)
    have hcle : supNorm (c (B.equivFin.symm l)) ≤ ‖Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TateAlgebraGroebner.coeff x π‖ := ciSup_le fun μ => hcN _ μ
    calc supNorm (c (B.equivFin.symm l)) * supNorm (g (B.equivFin.symm l) i) ≤ ‖Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TateAlgebraGroebner.coeff x π‖ * 1 :=
          mul_le_mul hcle (hsupg _ (B.equivFin.symm l).2 i)
            (Real.iSup_nonneg fun _ => norm_nonneg _) hN.le
      _ ≤ _ := by rw [mul_one]; exact hNle
  · push Not at hx0
    refine ⟨fun _ => 0, fun _ => by simpa using Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TateAlgebraGroebner.isRestricted_C (r := r) (0 : E), ?_, ?_⟩
    · funext i
      ext μ
      simp only [zero_smul, Finset.sum_const_zero, Pi.zero_apply, map_zero]
      exact hx0 (i, μ)
    · intro l i
      have h0 : supNorm (0 : MvPowerSeries (Fin r) E) = 0 := by simp [supNorm]
      rw [h0, zero_mul]
      exact Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => norm_nonneg _

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves
