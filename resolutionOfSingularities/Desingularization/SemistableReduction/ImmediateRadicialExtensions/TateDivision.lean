import Desingularization.CompleteValuedFields.RestrictedSumRepresentation
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.ArcSettings
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields

open Desingularization.NonarchimedeanAnalysis.TateAlgebraDivision in
theorem tateDivisionWithBounds : TateDivisionWithBounds.{u} := by
  intro E _ _ _ r s M hMr _ hadd hsmul
  classical
  have hM : Desingularization.NonarchimedeanAnalysis.TateAlgebraDivision.IsRestrictedSubmodule M := ⟨fun x hx i => hMr x hx i, hadd, hsmul⟩
  obtain ⟨B, g, ε, hε, hε1, hgM, hg1, hgle, hgε, hdiv⟩ := Desingularization.NonarchimedeanAnalysis.TateAlgebraDivision.exists_normalized_leading_basis hM
  refine ⟨B.card, fun l => g (B.equivFin.symm l), fun l => hgM _ (B.equivFin.symm l).2, ?_⟩
  intro x hx
  have hreidx : ∀ c : Fin s × (Fin r →₀ ℕ) → MvPowerSeries (Fin r) E,
      ∑ l, c (B.equivFin.symm l) • g (B.equivFin.symm l) = ∑ β ∈ B, c β • g β := by
    intro c
    rw [← Finset.sum_coe_sort B]
    exact Equiv.sum_comp B.equivFin.symm (fun β : B => c β • g β)
  have hsupg : ∀ β ∈ B, ∀ i, Desingularization.NonarchimedeanAnalysis.supNorm (g β i) ≤ 1 := fun β hβ i =>
    ciSup_le fun μ => hgle β hβ (i, μ)
  by_cases hx0 : ∃ ρ, Desingularization.NonarchimedeanAnalysis.TateAlgebraDivision.coeffAt x ρ ≠ 0
  · obtain ⟨ρ0, h0⟩ := hx0
    obtain ⟨π, hπ⟩ := Desingularization.NonarchimedeanAnalysis.TateAlgebraDivision.exists_isLeadingPosition (hM.restr x hx) h0
    have hN : 0 < ‖Desingularization.NonarchimedeanAnalysis.TateAlgebraDivision.coeffAt x π‖ := norm_pos_iff.2 hπ.1
    obtain ⟨c, hcR, hcN, hxeq⟩ :=
      Desingularization.NonarchimedeanAnalysis.TateAlgebraDivision.exists_restricted_sum_smul_eq_of_norm_coeffAt_le hM hε hε1 hgM hg1 hgle hgε hdiv _ hN x hx hπ.2.1
    refine ⟨fun l => c (B.equivFin.symm l), fun l => hcR _, by rw [hreidx]; exact hxeq, ?_⟩
    intro l i
    have hbdd : ∀ i', BddAbove (Set.range fun μ => ‖coeff μ (x i')‖) := fun i' =>
      ⟨‖Desingularization.NonarchimedeanAnalysis.TateAlgebraDivision.coeffAt x π‖, by rintro _ ⟨μ, rfl⟩; exact hπ.2.1 (i', μ)⟩
    have hNle : ‖Desingularization.NonarchimedeanAnalysis.TateAlgebraDivision.coeffAt x π‖ ≤ ⨆ i', Desingularization.NonarchimedeanAnalysis.supNorm (x i') :=
      le_ciSup_of_le (Set.finite_range _).bddAbove π.1 (le_ciSup (hbdd π.1) π.2)
    have hcle : Desingularization.NonarchimedeanAnalysis.supNorm (c (B.equivFin.symm l)) ≤ ‖Desingularization.NonarchimedeanAnalysis.TateAlgebraDivision.coeffAt x π‖ := ciSup_le fun μ => hcN _ μ
    calc Desingularization.NonarchimedeanAnalysis.supNorm (c (B.equivFin.symm l)) * Desingularization.NonarchimedeanAnalysis.supNorm (g (B.equivFin.symm l) i) ≤ ‖Desingularization.NonarchimedeanAnalysis.TateAlgebraDivision.coeffAt x π‖ * 1 :=
          mul_le_mul hcle (hsupg _ (B.equivFin.symm l).2 i) (Real.iSup_nonneg fun _ => norm_nonneg _)
            hN.le
      _ ≤ _ := by rw [mul_one]; exact hNle
  · push Not at hx0
    refine ⟨fun _ => 0, fun _ => by simpa using Desingularization.NonarchimedeanAnalysis.TateAlgebraDivision.isRestricted_C (r := r) (0 : E), ?_, ?_⟩
    · funext i; ext μ
      simp only [zero_smul, Finset.sum_const_zero, Pi.zero_apply, map_zero]
      exact hx0 (i, μ)
    · intro l i
      have h0 : Desingularization.NonarchimedeanAnalysis.supNorm (0 : MvPowerSeries (Fin r) E) = 0 := by simp [Desingularization.NonarchimedeanAnalysis.supNorm]
      rw [h0, zero_mul]
      exact Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => norm_nonneg _

end Desingularization.SemistableReduction.AlgClosedValuedFields
