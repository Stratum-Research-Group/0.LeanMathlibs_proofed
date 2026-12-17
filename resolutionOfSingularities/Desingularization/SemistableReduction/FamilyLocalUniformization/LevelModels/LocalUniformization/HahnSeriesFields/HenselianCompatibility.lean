import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HahnSeriesFields.LetterMoveOnSecondChart
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def IsHenselianCompatibleAt (A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) (ψ : A →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (Hs : Set Ω) (g' : Ω ≃ₐ[k] Ω) (Γ : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Hs →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) :
    Prop := ∀ h : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Hs, (∃ F, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunction (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.normLtOneIdeal A) F ∧ F (A.val : A →+* Ω) = g' h) ∧
      ∀ F, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunction (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.normLtOneIdeal A) F → F (A.val : A →+* Ω) = g' h → F (ψ : A →+* Ω) = Γ h

theorem norm_sub_lt_one_of_chain_three {x y z w : Ω} (h1 : ‖x - y‖ < 1) (h2 : ‖y - z‖ < 1) (h3 : ‖z - w‖ < 1) : ‖x - w‖ < 1 := by
  have e : x - w = (x - y) + ((y - z) + (z - w)) := by ring
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1
    ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h2 h3)))

theorem norm_sub_lt_one_of_isHenselianCompatibleAt [CompleteSpace Ω] (A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) (ψ ψ₀ : A →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω)
    (hψ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsAdmissiblePoint (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.normLtOneIdeal A) (ψ : A →+* Ω)) (hψ₀ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsAdmissiblePoint (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.normLtOneIdeal A) (ψ₀ : A →+* Ω)) (hcl : ∀ f, ‖ψ f - ψ₀ f‖ < 1)
    (Hs : Set Ω) (g' : Ω ≃ₐ[k] Ω) (Γ Γ₀ : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Hs →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (hΓ : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.IsHenselianCompatibleAt A ψ Hs g' Γ)
    (hΓ₀ : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.IsHenselianCompatibleAt A ψ₀ Hs g' Γ₀) (h : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Hs) :
    ‖Γ h - Γ₀ h‖ < 1 ∧ ‖Γ h‖ ≤ 1 ∧ ‖Γ₀ h‖ ≤ 1 := by
  obtain ⟨F, ⟨a₀, hF⟩, hFv⟩ := (hΓ h).1
  rw [← (hΓ h).2 F ⟨a₀, hF⟩ hFv, ← (hΓ₀ h).2 F ⟨a₀, hF⟩ hFv]
  obtain ⟨b1, b2⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunction.norm_sub_lt_one_and_norm_le_one hF _ hψ
  obtain ⟨c1, c2⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunction.norm_sub_lt_one_and_norm_le_one hF _ hψ₀
  refine ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.norm_sub_lt_one_of_chain_three b1 (hcl a₀) (by rw [norm_sub_rev]; exact c1), b2, c2⟩

theorem norm_sub_lt_norm_of_isHenselianCompatibleAt [CompleteSpace Ω] (A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) (ψ ψ₀ : A →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω)
    (hψ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsAdmissiblePoint (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.normLtOneIdeal A) (ψ : A →+* Ω)) (hψ₀ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsAdmissiblePoint (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.normLtOneIdeal A) (ψ₀ : A →+* Ω)) (hcl : ∀ f, ‖ψ f - ψ₀ f‖ < 1)
    (Hs : Set Ω) (g' : Ω ≃ₐ[k] Ω) (Γ Γ₀ : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Hs →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (hΓ : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.IsHenselianCompatibleAt A ψ Hs g' Γ)
    (hΓ₀ : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.IsHenselianCompatibleAt A ψ₀ Hs g' Γ₀) (h : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Hs) (hA : (h : Ω) ∈ A) (w : Ω)
    (hw : g' h = h * w) (W : (A →+* Ω) → Ω) (z₀ : Ω) (hz₀ : z₀ ∈ A) (hW : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunctionWithResidue (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.normLtOneIdeal A) W ⟨z₀, hz₀⟩)
    (hWv : W (A.val : A →+* Ω) = w) (hwz : ‖w - z₀‖ < 1) (hw1 : ‖w‖ = 1) (hzi : z₀⁻¹ ∈ A)
    (hrel : ‖ψ ⟨h, hA⟩ - ψ₀ ⟨h, hA⟩‖ < ‖ψ₀ ⟨h, hA⟩‖) :
    Γ₀ h = ψ₀ ⟨h, hA⟩ * W ψ₀ ∧ ‖W ψ₀‖ = 1 ∧ ‖Γ h - Γ₀ h‖ < ‖Γ₀ h‖ := by
  have hF : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunctionWithResidue (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.normLtOneIdeal A) (fun χ : A →+* Ω => χ ⟨h, hA⟩ * W χ) (⟨h, hA⟩ * ⟨z₀, hz₀⟩) :=
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunction.isHenselianFunctionWithResidue_mul (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunction.isHenselianFunctionWithResidue_apply _) hW
  have hFv : (fun χ : A →+* Ω => χ ⟨h, hA⟩ * W χ) (A.val : A →+* Ω) = g' h := by
    show (h : Ω) * W (A.val : A →+* Ω) = _
    rw [hWv, hw]
  have e1 := (hΓ h).2 _ ⟨_, hF⟩ hFv
  have e0 := (hΓ₀ h).2 _ ⟨_, hF⟩ hFv
  have hz1 : ‖z₀‖ = 1 := by
    have := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.BallPointExtension.norm_eq_of_norm_sub_lt_norm (x := z₀) (y := w) (by rw [norm_sub_rev, hw1]; exact hwz)
    rwa [hw1] at this
  have unit : ∀ χ : A →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsAdmissiblePoint (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.normLtOneIdeal A) (χ : A →+* Ω) → ‖χ ⟨z₀, hz₀⟩‖ = 1 := by
    intro χ hχ
    have hm : (⟨z₀, hz₀⟩ : A) * ⟨z₀⁻¹, hzi⟩ = 1 := by
      apply Subtype.ext
      have h0 : z₀ ≠ 0 := by intro h0; rw [h0, norm_zero] at hz1; exact zero_ne_one hz1
      simp [h0]
    have e := congrArg (fun t => ‖χ t‖) hm
    simp only [map_mul, norm_mul, map_one, norm_one] at e
    have a1 := hχ.1 ⟨z₀, hz₀⟩
    have a2 := hχ.1 ⟨z₀⁻¹, hzi⟩
    simp only [AlgHom.coe_toRingHom] at a1 a2
    nlinarith [norm_nonneg (χ ⟨z₀, hz₀⟩), norm_nonneg (χ ⟨z₀⁻¹, hzi⟩)]
  have hW1 : ∀ χ : A →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsAdmissiblePoint (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.normLtOneIdeal A) (χ : A →+* Ω) → ‖W χ‖ = 1 := by
    intro χ hχ
    have b := (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunction.norm_sub_lt_one_and_norm_le_one hW _ hχ).1
    have u1 := unit χ hχ
    have := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.BallPointExtension.norm_eq_of_norm_sub_lt_norm (x := W χ) (y := χ ⟨z₀, hz₀⟩) (by rw [u1]; exact b)
    rw [this, u1]
  refine ⟨e0.symm, hW1 ψ₀ hψ₀, ?_⟩
  rw [← e1, ← e0]
  show ‖ψ ⟨h, hA⟩ * W (ψ : A →+* Ω) - ψ₀ ⟨h, hA⟩ * W (ψ₀ : A →+* Ω)‖ < ‖ψ₀ ⟨h, hA⟩ * W (ψ₀ : A →+* Ω)‖
  have hψ1 := hW1 ψ hψ
  have hψ01 := hW1 ψ₀ hψ₀
  have hWc : ‖W ψ - W ψ₀‖ < 1 := by
    have b1 := (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunction.norm_sub_lt_one_and_norm_le_one hW _ hψ).1
    have c1 := (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunction.norm_sub_lt_one_and_norm_le_one hW _ hψ₀).1
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.norm_sub_lt_one_of_chain_three b1 (hcl _) (by rw [norm_sub_rev]; exact c1)
  have hne : ψ₀ ⟨h, hA⟩ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hrel; exact absurd hrel (not_lt.2 (norm_nonneg _))
  have e : ψ ⟨h, hA⟩ * W ψ - ψ₀ ⟨h, hA⟩ * W ψ₀ =
      (ψ ⟨h, hA⟩ - ψ₀ ⟨h, hA⟩) * W ψ + ψ₀ ⟨h, hA⟩ * (W ψ - W ψ₀) := by ring
  rw [e, norm_mul (ψ₀ ⟨h, hA⟩), hψ01, mul_one]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
  · rw [norm_mul, hψ1, mul_one]; exact hrel
  · rw [norm_mul]
    exact mul_lt_of_lt_one_right (norm_pos_iff.2 hne) hWc

end

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility
