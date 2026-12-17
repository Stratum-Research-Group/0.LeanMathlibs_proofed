import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FamilyCast
open IntermediateField
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

irreducible_def _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.axisCast {L₁ L₂ : IntermediateField k Ω} (h : L₁ = L₂) (A : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlow L₁) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlow L₂ := h ▸ A

variable {L₁ L₂ : IntermediateField k Ω}

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.axisCast_radiusBound (h : L₁ = L₂) (A : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlow L₁) : (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.axisCast h A).cap = A.cap := by
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.axisCast_def]
  subst h
  rfl

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.axisCast_axisRing (h : L₁ = L₂) (A : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlow L₁) : (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.axisCast h A).Sg = A.Sg := by
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.axisCast_def]
  subst h
  rfl

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.axisCast_coeff (h : L₁ = L₂) (A : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlow L₁) (e : ℕ) (f₁ : L₁) (f₂ : L₂) (hf : (f₁ : Ω) = f₂) :
    (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.axisCast h A).coeff e f₂ = A.coeff e f₁ := by
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.axisCast_def]
  subst h
  rw [Subtype.ext hf]

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.axisCast_radius (h : L₁ = L₂) (A : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlow L₁) : (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.axisCast h A).radius = A.radius := by
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.axisCast_def]
  subst h
  rfl

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.isTightAt_axisCast_iff (h : L₁ = L₂) (A : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlow L₁) (t : ℝ≥0) : (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.axisCast h A).IsTightAt t ↔ A.IsTightAt t := by
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.axisCast_def]
  subst h
  rfl

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.isFlowFamily_axisCast_iff (h : L₁ = L₂) (A : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlow L₁) {N : ℕ} {a : Fin N → Ω} (z : Ω) (j : Fin N)
    (Φ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily L₁ a) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsFlowFamily (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.axisCast h A) z j (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.familyCast h Φ) ↔ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsFlowFamily A z j Φ := by
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.axisCast_def]
  subst h
  rfl

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.isExtendedBy_axisCast_iff {L : IntermediateField k Ω} (A₀ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlow L) (h : L₁ = L₂) (h₁ : L ≤ L₁) (h₂ : L ≤ L₂)
    (Z : Set Ω) (A : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlow L₁) : A₀.IsExtendedBy h₂ Z (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.axisCast h A) ↔ A₀.IsExtendedBy h₁ Z A := by
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.axisCast_def]
  subst h
  rfl

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.toPowerSeries_eq_C_iff {L : IntermediateField k Ω} (A : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlow L) (f : L) :
    A.τ f = PowerSeries.C f ↔ ∀ e, A.coeff e f = if e = 0 then (f : Ω) else 0 := by
  constructor
  · intro h e
    simp only [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlow.coeff, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.seriesCoeff, h, PowerSeries.coeff_C]
    split_ifs <;> simp
  · intro h
    ext e
    have := h e
    simp only [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlow.coeff, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.seriesCoeff] at this
    rw [PowerSeries.coeff_C]
    split_ifs with he
    · exact this.trans (by simp [he])
    · exact this.trans (by simp [he])

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.axisCast_toPowerSeries_eq_C_iff (h : L₁ = L₂) (A : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlow L₁) (f₁ : L₁) (f₂ : L₂) (hf : (f₁ : Ω) = f₂) :
    (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.axisCast h A).τ f₂ = PowerSeries.C f₂ ↔ A.τ f₁ = PowerSeries.C f₁ := by
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.toPowerSeries_eq_C_iff, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.toPowerSeries_eq_C_iff]
  simp only [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.axisCast_coeff h A _ f₁ f₂ hf, hf]

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.toPowerSeries_inclusion_eq_C_of_isExtendedBy {L L' : IntermediateField k Ω} {A : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlow L} {hLL : L ≤ L'} {Z : Set Ω} {A' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlow L'}
    (hA : A.IsExtendedBy hLL Z A') (f : L) (hf : A.τ f = PowerSeries.C f) :
    A'.τ (inclusion hLL f) = PowerSeries.C (inclusion hLL f) := by
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.toPowerSeries_eq_C_iff] at hf ⊢
  intro e
  rw [hA.2.1 f e, hf e]
  rfl

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
