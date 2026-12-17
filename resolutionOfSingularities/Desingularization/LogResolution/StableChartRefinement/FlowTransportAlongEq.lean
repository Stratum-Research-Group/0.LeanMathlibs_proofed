import Desingularization.LogResolution.StableChartRefinement.FamilyTransportAlongEq
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StabilizingChartTheoremCorankSucc
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

irreducible_def axisOfEq {L₁ L₂ : IntermediateField k Ω} (h : L₁ = L₂) (A : FormalFlow L₁) : FormalFlow L₂ := h ▸ A

variable {L₁ L₂ : IntermediateField k Ω}

theorem axisOfEq_radiusCap (h : L₁ = L₂) (A : FormalFlow L₁) : (axisOfEq h A).cap = A.cap := by
  rw [axisOfEq_def]; subst h; rfl

theorem axisOfEq_localSubalgebra (h : L₁ = L₂) (A : FormalFlow L₁) : (axisOfEq h A).Sg = A.Sg := by
  rw [axisOfEq_def]; subst h; rfl

theorem axisOfEq_coeff (h : L₁ = L₂) (A : FormalFlow L₁) (e : ℕ) (f₁ : L₁) (f₂ : L₂) (hf : (f₁ : Ω) = f₂) :
    (axisOfEq h A).coeff e f₂ = A.coeff e f₁ := by
  rw [axisOfEq_def]; subst h; rw [Subtype.ext hf]

theorem radius_axisOfEq (h : L₁ = L₂) (A : FormalFlow L₁) : (axisOfEq h A).radius = A.radius := by
  rw [axisOfEq_def]; subst h; rfl

theorem isTightAt_axisOfEq_iff (h : L₁ = L₂) (A : FormalFlow L₁) (t : ℝ≥0) : (axisOfEq h A).IsTightAt t ↔ A.IsTightAt t := by
  rw [axisOfEq_def]; subst h; rfl

theorem isFlowFamily_axisOfEq_familyOfEq_iff (h : L₁ = L₂) (A : FormalFlow L₁) {N : ℕ} {a : Fin N → Ω} (z : Ω) (j : Fin N)
    (Φ : AutomorphismFamily κg L₁ a) : IsFlowFamily (axisOfEq h A) z j (familyOfEq h Φ) ↔ IsFlowFamily A z j Φ := by
  rw [axisOfEq_def]; subst h; rfl

theorem isExtensionTo_axisOfEq_iff {L : IntermediateField k Ω} (A₀ : FormalFlow L) (h : L₁ = L₂) (h₁ : L ≤ L₁) (h₂ : L ≤ L₂)
    (Z : Set Ω) (A : FormalFlow L₁) : A₀.IsExtensionTo h₂ Z (axisOfEq h A) ↔ A₀.IsExtensionTo h₁ Z A := by
  rw [axisOfEq_def]; subst h; rfl

theorem expansion_eq_C_iff {L : IntermediateField k Ω} (A : FormalFlow L) (f : L) :
    A.τ f = PowerSeries.C f ↔ ∀ e, A.coeff e f = if e = 0 then (f : Ω) else 0 := by
  constructor
  · intro h e
    simp only [FormalFlow.coeff, axisCoeff, h, PowerSeries.coeff_C]
    split_ifs <;> simp
  · intro h
    ext e
    have := h e
    simp only [FormalFlow.coeff, axisCoeff] at this
    rw [PowerSeries.coeff_C]
    split_ifs with he
    · exact this.trans (by simp [he])
    · exact this.trans (by simp [he])

theorem expansion_axisOfEq_eq_C_iff (h : L₁ = L₂) (A : FormalFlow L₁) (f₁ : L₁) (f₂ : L₂) (hf : (f₁ : Ω) = f₂) :
    (axisOfEq h A).τ f₂ = PowerSeries.C f₂ ↔ A.τ f₁ = PowerSeries.C f₁ := by
  rw [expansion_eq_C_iff, expansion_eq_C_iff]
  simp only [axisOfEq_coeff h A _ f₁ f₂ hf, hf]

theorem expansion_inclusion_eq_C_of_isExtensionTo {L L' : IntermediateField k Ω} {A : FormalFlow L} {hLL : L ≤ L'} {Z : Set Ω} {A' : FormalFlow L'}
    (hA : A.IsExtensionTo hLL Z A') (f : L) (hf : A.τ f = PowerSeries.C f) :
    A'.τ (inclusion hLL f) = PowerSeries.C (inclusion hLL f) := by
  rw [expansion_eq_C_iff] at hf ⊢
  intro e
  rw [hA.2.1 f e, hf e]
  rfl

end StabilizingChartTheoremCorankSucc
end Desingularization.LogResolution.PushedBall
