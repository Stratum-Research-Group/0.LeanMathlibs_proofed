import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.BoundedSubmodule
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.TaylorExpansionBound

variable {p : ℕ} [hp : Fact p.Prime]

def LiesWithinBound {E : Type u} [NormedField E] (F : FramedDatum p E) (e : ℕ) (C₀ t₀ : ℝ) : Prop :=
  ∀ (H : Type u) [NormedField H] [IsUltrametricDist H]
    (T₁ T₂ : E →+* H) (b₁ b₂ : Fin e → H) (μ : ℝ), (∀ x, ‖T₁ x‖ = ‖x‖ ∧ ‖T₂ x‖ = ‖x‖) →
    (∀ x, x ∈ F.B ∨ x ∈ F.P → T₁ x = T₂ x) → 0 ≤ μ →
    AlmostPullback p (Sum.elim (fun s => T₁ (F.u s)) b₁) (Real.exp μ) →
    AlmostPullback p (Sum.elim (fun s => T₂ (F.u s)) b₂) (Real.exp μ) →
    LiesWithin (F.M.map T₁) (F.M.map T₂) (Real.exp t₀) →
    LiesWithin (F.M.map T₁) (F.M.map T₂) (Real.exp (C₀ * μ))

theorem mem_window_iff {E : Type u} [NormedField E] (F : FramedDatum p E) (e : ℕ) :
    F.Window e ↔ ∃ C₀ t₀ : ℝ, 0 < C₀ ∧ 0 < t₀ ∧ LiesWithinBound F e C₀ t₀ := Iff.rfl

noncomputable def IsNonsingular {Kb Ω : Type u} [Field Kb] [Field Ω] {n m : ℕ}
    (tay : Kb →+* MvPowerSeries (Fin n) Kb) (ι₁ ι₂ : Kb →+* Ω) (M : Matrix (Fin m) (Fin m) Kb)
    (a l : Fin m) : MvPowerSeries (Fin n) Ω :=
  ∑ c, MvPowerSeries.map ι₁ (tay (M a c)) * MvPowerSeries.map ι₂ (tay (M⁻¹ c l))

def IsAdmissible {Kb Ω : Type u} [Field Kb] [NormedField Ω] {n m : ℕ}
    (tay : Kb →+* MvPowerSeries (Fin n) Kb) (ι₁ ι₂ : Kb →+* Ω) (M : Matrix (Fin m) (Fin m) Kb)
    (μ β : ℝ) : Prop :=
  ∀ a l (I : Fin n →₀ ℕ), ‖coeff I (IsNonsingular tay ι₁ ι₂ M a l)‖ * Real.exp (-μ) ^ I.degree ≤ β ∧
    ‖coeff I (IsNonsingular tay ι₂ ι₁ M a l)‖ * Real.exp (-μ) ^ I.degree ≤ β

section
variable {Kb Ω H : Type u} [NormedField Kb] [NormedField Ω] [IsUltrametricDist Ω] [NormedField H]
  {n m : ℕ} (tay : Kb →+* MvPowerSeries (Fin n) Kb) (htay : ∀ x I, ‖coeff I (tay x)‖ ≤ ‖x‖)
  (ψ : (boundedSubset : Subring (MvPowerSeries (Fin n) Ω)) →+* H) (r : ℝ)
  (hψ : ∀ f : (boundedSubset : Subring (MvPowerSeries (Fin n) Ω)),
    ‖ψ f‖ = ⨆ I : Fin n →₀ ℕ, ‖coeff I (f : MvPowerSeries (Fin n) Ω)‖ * r ^ I.degree)

include hψ in
theorem norm_entry_le (M : Matrix (Fin m) (Fin m) Kb) (hM : IsUnit M.det) (ιa ιb : Kb →+* Ω)
    (ha : ∀ x, ‖ιa x‖ = ‖x‖) (hb : ∀ x, ‖ιb x‖ = ‖x‖) (a l : Fin m) :
    ‖(M.map (ψ.comp (completion tay htay ιa ha)) * (M.map (ψ.comp (completion tay htay ιb hb)))⁻¹) a l‖ =
      ⨆ I : Fin n →₀ ℕ, ‖coeff I (IsNonsingular tay ιa ιb M a l)‖ * r ^ I.degree := by
  rw [map_inv_matrix _ M hM, Matrix.mul_apply]
  have e : ∑ c, (M.map (ψ.comp (completion tay htay ιa ha))) a c * (M⁻¹.map (ψ.comp (completion tay htay ιb hb))) c l
      = ψ (∑ c, completion tay htay ιa ha (M a c) * completion tay htay ιb hb (M⁻¹ c l)) := by
    simp [map_sum, map_mul]
  rw [e, hψ]
  congr 1
  ext I
  congr 3
  simp [IsNonsingular, coe_completion]

include htay in
theorem isBounded_seminorm (M : Matrix (Fin m) (Fin m) Kb) (ιa ιb : Kb →+* Ω)
    (ha : ∀ x, ‖ιa x‖ = ‖x‖) (hb : ∀ x, ‖ιb x‖ = ‖x‖) (a l : Fin m) : IsBounded (IsNonsingular tay ιa ιb M a l) := by
  have h := (∑ c, completion tay htay ιa ha (M a c) * completion tay htay ιb hb (M⁻¹ c l)).2
  have e : ((∑ c, completion tay htay ιa ha (M a c) * completion tay htay ιb hb (M⁻¹ c l) :
      (boundedSubset : Subring (MvPowerSeries (Fin n) Ω))) : MvPowerSeries (Fin n) Ω) = IsNonsingular tay ιa ιb M a l := by
    simp [IsNonsingular, coe_completion]
  rw [e] at h
  exact h

end

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.TaylorExpansionBound
