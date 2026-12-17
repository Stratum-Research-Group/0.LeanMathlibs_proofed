import Desingularization.SemistableReduction.AdditivePolynomials.BoundedSeries
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.TensorTransitionMatrix

variable {p : ℕ} [hp : Fact p.Prime]

def WindowCondition {E : Type u} [NormedField E] (F : TriangularFrame p E) (e : ℕ) (C₀ t₀ : ℝ) : Prop :=
  ∀ (H : Type u) [NormedField H] [IsUltrametricDist H]
    (T₁ T₂ : E →+* H) (b₁ b₂ : Fin e → H) (μ : ℝ), (∀ x, ‖T₁ x‖ = ‖x‖ ∧ ‖T₂ x‖ = ‖x‖) →
    (∀ x, x ∈ F.B ∨ x ∈ F.P → T₁ x = T₂ x) → 0 ≤ μ →
    IsAlmostOrthonormalPBasis p (Sum.elim (fun s => T₁ (F.u s)) b₁) (Real.exp μ) →
    IsAlmostOrthonormalPBasis p (Sum.elim (fun s => T₂ (F.u s)) b₂) (Real.exp μ) →
    MatrixDistLe (F.M.map T₁) (F.M.map T₂) (Real.exp t₀) →
    MatrixDistLe (F.M.map T₁) (F.M.map T₂) (Real.exp (C₀ * μ))

theorem hasLinearDistanceBound_iff {E : Type u} [NormedField E] (F : TriangularFrame p E) (e : ℕ) :
    F.HasLinearDistanceBound e ↔ ∃ C₀ t₀ : ℝ, 0 < C₀ ∧ 0 < t₀ ∧ WindowCondition F e C₀ t₀ := Iff.rfl

noncomputable def transitionEntry {Kb Ω : Type u} [Field Kb] [Field Ω] {n m : ℕ}
    (tay : Kb →+* MvPowerSeries (Fin n) Kb) (ι₁ ι₂ : Kb →+* Ω) (M : Matrix (Fin m) (Fin m) Kb)
    (a l : Fin m) : MvPowerSeries (Fin n) Ω :=
  ∑ c, MvPowerSeries.map ι₁ (tay (M a c)) * MvPowerSeries.map ι₂ (tay (M⁻¹ c l))

def WeightedCoeffsLe {Kb Ω : Type u} [Field Kb] [NormedField Ω] {n m : ℕ}
    (tay : Kb →+* MvPowerSeries (Fin n) Kb) (ι₁ ι₂ : Kb →+* Ω) (M : Matrix (Fin m) (Fin m) Kb)
    (μ β : ℝ) : Prop :=
  ∀ a l (I : Fin n →₀ ℕ), ‖coeff I (transitionEntry tay ι₁ ι₂ M a l)‖ * Real.exp (-μ) ^ I.degree ≤ β ∧
    ‖coeff I (transitionEntry tay ι₂ ι₁ M a l)‖ * Real.exp (-μ) ^ I.degree ≤ β

section
variable {Kb Ω H : Type u} [NormedField Kb] [NormedField Ω] [IsUltrametricDist Ω] [NormedField H]
  {n m : ℕ} (tay : Kb →+* MvPowerSeries (Fin n) Kb) (htay : ∀ x I, ‖coeff I (tay x)‖ ≤ ‖x‖)
  (ψ : (boundedSeries : Subring (MvPowerSeries (Fin n) Ω)) →+* H) (r : ℝ)
  (hψ : ∀ f : (boundedSeries : Subring (MvPowerSeries (Fin n) Ω)),
    ‖ψ f‖ = ⨆ I : Fin n →₀ ℕ, ‖coeff I (f : MvPowerSeries (Fin n) Ω)‖ * r ^ I.degree)

include hψ in
theorem norm_mul_inv_apply_eq_iSup_transitionEntry (M : Matrix (Fin m) (Fin m) Kb) (hM : IsUnit M.det) (ιa ιb : Kb →+* Ω)
    (ha : ∀ x, ‖ιa x‖ = ‖x‖) (hb : ∀ x, ‖ιb x‖ = ‖x‖) (a l : Fin m) :
    ‖(M.map (ψ.comp (boundedTaylorMap tay htay ιa ha)) * (M.map (ψ.comp (boundedTaylorMap tay htay ιb hb)))⁻¹) a l‖ =
      ⨆ I : Fin n →₀ ℕ, ‖coeff I (transitionEntry tay ιa ιb M a l)‖ * r ^ I.degree := by
  rw [inv_map_eq_map_inv _ M hM, Matrix.mul_apply]
  have e : ∑ c, (M.map (ψ.comp (boundedTaylorMap tay htay ιa ha))) a c * (M⁻¹.map (ψ.comp (boundedTaylorMap tay htay ιb hb))) c l
      = ψ (∑ c, boundedTaylorMap tay htay ιa ha (M a c) * boundedTaylorMap tay htay ιb hb (M⁻¹ c l)) := by
    simp [map_sum, map_mul]
  rw [e, hψ]
  congr 1
  ext I
  congr 3
  simp [transitionEntry, coe_boundedTaylorMap]

include htay in
theorem isBounded_transitionEntry (M : Matrix (Fin m) (Fin m) Kb) (ιa ιb : Kb →+* Ω)
    (ha : ∀ x, ‖ιa x‖ = ‖x‖) (hb : ∀ x, ‖ιb x‖ = ‖x‖) (a l : Fin m) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (transitionEntry tay ιa ιb M a l) := by
  have h := (∑ c, boundedTaylorMap tay htay ιa ha (M a c) * boundedTaylorMap tay htay ιb hb (M⁻¹ c l)).2
  have e : ((∑ c, boundedTaylorMap tay htay ιa ha (M a c) * boundedTaylorMap tay htay ιb hb (M⁻¹ c l) :
      (boundedSeries : Subring (MvPowerSeries (Fin n) Ω))) : MvPowerSeries (Fin n) Ω) = transitionEntry tay ιa ιb M a l := by
    simp [transitionEntry, coe_boundedTaylorMap]
  rw [e] at h
  exact h

end

end Desingularization.SemistableReduction.AdditivePolynomials.TensorTransitionMatrix
