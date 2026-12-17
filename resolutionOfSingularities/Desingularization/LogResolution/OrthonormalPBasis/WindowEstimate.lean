import Desingularization.LogResolution.OrthonormalPBasis.BoundedTaylorMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames MvPowerSeries

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.TaylorMatrixTensor

variable {p : ℕ} [hp : Fact p.Prime]

def WindowEstimate {E : Type u} [NormedField E] (F : PerfectPBasisTriangularFrame p E) (e : ℕ) (C₀ t₀ : ℝ) : Prop :=
  ∀ (H : Type u) [NormedField H] [IsUltrametricDist H]
    (T₁ T₂ : E →+* H) (b₁ b₂ : Fin e → H) (μ : ℝ), (∀ x, ‖T₁ x‖ = ‖x‖ ∧ ‖T₂ x‖ = ‖x‖) →
    (∀ x, x ∈ F.B ∨ x ∈ F.P → T₁ x = T₂ x) → 0 ≤ μ →
    IsAlmostOrthonormalPBasis p (Sum.elim (fun s => T₁ (F.u s)) b₁) (Real.exp μ) →
    IsAlmostOrthonormalPBasis p (Sum.elim (fun s => T₂ (F.u s)) b₂) (Real.exp μ) →
    IsFrameDistLE (F.M.map T₁) (F.M.map T₂) (Real.exp t₀) →
    IsFrameDistLE (F.M.map T₁) (F.M.map T₂) (Real.exp (C₀ * μ))

theorem matrixStableUnderIsometries_iff_exists_windowEstimate {E : Type u} [NormedField E] (F : PerfectPBasisTriangularFrame p E) (e : ℕ) :
    F.MatrixStableUnderIsometries e ↔ ∃ C₀ t₀ : ℝ, 0 < C₀ ∧ 0 < t₀ ∧ WindowEstimate F e C₀ t₀ := Iff.rfl

noncomputable def taylorMatrixQuotientEntry {Kb Ω : Type u} [Field Kb] [Field Ω] {n m : ℕ}
    (tay : Kb →+* MvPowerSeries (Fin n) Kb) (ι₁ ι₂ : Kb →+* Ω) (M : Matrix (Fin m) (Fin m) Kb)
    (a l : Fin m) : MvPowerSeries (Fin n) Ω :=
  ∑ c, MvPowerSeries.map ι₁ (tay (M a c)) * MvPowerSeries.map ι₂ (tay (M⁻¹ c l))

def WeightedCoeffBounded {Kb Ω : Type u} [Field Kb] [NormedField Ω] {n m : ℕ}
    (tay : Kb →+* MvPowerSeries (Fin n) Kb) (ι₁ ι₂ : Kb →+* Ω) (M : Matrix (Fin m) (Fin m) Kb)
    (μ β : ℝ) : Prop :=
  ∀ a l (I : Fin n →₀ ℕ), ‖coeff I (taylorMatrixQuotientEntry tay ι₁ ι₂ M a l)‖ * Real.exp (-μ) ^ I.degree ≤ β ∧
    ‖coeff I (taylorMatrixQuotientEntry tay ι₂ ι₁ M a l)‖ * Real.exp (-μ) ^ I.degree ≤ β

section
variable {Kb Ω H : Type u} [NormedField Kb] [NormedField Ω] [IsUltrametricDist Ω] [NormedField H]
  {n m : ℕ} (tay : Kb →+* MvPowerSeries (Fin n) Kb) (htay : ∀ x I, ‖coeff I (tay x)‖ ≤ ‖x‖)
  (ψ : (boundedSubring : Subring (MvPowerSeries (Fin n) Ω)) →+* H) (r : ℝ)
  (hψ : ∀ f : (boundedSubring : Subring (MvPowerSeries (Fin n) Ω)),
    ‖ψ f‖ = ⨆ I : Fin n →₀ ℕ, ‖coeff I (f : MvPowerSeries (Fin n) Ω)‖ * r ^ I.degree)

include hψ in
theorem norm_mul_inv_apply_eq_iSup_taylorMatrixQuotientEntry (M : Matrix (Fin m) (Fin m) Kb) (hM : IsUnit M.det) (ιa ιb : Kb →+* Ω)
    (ha : ∀ x, ‖ιa x‖ = ‖x‖) (hb : ∀ x, ‖ιb x‖ = ‖x‖) (a l : Fin m) :
    ‖(M.map (ψ.comp (boundedTaylorMap tay htay ιa ha)) * (M.map (ψ.comp (boundedTaylorMap tay htay ιb hb)))⁻¹) a l‖ =
      ⨆ I : Fin n →₀ ℕ, ‖coeff I (taylorMatrixQuotientEntry tay ιa ιb M a l)‖ * r ^ I.degree := by
  rw [inv_map_eq_map_inv _ M hM, Matrix.mul_apply]
  have e : ∑ c, (M.map (ψ.comp (boundedTaylorMap tay htay ιa ha))) a c * (M⁻¹.map (ψ.comp (boundedTaylorMap tay htay ιb hb))) c l
      = ψ (∑ c, boundedTaylorMap tay htay ιa ha (M a c) * boundedTaylorMap tay htay ιb hb (M⁻¹ c l)) := by
    simp [map_sum, map_mul]
  rw [e, hψ]
  congr 1
  ext I
  congr 3
  simp [taylorMatrixQuotientEntry, coe_boundedTaylorMap]

include htay in
theorem hasBoundedCoeffs_taylorMatrixQuotientEntry (M : Matrix (Fin m) (Fin m) Kb) (ιa ιb : Kb →+* Ω)
    (ha : ∀ x, ‖ιa x‖ = ‖x‖) (hb : ∀ x, ‖ιb x‖ = ‖x‖) (a l : Fin m) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (taylorMatrixQuotientEntry tay ιa ιb M a l) := by
  have h := (∑ c, boundedTaylorMap tay htay ιa ha (M a c) * boundedTaylorMap tay htay ιb hb (M⁻¹ c l)).2
  have e : ((∑ c, boundedTaylorMap tay htay ιa ha (M a c) * boundedTaylorMap tay htay ιb hb (M⁻¹ c l) :
      (boundedSubring : Subring (MvPowerSeries (Fin n) Ω))) : MvPowerSeries (Fin n) Ω) = taylorMatrixQuotientEntry tay ιa ιb M a l := by
    simp [taylorMatrixQuotientEntry, coe_boundedTaylorMap]
  rw [e] at h
  exact h

end

end Desingularization.LogResolution.AdditivePolynomials.TaylorMatrixTensor
