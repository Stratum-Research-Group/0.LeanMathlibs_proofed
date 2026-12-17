import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.EmbeddingExtensionDefs

open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace TeichmullerSeries

theorem exists_valuation_extends_norm_of_completeSpace (K : Type u) [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K] :
    ∃ v : Valuation (AlgebraicClosure K) ℝ≥0, ∀ x : K, ((v (algebraMap K (AlgebraicClosure K) x) : ℝ≥0) : ℝ) = ‖x‖ := by
  refine ⟨{ toFun := fun y => (⟨spectralNorm K (AlgebraicClosure K) y, spectralNorm_nonneg y⟩ : ℝ≥0)
            map_zero' := NNReal.eq spectralNorm_zero
            map_one' := NNReal.eq spectralNorm_one
            map_mul' := fun x y => NNReal.eq (spectralAlgNorm_mul x y)
            map_add_le_max' := fun x y => by
              have h := isNonarchimedean_spectralNorm (K := K) (L := AlgebraicClosure K) x y
              exact le_max_iff.2 ((le_max_iff.1 h).imp (fun h => NNReal.coe_le_coe.1 h)
                (fun h => NNReal.coe_le_coe.1 h)) }, fun x => spectralNorm_extends x⟩

theorem isUltrametricDist_completion (L : Type u) [NormedField L] [IsUltrametricDist L] :
    IsUltrametricDist (UniformSpace.Completion L) := by
  apply IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
  intro x y
  refine UniformSpace.Completion.induction_on₂ x y (isClosed_le (by fun_prop) (by fun_prop)) fun a b => ?_
  rw [← UniformSpace.Completion.coe_add, UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe,
    UniformSpace.Completion.norm_coe]
  exact IsUltrametricDist.norm_add_le_max a b

theorem exists_valuation_extends_norm_of_exists_norm_ne_one (L : Type u) [NormedField L] [IsUltrametricDist L] (h : ∃ x : L, x ≠ 0 ∧ ‖x‖ ≠ 1) :
    ∃ v : Valuation (AlgebraicClosure L) ℝ≥0, ∀ x : L, ((v (algebraMap L (AlgebraicClosure L) x) : ℝ≥0) : ℝ) = ‖x‖ := by
  have : IsUltrametricDist (UniformSpace.Completion L) := isUltrametricDist_completion L
  let : NontriviallyNormedField (UniformSpace.Completion L) := NontriviallyNormedField.ofNormNeOne (by
    obtain ⟨x, hx, hx1⟩ := h
    exact ⟨(x : UniformSpace.Completion L),
      norm_ne_zero_iff.1 (by rw [UniformSpace.Completion.norm_coe]; exact norm_ne_zero_iff.2 hx),
      by rwa [UniformSpace.Completion.norm_coe]⟩)
  obtain ⟨v, hv⟩ := exists_valuation_extends_norm_of_completeSpace (UniformSpace.Completion L)
  let : Algebra L (AlgebraicClosure (UniformSpace.Completion L)) :=
    ((algebraMap (UniformSpace.Completion L) (AlgebraicClosure (UniformSpace.Completion L))).comp
      (UniformSpace.Completion.coeRingHom)).toAlgebra
  let φ : AlgebraicClosure L →ₐ[L] AlgebraicClosure (UniformSpace.Completion L) := IsAlgClosed.lift
  refine ⟨v.comap φ.toRingHom, fun x => ?_⟩
  rw [Valuation.comap_apply]
  have h1 : φ.toRingHom (algebraMap L (AlgebraicClosure L) x) =
      algebraMap (UniformSpace.Completion L) (AlgebraicClosure (UniformSpace.Completion L))
        (x : UniformSpace.Completion L) :=
    φ.commutes x
  rw [h1, hv, UniformSpace.Completion.norm_coe]

noncomputable def absoluteValueOfValuation {L : Type u} [Field L] (w : Valuation L ℝ≥0) : AbsoluteValue L ℝ where
  toFun x := ((w x : ℝ≥0) : ℝ)
  map_mul' x y := by simp
  nonneg' x := NNReal.coe_nonneg _
  eq_zero' x := by simp
  add_le' x y := by
    have h1 : ((w (x + y) : ℝ≥0) : ℝ) ≤ max ((w x : ℝ≥0) : ℝ) ((w y : ℝ≥0) : ℝ) := by
      exact_mod_cast w.map_add x y
    exact h1.trans (max_le_add_of_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))

theorem valuationExtendsToAlgebraicClosure : ValuationExtendsToAlgebraicClosure.{u} := by
  classical
  intro L _ w
  by_cases htriv : ∀ x : L, x ≠ 0 → w x = 1
  · refine ⟨1, fun x => ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · rw [Valuation.one_apply_of_ne_zero (by simpa using hx), htriv x hx]
  push Not at htriv
  obtain ⟨x₀, hx₀, hx₁⟩ := htriv
  let : NormedField L := (absoluteValueOfValuation w).toNormedField
  have : IsUltrametricDist L := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm (fun x y => by
    show ((w (x + y) : ℝ≥0) : ℝ) ≤ max ((w x : ℝ≥0) : ℝ) ((w y : ℝ≥0) : ℝ)
    exact_mod_cast w.map_add x y)
  obtain ⟨v, hv⟩ := exists_valuation_extends_norm_of_exists_norm_ne_one L ⟨x₀, hx₀, fun h => hx₁ (NNReal.eq (by rw [NNReal.coe_one]; exact h))⟩
  exact ⟨v, fun x => NNReal.eq (hv x)⟩

end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
