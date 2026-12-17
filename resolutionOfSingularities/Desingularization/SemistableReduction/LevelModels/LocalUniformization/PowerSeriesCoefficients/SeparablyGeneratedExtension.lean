import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.PowerSeriesDeformation
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TranslationGroupLaw
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem eqOn_adjoin {K L : Type u} [Field K] [Algebra k K] [CommRing L] [Algebra k L] (S : Set K)
    (φ ψ : K →ₐ[k] L) (h : ∀ f ∈ S, φ f = ψ f) : ∀ f ∈ IntermediateField.adjoin k S, φ f = ψ f := by
  intro f hf
  induction hf using IntermediateField.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap x => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | mul x y _ _ hx hy => simp [hx, hy]
  | inv x _ hx =>
    by_cases h0 : x = 0
    · simp [h0]
    have h1 : φ x * φ x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
    have h2 : ψ x * ψ x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
    calc φ x⁻¹ = φ x⁻¹ * (ψ x * ψ x⁻¹) := by rw [h2, mul_one]
      _ = (φ x * φ x⁻¹) * ψ x⁻¹ := by rw [← hx]; ring
      _ = ψ x⁻¹ := by rw [h1, one_mul]

theorem algHom_ext_of_adjoin_eq_top {K L : Type u} [Field K] [Algebra k K] [CommRing L] [Algebra k L] (S : Set K)
    (φ ψ : K →ₐ[k] L) (hS : IntermediateField.adjoin k S = ⊤) (h : ∀ f ∈ S, φ f = ψ f) : φ = ψ := by
  ext f
  exact eqOn_adjoin S φ ψ h f (by rw [hS]; trivial)

theorem eq_of_constantCoeff_eq_of_isSeparablyGenerated {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] {σ ι : Type} (x : ι → K)
    (φ ψ : K →ₐ[k] MvPowerSeries σ L) (hsep : IsSeparablyGenerated vk x)
    (hc : ∀ f, constantCoeff (φ f) = constantCoeff (ψ f)) (hx : ∀ i, φ (x i) = ψ (x i)) : φ = ψ := by
  set F := IntermediateField.adjoin k (Set.range x)
  have hF : ∀ f ∈ F, φ f = ψ f :=
    eqOn_adjoin _ φ ψ (by rintro _ ⟨i, rfl⟩; exact hx i)
  refine AlgHom.ext fun f => ?_
  have hs : (minpoly F f).Separable := hsep f
  set P := minpoly F f
  set g : F →+* MvPowerSeries σ L := φ.toRingHom.comp (algebraMap F K)
  have hg : ψ.toRingHom.comp (algebraMap F K) = g := by
    refine RingHom.ext fun a => ?_
    exact (hF a a.2).symm
  have ea : P.eval₂ g (φ f) = 0 := by
    have := Polynomial.hom_eval₂ P (algebraMap F K) φ.toRingHom f
    rw [← Polynomial.aeval_def, minpoly.aeval, map_zero] at this
    exact this.symm
  have eb : P.eval₂ g (ψ f) = 0 := by
    have := Polynomial.hom_eval₂ P (algebraMap F K) ψ.toRingHom f
    rw [← Polynomial.aeval_def, minpoly.aeval, map_zero, hg] at this
    exact this.symm
  set Q := P.map g
  set D := φ f - ψ f
  obtain ⟨w, hw⟩ := Polynomial.binomExpansion Q (ψ f) D
  have hsum : ψ f + D = φ f := by simp [D]
  rw [hsum, Polynomial.eval_map, Polynomial.eval_map, ea, eb, Polynomial.derivative_map,
    Polynomial.eval_map] at hw
  have hz : D * (P.derivative.eval₂ g (ψ f) + w * D) = 0 := by linear_combination -hw
  set c : MvPowerSeries σ L →+* L := constantCoeff
  set g' : K →+* L := c.comp φ.toRingHom
  have hD : c D = 0 := by simp [c, D, hc f]
  have hu : IsUnit (P.derivative.eval₂ g (ψ f) + w * D) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    change c _ ≠ 0
    rw [map_add, map_mul, hD, mul_zero, add_zero, Polynomial.hom_eval₂]
    have hcb : c (ψ f) = g' f := by simp [c, g', hc f]
    have hcg : c.comp g = g'.comp (algebraMap F K) := rfl
    rw [hcb, hcg, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def]
    intro h0
    exact hs.aeval_derivative_ne_zero (minpoly.aeval F f) ((map_eq_zero_iff g' g'.injective).1 h0)
  have hD0 : D = 0 := by
    have := congrArg (· * hu.unit⁻¹.1) hz
    simpa [mul_assoc] using this
  exact sub_eq_zero.1 hD0

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TranslationGroupLaw
