import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TaylorMapIntegralCoeff
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.TaylorMaps
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {r c d : ℕ}
  {e : Fin r → Kˣ} {Q : Set (k × (Fin r → ℤ))} {y : Fin c → K} {W : Fin d → K}

lemma apply_laurentMonomial_of_eq_taylorMapIntegralCoeff (hQ : IsPolytopeMonoid vk Q) (hLI : LogMonomialsLinearIndependent (k := k) e Q y W) (T : K) (τ : K →ₐ[k] MvPowerSeries (TaylorVariables r c d) K)
    (hτ : ∀ p : monoidTermAlgebra (vk := vk) e Q y W, τ p = taylorMapIntegralCoeff hQ hLI T p) (a : Fin r → ℤ) :
    τ (laurentMonomial e a) = C (laurentMonomial e a) * Units.val (prodZPowHom (oneAddUnit (c := c) (d := d) T) a).toMul := by
  obtain ⟨b, hb0, hb⟩ : ∃ b : k, b ≠ 0 ∧ (b, a) ∈ Q := by
    have hQ' := hQ
    obtain ⟨m, t, -, hQt⟩ := hQ'
    obtain ⟨c', hc0, -, hc⟩ := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.exists_integral_mul_mem_polytopeMonoid (vk := vk) t ((1 : k), a)
    have hc' : (c' * 1, a) ∈ polytopeMonoid vk t := hc
    rw [mul_one] at hc'
    exact ⟨c', hc0, by rw [hQt]; exact hc'⟩
  have hmem : monomialTerm e (b, a) ∈ monoidTermAlgebra (vk := vk) e Q y W := Algebra.subset_adjoin (Or.inl (Or.inl ⟨(b, a), hb, rfl⟩))
  have h1 := taylorMapIntegralCoeff_monomialTerm hQ hLI T (b, a) hb hmem
  rw [← hτ] at h1
  have ht : monomialTerm e (b, a) = b • laurentMonomial e a := by rw [Algebra.smul_def]; rfl
  have hC : (C (b • laurentMonomial e a) : MvPowerSeries (TaylorVariables r c d) K) = b • C (laurentMonomial e a) := by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, MvPowerSeries.algebraMap_apply]
  have h2 : b • τ (laurentMonomial e a) = b • (C (laurentMonomial e a) * Units.val (prodZPowHom (oneAddUnit (c := c) (d := d) T) a).toMul) := by
    rw [← map_smul τ b (laurentMonomial e a), ← ht]
    refine h1.trans ?_
    rw [ht, hC, smul_mul_assoc]
  have h3 := congrArg (fun z => b⁻¹ • z) h2
  simp only [inv_smul_smul₀ hb0] at h3
  exact h3

lemma apply_variable_of_eq_taylorMapIntegralCoeff (hQ : IsPolytopeMonoid vk Q) (hLI : LogMonomialsLinearIndependent (k := k) e Q y W) (T : K) (τ : K →ₐ[k] MvPowerSeries (TaylorVariables r c d) K)
    (hτ : ∀ p : monoidTermAlgebra (vk := vk) e Q y W, τ p = taylorMapIntegralCoeff hQ hLI T p) (j : Fin c ⊕ Fin d) :
    τ (Sum.elim y W j) = C (Sum.elim y W j) + C T * X (Sum.inr j) := by
  have hmem : Sum.elim y W j ∈ monoidTermAlgebra (vk := vk) e Q y W := Algebra.subset_adjoin (by
    rcases j with j | j
    · exact Or.inl (Or.inr ⟨j, rfl⟩)
    · exact Or.inr ⟨j, rfl⟩)
  have h1 := taylorMapIntegralCoeff_variable hQ hLI T j hmem
  rw [← hτ] at h1
  exact h1

theorem isTaylorMap_of_eq_taylorMapIntegralCoeff (hQ : IsPolytopeMonoid vk Q) (hLI : LogMonomialsLinearIndependent (k := k) e Q y W)
    (T : K) (τ : K →ₐ[k] MvPowerSeries (TaylorVariables r c d) K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (hτ : ∀ p : monoidTermAlgebra (vk := vk) e Q y W, τ p = taylorMapIntegralCoeff hQ hLI T p) : IsTaylorMap (k := k) e y W T τ := by
  refine ⟨h0, fun i => ?_, fun i => apply_variable_of_eq_taylorMapIntegralCoeff hQ hLI T τ hτ (Sum.inl i), fun i => apply_variable_of_eq_taylorMapIntegralCoeff hQ hLI T τ hτ (Sum.inr i)⟩
  have h2 := apply_laurentMonomial_of_eq_taylorMapIntegralCoeff hQ hLI T τ hτ (Pi.single i 1)
  have h3 : laurentMonomial e (Pi.single i 1) = (e i : K) := by
    rw [laurentMonomial]; exact congrArg Units.val (prodZPowHom_single e i)
  rw [h3, prodZPowHom_single, coe_oneAddUnit] at h2
  exact h2

theorem algHom_ext_of_formallyEtale [Algebra.FormallyEtale (monoidTermAlgebra (vk := vk) e Q y W) K] {σ : Type}
    (τ τ' : K →ₐ[k] MvPowerSeries σ K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (h0' : ∀ f, constantCoeff (τ' f) = f) (he : ∀ i, τ (e i) = τ' (e i)) (hy : ∀ i, τ (y i) = τ' (y i))
    (hW : ∀ i, τ (W i) = τ' (W i)) : τ = τ' := by
  have hP : monoidTermAlgebra (vk := vk) e Q y W ≤ AlgHom.equalizer (τ.restrictScalars vk.integer) (τ'.restrictScalars vk.integer) := by
    refine Algebra.adjoin_le ?_
    rintro x ((⟨q, _, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · have hm : (τ : K →+* MvPowerSeries σ K) (laurentMonomial e q.2) = (τ' : K →+* MvPowerSeries σ K) (laurentMonomial e q.2) := by
        rw [map_laurentMonomial, map_laurentMonomial]
        have : ∀ i, Units.map (τ : K →+* MvPowerSeries σ K).toMonoidHom (e i) =
            Units.map (τ' : K →+* MvPowerSeries σ K).toMonoidHom (e i) := fun i => Units.ext (he i)
        simp only [this]
      show (τ : K →+* MvPowerSeries σ K) (algebraMap k K q.1 * laurentMonomial e q.2) =
        (τ' : K →+* MvPowerSeries σ K) (algebraMap k K q.1 * laurentMonomial e q.2)
      rw [map_mul, map_mul, hm]
      exact congrArg (· * _) ((τ.commutes q.1).trans (τ'.commutes q.1).symm)
    · exact hy i
    · exact hW i
  have := ringHom_ext_of_formallyUnramified (P := monoidTermAlgebra (vk := vk) e Q y W) (S := K) (τ : K →+* MvPowerSeries σ K) τ'
    (RingHom.ext fun p => hP p.2) (fun s => by
      change constantCoeff (τ s) = constantCoeff (τ' s)
      rw [h0, h0'])
  exact AlgHom.coe_ringHom_injective this

end
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.TaylorMaps
