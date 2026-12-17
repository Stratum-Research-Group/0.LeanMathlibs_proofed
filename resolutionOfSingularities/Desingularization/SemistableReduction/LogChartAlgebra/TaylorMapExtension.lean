import Desingularization.SemistableReduction.LogChartAlgebra.TaylorMap
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.TaylorMaps
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r c d : ℕ}
  {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K} {W : Fin d → K}

lemma apply_laurentMonomial_of_extend_taylorMap (hLI : MonomialsLinearIndependent (k := k) e Q y W) (T : K) (τ : K →ₐ[k] MvPowerSeries (TaylorVars r c d) K)
    (hτ : ∀ p : monomialSubalgebra (k := k) e Q y W, τ p = taylorMap hLI T p) (a : Fin r → ℤ) (ha : a ∈ Q) :
    τ (laurentMonomial e a) = C (laurentMonomial e a) * Units.val (zpowProdHom (oneAddMulXUnit (c := c) (d := d) T) a).toMul := by
  have h1 := taylorMap_monomial hLI T (⟨a, ha⟩, 0) (laurentMonomial e a) (by simp)
  rw [← hτ] at h1
  refine h1.trans ?_
  rw [monomialHom_apply]
  simp [taylorMonomialHom, laurentMonomialHom]

lemma apply_variable_of_extend_taylorMap (hLI : MonomialsLinearIndependent (k := k) e Q y W) (T : K) (τ : K →ₐ[k] MvPowerSeries (TaylorVars r c d) K)
    (hτ : ∀ p : monomialSubalgebra (k := k) e Q y W, τ p = taylorMap hLI T p) (j : Fin c ⊕ Fin d) :
    τ (Sum.elim y W j) = C (Sum.elim y W j) + C T * X (Sum.inr j) := by
  have h1 := taylorMap_monomial hLI T (0, Finsupp.single j 1) (Sum.elim y W j) (by simp [laurentMonomial_zero])
  rw [← hτ] at h1
  refine h1.trans ?_
  rw [monomialHom_apply]
  simp [taylorMonomialHom, translatedVariables]

theorem isTaylorMap_of_extend_taylorMap (hLI : MonomialsLinearIndependent (k := k) e Q y W) (hcl : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
    (T : K) (τ : K →ₐ[k] MvPowerSeries (TaylorVars r c d) K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (hτ : ∀ p : monomialSubalgebra (k := k) e Q y W, τ p = taylorMap hLI T p) : IsTaylorMap (k := k) e y W T τ := by
  refine ⟨h0, fun i => ?_, fun i => apply_variable_of_extend_taylorMap hLI T τ hτ (Sum.inl i), fun i => apply_variable_of_extend_taylorMap hLI T τ hτ (Sum.inr i)⟩
  let F1 : (Fin r → ℤ) →+ Additive (MvPowerSeries (TaylorVars r c d) K)ˣ :=
    (MonoidHom.toAdditive (Units.map (τ : K →+* MvPowerSeries (TaylorVars r c d) K).toMonoidHom)).comp (zpowProdHom e)
  let F2 : (Fin r → ℤ) →+ Additive (MvPowerSeries (TaylorVars r c d) K)ˣ :=
    (MonoidHom.toAdditive (Units.map (C : K →+* MvPowerSeries (TaylorVars r c d) K).toMonoidHom)).comp (zpowProdHom e) +
      zpowProdHom (oneAddMulXUnit (c := c) (d := d) T)
  have hv : ∀ a, ((F1 a).toMul : MvPowerSeries (TaylorVars r c d) K) = τ (laurentMonomial e a) ∧
      ((F2 a).toMul : MvPowerSeries (TaylorVars r c d) K) = C (laurentMonomial e a) * Units.val (zpowProdHom (oneAddMulXUnit (c := c) (d := d) T) a).toMul :=
    fun a => ⟨rfl, rfl⟩
  have hEq : F1 = F2 := AddMonoidHom.eq_of_eqOn_dense hcl (fun a ha => by
    apply Additive.toMul.injective
    apply Units.ext
    rw [(hv a).1, (hv a).2]
    exact apply_laurentMonomial_of_extend_taylorMap hLI T τ hτ a ha)
  have h2 := (hv (Pi.single i 1)).1
  rw [hEq, (hv (Pi.single i 1)).2] at h2
  have h3 : laurentMonomial e (Pi.single i 1) = (e i : K) := by
    rw [laurentMonomial]; exact congrArg Units.val (zpowProdHom_single e i)
  rw [h3, zpowProdHom_single, coe_oneAddMulXUnit] at h2
  exact h2.symm

theorem powerSeries_algHom_ext_of_formallyEtale [Algebra.FormallyEtale (monomialSubalgebra (k := k) e Q y W) K] {σ : Type}
    (τ τ' : K →ₐ[k] MvPowerSeries σ K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (h0' : ∀ f, constantCoeff (τ' f) = f) (he : ∀ i, τ (e i) = τ' (e i)) (hy : ∀ i, τ (y i) = τ' (y i))
    (hW : ∀ i, τ (W i) = τ' (W i)) : τ = τ' := by
  have hP : monomialSubalgebra (k := k) e Q y W ≤ AlgHom.equalizer τ τ' := by
    refine Algebra.adjoin_le ?_
    rintro x ((⟨a, _, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · show (τ : K →+* MvPowerSeries σ K) (laurentMonomial e a) = (τ' : K →+* MvPowerSeries σ K) (laurentMonomial e a)
      rw [map_laurentMonomial, map_laurentMonomial]
      have : ∀ i, Units.map (τ : K →+* MvPowerSeries σ K).toMonoidHom (e i) =
          Units.map (τ' : K →+* MvPowerSeries σ K).toMonoidHom (e i) := fun i => Units.ext (he i)
      simp only [this]
    · exact hy i
    · exact hW i
  have := powerSeries_ringHom_ext_of_formallyUnramified (P := monomialSubalgebra (k := k) e Q y W) (S := K) (τ : K →+* MvPowerSeries σ K) τ'
    (RingHom.ext fun p => hP p.2) (fun s => by
      change constantCoeff (τ s) = constantCoeff (τ' s)
      rw [h0, h0'])
  exact AlgHom.coe_ringHom_injective this

end
end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.TaylorMaps
