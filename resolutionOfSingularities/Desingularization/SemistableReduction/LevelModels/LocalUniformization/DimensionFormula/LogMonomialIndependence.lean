import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ChartMonomialTerms
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem finsupp_prod_pow_eq_prod {ι : Type*} [Fintype ι] (m : ι →₀ ℕ) (f : ι → K) :
    (m.prod fun i n => f i ^ n) = ∏ i, f i ^ m i :=
  Finsupp.prod_fintype _ _ (fun _ => pow_zero _)

theorem logMonomialsLinearIndependent_of_algebraicIndependent {r c d : ℕ} (e : Fin r → Kˣ) (Q : Set (k × (Fin r → ℤ))) (y : Fin c → K)
    (W : Fin d → K) (h : AlgebraicIndependent k (Sum.elim (fun i => (e i : K)) (Sum.elim y W))) :
    LogMonomialsLinearIndependent (k := k) e Q y W := by
  classical
  unfold LogMonomialsLinearIndependent
  rw [linearIndependent_iff']
  intro s g hsum t0 ht0
  let b : Fin r → ℕ := fun i => ∑ t ∈ s, ((t.1 : Fin r → ℤ) i).natAbs
  have hb : ∀ t ∈ s, ∀ i, 0 ≤ (t.1 : Fin r → ℤ) i + b i := by
    intro t ht i
    have h1 : ((t.1 : Fin r → ℤ) i).natAbs ≤ b i :=
      Finset.single_le_sum (f := fun t : (Fin r → ℤ) × ((Fin c ⊕ Fin d) →₀ ℕ) => ((t.1 : Fin r → ℤ) i).natAbs)
        (fun _ _ => Nat.zero_le _) ht
    have h2 : (-(t.1 : Fin r → ℤ) i) ≤ (((t.1 : Fin r → ℤ) i).natAbs : ℤ) := by
      rw [← Int.natAbs_neg]; exact Int.le_natAbs
    have h3 : (((t.1 : Fin r → ℤ) i).natAbs : ℤ) ≤ (b i : ℤ) := by exact_mod_cast h1
    linarith
  let ex : (Fin r → ℤ) × ((Fin c ⊕ Fin d) →₀ ℕ) → (Fin r ⊕ Fin c ⊕ Fin d) →₀ ℕ := fun t =>
    Finsupp.sumElim (Finsupp.equivFunOnFinite.symm fun i => ((t.1 : Fin r → ℤ) i + b i).toNat) t.2
  let B : Fin r → ℤ := fun i => (b i : ℤ)
  have hev : ∀ t ∈ s, MvPolynomial.aeval (Sum.elim (fun i => (e i : K)) (Sum.elim y W))
      (MvPolynomial.monomial (ex t) (1 : k)) =
      laurentMonomial e B * (laurentMonomial e (t.1 : Fin r → ℤ) * t.2.prod fun i n => Sum.elim y W i ^ n) := by
    intro t ht
    rw [MvPolynomial.aeval_monomial, map_one, one_mul, finsupp_prod_pow_eq_prod, finsupp_prod_pow_eq_prod,
      Fintype.prod_sum_type]
    simp only [ex, Finsupp.sumElim_apply, Sum.elim_inl, Sum.elim_inr, Finsupp.coe_equivFunOnFinite_symm]
    rw [← mul_assoc, ← laurentMonomial_add]
    congr 1
    simp only [laurentMonomial, Units.coe_prod, Units.val_zpow_eq_zpow_val]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← zpow_natCast, Int.toNat_of_nonneg (hb t ht i)]
    simp [B, add_comm]
  have hinj : ∀ t ∈ s, ∀ t' ∈ s, ex t = ex t' → t = t' := by
    intro t ht t' ht' heq
    have h1 : ∀ i, (t.1 : Fin r → ℤ) i = (t'.1 : Fin r → ℤ) i := by
      intro i
      have := congrArg (fun m => m (Sum.inl i)) heq
      simp only [ex, Finsupp.sumElim_apply, Sum.elim_inl, Finsupp.coe_equivFunOnFinite_symm] at this
      have a1 := hb t ht i
      have a2 := hb t' ht' i
      omega
    have h2 : t.2 = t'.2 := by
      ext j
      have := congrArg (fun m => m (Sum.inr j)) heq
      simpa [ex, Finsupp.sumElim_apply] using this
    exact Prod.ext (funext h1) h2
  let p : MvPolynomial (Fin r ⊕ Fin c ⊕ Fin d) k := ∑ t ∈ s, MvPolynomial.monomial (ex t) (g t)
  have hp : MvPolynomial.aeval (Sum.elim (fun i => (e i : K)) (Sum.elim y W)) p = 0 := by
    simp only [p, map_sum]
    have : ∀ t ∈ s, MvPolynomial.aeval (Sum.elim (fun i => (e i : K)) (Sum.elim y W))
        (MvPolynomial.monomial (ex t) (g t)) =
        laurentMonomial e B * (g t • (laurentMonomial e (t.1 : Fin r → ℤ) * t.2.prod fun i n => Sum.elim y W i ^ n)) := by
      intro t ht
      rw [show MvPolynomial.monomial (ex t) (g t) = g t • MvPolynomial.monomial (ex t) (1 : k) by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul, hev t ht, mul_smul_comm]
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, hsum, mul_zero]
  have hp0 := h.eq_zero_of_aeval_eq_zero p hp
  have hc := congrArg (MvPolynomial.coeff (ex t0)) hp0
  simp only [p, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, MvPolynomial.coeff_zero_apply] at hc
  rw [Finset.sum_eq_single t0] at hc
  · simpa using hc
  · intro t ht hne
    rw [if_neg]
    exact fun h' => hne (hinj t ht t0 ht0 h')
  · intro h'; exact absurd ht0 h'

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints
