import Desingularization.WeakFactorization.WallCharts.TorusQuotientCharts.LogCoordinates
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.WallCharts.TorusQuotientCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization
universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {C : ToricChart k K}
variable {r : ℕ} (ψ : C.weightHom.ker ≃+ (Fin r → ℤ))

open Finsupp in
private theorem linearIndependent_unitMonomial_mul_of_algebraicIndependent {r m : ℕ} (u : Fin r → Kˣ)
    (y : Fin m → K) (hind : AlgebraicIndependent k (Sum.elim (fun i => (u i : K)) y)) :
    LinearIndependent k (fun t : (Fin r → ℤ) × (Fin m →₀ ℕ) =>
      ((∏ i, u i ^ t.1 i : Kˣ) : K) * t.2.prod fun j n => y j ^ n) := by
  set x : Fin r ⊕ Fin m → K := Sum.elim (fun i => (u i : K)) y with hx
  have hw : LinearIndependent k
      (fun e : (Fin r ⊕ Fin m) →₀ ℕ => MvPolynomial.aeval x (MvPolynomial.monomial e (1 : k))) := by
    have h0 := (MvPolynomial.basisMonomials (Fin r ⊕ Fin m) k).linearIndependent
    have h1 := h0.map' (MvPolynomial.aeval x).toLinearMap
      (LinearMap.ker_eq_bot.2 ((algebraicIndependent_iff_injective_aeval).1 hind))
    have heq : (⇑(MvPolynomial.aeval x).toLinearMap ∘ ⇑(MvPolynomial.basisMonomials (Fin r ⊕ Fin m) k)) =
        fun e => MvPolynomial.aeval x (MvPolynomial.monomial e (1 : k)) := by
      funext e; simp [MvPolynomial.coe_basisMonomials]
    rw [heq] at h1
    exact h1
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ t ∈ s, ∀ i, 0 ≤ t.1 i + N := by
    refine ⟨s.sup fun t => Finset.univ.sup fun i => (t.1 i).natAbs, fun t ht i => ?_⟩
    have h1 : (t.1 i).natAbs ≤ s.sup fun t => Finset.univ.sup fun i => (t.1 i).natAbs :=
      le_trans (Finset.le_sup (f := fun i => (t.1 i).natAbs) (Finset.mem_univ i))
        (Finset.le_sup (f := fun t : (Fin r → ℤ) × (Fin m →₀ ℕ) => Finset.univ.sup fun i => (t.1 i).natAbs) ht)
    have h2 : ((t.1 i).natAbs : ℤ) ≤ ((s.sup fun t => Finset.univ.sup fun i => (t.1 i).natAbs : ℕ) : ℤ) := by
      exact_mod_cast h1
    have h3 : -(t.1 i) ≤ ((t.1 i).natAbs : ℤ) := by
      rw [Int.natCast_natAbs]; exact neg_le_abs _
    linarith
  let E : (Fin r → ℤ) × (Fin m →₀ ℕ) → (Fin r ⊕ Fin m) →₀ ℕ := fun t =>
    equivFunOnFinite.symm (Sum.elim (fun i => (t.1 i + N).toNat) (fun j => t.2 j))
  have hEl : ∀ t i, E t (Sum.inl i) = (t.1 i + N).toNat := fun t i => rfl
  have hEr : ∀ t j, E t (Sum.inr j) = t.2 j := fun t j => rfl
  let U : Kˣ := ∏ i : Fin r, u i ^ (N : ℤ)
  have hE : ∀ t ∈ s, MvPolynomial.aeval x (MvPolynomial.monomial (E t) (1 : k)) =
      (U : K) * (((∏ i, u i ^ t.1 i : Kˣ) : K) * t.2.prod fun j n => y j ^ n) := by
    intro t ht
    rw [MvPolynomial.aeval_monomial, map_one, one_mul, prod_fintype _ _ (by simp),
      Fintype.prod_sum_type, prod_fintype _ _ (by simp), ← mul_assoc]
    congr 1
    show _ = ((∏ i : Fin r, u i ^ (N : ℤ) : Kˣ) : K) * _
    rw [← Units.val_mul, ← Finset.prod_mul_distrib, Units.coe_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hEl, hx, Sum.elim_inl, ← zpow_add, ← Units.val_pow_eq_pow_val, ← zpow_natCast,
      Int.toNat_of_nonneg (hN t ht i), add_comm]
  have hinj : Set.InjOn E (s : Set ((Fin r → ℤ) × (Fin m →₀ ℕ))) := by
    intro a ha b hb h
    refine Prod.ext (funext fun i => ?_) (DFunLike.ext _ _ fun j => ?_)
    · have h1 := congrArg (fun n : ℕ => (n : ℤ)) (congrArg (fun e => e (Sum.inl i)) h)
      simp only [hEl] at h1
      rw [Int.toNat_of_nonneg (hN a ha i), Int.toNat_of_nonneg (hN b hb i)] at h1
      linarith
    · simpa only [hEr] using congrArg (fun e => e (Sum.inr j)) h
  have hws := hw.comp (fun t : s => E t) (fun a b h => Subtype.ext (hinj a.2 b.2 h))
  have hmul := hws.map' (LinearMap.mulLeft k ((U⁻¹ : Kˣ) : K))
    (LinearMap.ker_eq_bot.2 (mul_right_injective₀ (Units.ne_zero _)))
  have heq : (⇑(LinearMap.mulLeft k ((U⁻¹ : Kˣ) : K)) ∘ (fun e : (Fin r ⊕ Fin m) →₀ ℕ =>
      MvPolynomial.aeval x (MvPolynomial.monomial e (1 : k))) ∘ fun t : s => E t) =
      (fun t : (Fin r → ℤ) × (Fin m →₀ ℕ) => ((∏ i, u i ^ t.1 i : Kˣ) : K) * t.2.prod fun j n => y j ^ n) ∘
        Subtype.val := by
    funext t
    simp only [Function.comp_apply, LinearMap.mulLeft_apply]
    rw [hE t t.2, Units.inv_mul_cancel_left]
  rw [heq] at hmul
  exact hmul

theorem isCharacterFamily_of_algebraicIndependent {c' d : ℕ} (v' : Fin c' → K) (W : Fin d → K)
    (hind : AlgebraicIndependent k (Sum.elim (fun i => (unitBasis ψ i : K)) (Sum.elim v' W))) :
    Desingularization.SemistableReduction.BallFamilies.IsCharacterSystem k (fun m : C.weightHom.ker => C.monomial m) (Fin.append v' W) := by
  refine ⟨?_, fun a b => ?_, ?_⟩
  · simpa using (chartMonomial_zero (C := C))
  · simpa using chartMonomial_add (C := C) (a : Fin C.dim → ℤ) b
  · have hy : AlgebraicIndependent k (Sum.elim (fun i => (unitBasis ψ i : K)) (Fin.append v' W)) := by
      have h := hind.comp (Sum.map id finSumFinEquiv.symm)
        (Sum.map_injective.2 ⟨Function.injective_id, finSumFinEquiv.symm.injective⟩)
      convert h using 1
      funext z
      rcases z with i | j
      · rfl
      · simp only [Function.comp_apply, Sum.map_inr, Sum.elim_inr]
        refine Fin.addCases (fun i => ?_) (fun i => ?_) j
        · simp [Fin.append_left, finSumFinEquiv_symm_apply_castAdd]
        · simp [Fin.append_right, finSumFinEquiv_symm_apply_natAdd]
    have key := (linearIndependent_unitMonomial_mul_of_algebraicIndependent (unitBasis ψ) (Fin.append v' W) hy).comp
      (fun t : C.weightHom.ker × (Fin (c' + d) →₀ ℕ) => (ψ t.1, t.2))
      (fun a b h => by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (ψ.injective h.1) h.2)
    convert key using 1
    funext t
    simp only [Function.comp_apply]
    congr 1
    have h := laurentMonomial_unitBasis ψ (ψ t.1)
    rw [AddEquiv.symm_apply_apply] at h
    rw [← h]
    rfl

end Desingularization.WeakFactorization.WallCharts.TorusQuotientCharts
