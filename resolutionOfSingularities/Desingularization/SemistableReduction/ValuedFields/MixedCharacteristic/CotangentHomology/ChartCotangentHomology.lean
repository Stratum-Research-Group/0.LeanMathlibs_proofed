import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CotangentHomology.DerivationVanishing
open Algebra
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.CotangentHomology

variable {O Rs M : Type*} [CommRing O] [CommRing Rs] [Algebra O Rs] [AddCommGroup M] [Module O M] [Module Rs M]
  [IsScalarTower O Rs M]

theorem derivation_sum_apply {ι : Type*} (s : Finset ι) (F : ι → Derivation O Rs M) (f : Rs) : (∑ j ∈ s, F j) f = ∑ j ∈ s, F j f := by
  have h := map_sum (Derivation.coeFnAddMonoidHom : Derivation O Rs M →+ Rs → M) F s
  have h2 := congrFun h f
  rw [Finset.sum_apply] at h2
  exact h2

variable {r : ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q] (x0 : Rs) (x : Fin r → Rs) (u : Q → Rs) (ϖ : O)

def exceptionalDivisor (D' : Derivation O Rs M) : Fin r ⊕ Q → M :=
  Sum.elim (fun i => (x0 * ∏ l ∈ Finset.univ.erase i, x l) • D' (x i)) (fun q => algebraMap O Rs ϖ • D' (u q))

theorem firstCotangentHomology_subsingleton_chart (hprod : x0 * ∏ i, x i = algebraMap O Rs ϖ) (δ : Fin r ⊕ Q → Derivation O Rs Rs)
    (hδ : ∀ i j, δ i (Sum.elim x u j) = if i = j then Sum.elim x (fun _ => 1) j else 0)
    (hδ0 : ∀ i, δ i x0 = Sum.elim (fun _ => -x0) (fun _ => 0) i) (D' : Derivation O Rs M)
    (θ : Rs) (P : Polynomial Rs) (hPc : ∀ i, P.coeff i ∈ Algebra.adjoin O (insert x0 (Set.range (Sum.elim x u))))
    (hPθ : P.eval θ = 0) (hu : IsUnit (P.derivative.eval θ))
    (hfrac : ∀ f : Rs, ∃ a ∈ Algebra.adjoin O (insert θ (insert x0 (Set.range (Sum.elim x u)))),
      ∃ b ∈ Algebra.adjoin O (insert θ (insert x0 (Set.range (Sum.elim x u)))), IsUnit b ∧ f * b = a) (f : Rs) :
    algebraMap O Rs ϖ • D' f = ∑ j, δ j f • exceptionalDivisor x0 x u ϖ D' j := by
  let Δ : Derivation O Rs M := algebraMap O Rs ϖ • D' -
    ∑ j, (LinearMap.toSpanSingleton Rs M (exceptionalDivisor x0 x u ϖ D' j)).compDer (δ j)
  have hΔ : ∀ f, Δ f = algebraMap O Rs ϖ • D' f - ∑ j, δ j f • exceptionalDivisor x0 x u ϖ D' j := by
    intro f
    simp only [Δ, Derivation.sub_apply, Derivation.smul_apply, derivation_sum_apply]
    rfl
  have key : Δ f = 0 := by
    refine derivation_apply_eq_zero Δ _ θ P hPc hPθ hu hfrac ?_ f
    rintro y (rfl | ⟨j, rfl⟩)
    · rw [hΔ, sub_eq_zero]
      simp only [hδ0, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_smul, Finset.sum_const_zero, add_zero, exceptionalDivisor]
      have h1 : D' (y * ∏ i, x i) = 0 := by rw [hprod]; exact D'.map_algebraMap ϖ
      rw [Derivation.leibniz, leibniz_prod] at h1
      have h2 : (∏ i, x i) • D' y = - (y • ∑ i, (∏ j ∈ Finset.univ.erase i, x j) • D' (x i)) := by
        rw [eq_neg_iff_add_eq_zero, add_comm]; exact h1
      rw [← hprod, mul_smul, h2, smul_neg, ← Finset.smul_sum, neg_smul]
      congr 2
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => (mul_smul _ _ _).symm
    · rw [hΔ, sub_eq_zero]
      simp only [hδ, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rcases j with i | q
      · simp only [Sum.elim_inl, exceptionalDivisor]
        rw [← mul_smul, ← hprod, mul_left_comm, Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      · simp only [Sum.elim_inr, exceptionalDivisor, one_smul]
  rw [hΔ, sub_eq_zero] at key
  exact key

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.CotangentHomology
