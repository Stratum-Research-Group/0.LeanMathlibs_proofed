import Mathlib

namespace Foliation.AllRanks.Global.Assembly

theorem saturated_of_flat {O O' : Type*} [CommRing O] [CommRing O'] [Algebra O O'] [Module.Flat O O']
    {ι : Type*} [Fintype ι] {n : ℕ} (M : Fin n → ι → O) (Δ : O)
    (hsat : ∀ (β : ι → O) (v : Fin n → O), (∀ i, ∑ l, M i l * β l = Δ * v i) →
      ∃ β₀ : ι → O, ∀ l, β l = Δ * β₀ l)
    (γ : ι → O') (y : Fin n → O')
    (hrel : ∀ i, ∑ l, algebraMap O O' (M i l) * γ l = algebraMap O O' Δ * y i) :
    ∃ c : ι → O', ∀ l, γ l = algebraMap O O' Δ * c l := by
  classical
  let xv : ι ⊕ Fin n → O' := Sum.elim γ y
  let x : ((ι ⊕ Fin n) →₀ O) →ₗ[O] O' := Finsupp.linearCombination O xv
  let rv : Fin n → ((ι ⊕ Fin n) →₀ O) := fun i =>
    (∑ l, Finsupp.single (Sum.inl l) (M i l)) - Finsupp.single (Sum.inr i) Δ
  let f : (Fin n →₀ O) →ₗ[O] ((ι ⊕ Fin n) →₀ O) := Finsupp.linearCombination O rv
  have hx : x ∘ₗ f = 0 := by
    ext i
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, f,
      Finsupp.linearCombination_single, one_smul, rv, map_sub, map_sum, x, xv, Sum.elim_inl, Sum.elim_inr,
      Algebra.smul_def, LinearMap.zero_comp, LinearMap.zero_apply]
    rw [hrel i, sub_self]
  obtain ⟨k', a, y', hxa, haf⟩ := Module.Flat.exists_factorization_of_comp_eq_zero_of_free hx
  have hj : ∀ j : Fin k', ∃ β₀ : ι → O, ∀ l, a (Finsupp.single (Sum.inl l) 1) j = Δ * β₀ l := by
    intro j
    refine hsat (fun l => a (Finsupp.single (Sum.inl l) 1) j) (fun i => a (Finsupp.single (Sum.inr i) 1) j)
      fun i => ?_
    have h0 : a (rv i) = 0 := by
      have := LinearMap.congr_fun haf (Finsupp.single i 1)
      simpa [f, Finsupp.linearCombination_single] using this
    have h1 := congrArg (fun v => v j) h0
    simp only [rv, map_sub, map_sum, ← Finsupp.smul_single_one (Sum.inl _) (M i _),
      ← Finsupp.smul_single_one (Sum.inr i) Δ, map_smul, Finsupp.coe_sub, Pi.sub_apply,
      Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Finsupp.coe_zero, Pi.zero_apply] at h1
    linear_combination h1
  choose β₀ hβ₀ using hj
  have hy' : ∀ w : Fin k' →₀ O, y' w = ∑ j, w j • y' (Finsupp.single j 1) := by
    intro w
    conv_lhs => rw [← Finsupp.univ_sum_single w]
    simp only [map_sum, ← Finsupp.smul_single_one _ (w _), map_smul]
  refine ⟨fun l => ∑ j, β₀ j l • y' (Finsupp.single j 1), fun l => ?_⟩
  have e1 : γ l = x (Finsupp.single (Sum.inl l) 1) := by
    simp [x, xv, Finsupp.linearCombination_single]
  rw [e1, hxa, LinearMap.comp_apply, hy', Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hβ₀ j l, Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]

end Foliation.AllRanks.Global.Assembly
