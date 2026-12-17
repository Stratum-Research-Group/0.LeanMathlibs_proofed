import Desingularization.LogResolution.AbhyankarInequality.SeparableClosureSimpleRoot
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization.PrimeToPRoots
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
variable {κ₀ : IntermediateField k Ω} {p : ℕ} [hpf : Fact p.Prime] [CharP k p] {r : ℕ} {x : Fin r → Ω}

theorem mem_separableClosureRestrictScalars_of_valuation_eq_one (hκ₀ : ∀ c ∈ κ₀, c ≠ 0 → w c = 1) (hx : Desingularization.MultiplicativelyIndependentValues w x) {t : Ω}
    (ht : t ∈ primeToPRootsOfTerms κ₀ p x) (h1 : w t = 1) : t ∈ separableClosureRestrictScalars κ₀ := by
  obtain ⟨N, hN, c, hc, hc0, a, h⟩ := ht
  have hN0 : N ≠ 0 := by rintro rfl; exact hN (dvd_zero p)
  have ha : a = 0 := eq_zero_of_valuation_mul_prod_zpow_eq_one hx (valuation_eq_one_of_mem_separableClosureRestrictScalars hκ₀ c hc hc0) (by rw [← h, map_pow, h1, one_pow])
  subst ha
  have htc : t ^ N = c := by simpa using h
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  refine mem_separableClosureRestrictScalars_of_simple_root (X ^ N - C c) (monic_X_pow_sub_C c hN0) ?_ (by simp [htc]) ?_
  · intro i; simp only [coeff_sub, coeff_X_pow, coeff_C]
    refine sub_mem ?_ ?_ <;> split_ifs <;> simp [hc]
  · have ht0 : t ≠ 0 := by rintro rfl; rw [zero_pow hN0] at htc; exact hc0 htc.symm
    simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, eval_mul, eval_C, eval_pow,
      eval_X, eval_natCast]
    exact mul_ne_zero (fun h => hN ((CharP.cast_eq_zero_iff Ω p N).1 h)) (pow_ne_zero _ ht0)

theorem isTermSystem_primeToPRootsOfTerms (hκ₀ : ∀ c ∈ κ₀, c ≠ 0 → w c = 1) (hx : Desingularization.MultiplicativelyIndependentValues w x) :
    IsTermSystem w (separableClosureRestrictScalars κ₀) (primeToPRootsOfTerms κ₀ p x) :=
  ⟨fun c hc hc0 => ⟨valuation_eq_one_of_mem_separableClosureRestrictScalars hκ₀ c hc hc0, mem_primeToPRootsOfTerms_of_mem_separableClosure hpf.out.ne_one hc hc0⟩,
    fun h => ne_zero_of_mem_primeToPRootsOfTerms hx.1 h rfl, fun _ hs _ ht => mul_mem_primeToPRootsOfTerms hpf.out hx.1 hs ht, fun _ ht => inv_mem_primeToPRootsOfTerms ht,
    fun _ ht h1 => mem_separableClosureRestrictScalars_of_valuation_eq_one hκ₀ hx ht h1⟩

theorem isTermSystem_monomialTerms (hκ₀ : ∀ c ∈ κ₀, c ≠ 0 → w c = 1) (hx : Desingularization.MultiplicativelyIndependentValues w x) :
    IsTermSystem w κ₀ (monomialTerms κ₀ x) := by
  refine ⟨fun c hc hc0 => ⟨hκ₀ c hc hc0, c, hc, hc0, 0, by simp⟩, ?_, ?_, ?_, ?_⟩
  · rintro ⟨c, _, hc0, a, h⟩; exact mul_ne_zero hc0 (prod_zpow_ne_zero hx.1 a) h.symm
  · rintro s ⟨c, hc, hc0, a, rfl⟩ t ⟨d, hd, hd0, b, rfl⟩
    refine ⟨c * d, mul_mem hc hd, mul_ne_zero hc0 hd0, a + b, ?_⟩
    have : ∏ i, x i ^ (a + b) i = (∏ i, x i ^ a i) * ∏ i, x i ^ b i := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by rw [Pi.add_apply, zpow_add₀ (hx.1 i)]
    rw [this]; ring
  · rintro t ⟨c, hc, hc0, a, rfl⟩
    refine ⟨c⁻¹, inv_mem hc, inv_ne_zero hc0, -a, ?_⟩
    rw [mul_inv, ← Finset.prod_inv_distrib]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by rw [Pi.neg_apply, zpow_neg]
  · rintro t ⟨c, hc, hc0, a, rfl⟩ h1
    have ha : a = 0 := eq_zero_of_valuation_mul_prod_zpow_eq_one hx (hκ₀ c hc hc0) h1
    subst ha; simpa using hc

theorem neg_mem_monomialTerms {t : Ω} (ht : t ∈ monomialTerms κ₀ x) : -t ∈ monomialTerms κ₀ x := by
  obtain ⟨c, hc, hc0, a, rfl⟩ := ht
  exact ⟨-c, neg_mem hc, neg_ne_zero.2 hc0, a, by ring⟩

theorem one_mem_primeToPRootsOfTerms : (1 : Ω) ∈ primeToPRootsOfTerms κ₀ p x := mem_primeToPRootsOfTerms_of_mem_separableClosure hpf.out.ne_one (one_mem _) one_ne_zero

theorem mem_span_of_mem_sup_adjoin {L' : IntermediateField k Ω} {S : Set Ω} (h1 : (1 : Ω) ∈ S)
    (hmul : ∀ s ∈ S, ∀ t ∈ S, s * t ∈ S) (hint : ∀ t ∈ S, IsIntegral L' t) {a : Ω}
    (ha : a ∈ L' ⊔ adjoin k S) : a ∈ Submodule.span L' S := by
  rw [← restrictScalars_adjoin_eq_sup, mem_restrictScalars] at ha
  have h2 : a ∈ (adjoin L' S).toSubalgebra := ha
  rw [adjoin_toSubalgebra_of_isAlgebraic fun t ht => (hint t ht).isAlgebraic] at h2
  have h3 : a ∈ Subalgebra.toSubmodule (Algebra.adjoin L' S) := h2
  rw [Algebra.adjoin_eq_span] at h3
  let M : Submonoid Ω := { carrier := S, mul_mem' := fun {a b} ha hb => hmul a ha b hb, one_mem' := h1 }
  have hcl : Submonoid.closure S ≤ M := Submonoid.closure_le.2 le_rfl
  exact Submodule.span_mono hcl h3

theorem henselization_subset_sup_adjoin {F : IntermediateField k Ω} {S : Set Ω} (hIsoF : HasIsometricConjugates w F)
    (hIsoUp : IsometricConjugatesHenselianUp k Ω w) (hint : ∀ t ∈ S, IsIntegral F t) :
    Desingularization.henselization w (adjoin k S) ⊆ ((F ⊔ adjoin k S : IntermediateField k Ω) : Set Ω) := by
  set A : IntermediateField k Ω := F ⊔ adjoin k S with hAdef
  have hA : ∀ a ∈ A, IsIntegral F a := by
    intro a ha
    have hle : A ≤ (algebraicClosure F Ω).restrictScalars k :=
      sup_le (fun y hy => (mem_algebraicClosure_iff').2 (isIntegral_algebraMap (x := (⟨y, hy⟩ : F))))
        (adjoin_le_iff.2 fun y hy => (mem_algebraicClosure_iff').2 (hint y hy))
    exact (mem_algebraicClosure_iff').1 (hle ha)
  have hIsoA := (hIsoUp F hIsoF).2 A le_sup_left hA
  have hhA := (hIsoUp A hIsoA).1
  rw [← hhA]
  exact HenselizationField.henselization_subset_of_subset w A fun y hy => HenselizationField.self_subset_henselization w A (le_sup_right (a := F) hy)

end Desingularization.LogResolution.Henselization.PrimeToPRoots
