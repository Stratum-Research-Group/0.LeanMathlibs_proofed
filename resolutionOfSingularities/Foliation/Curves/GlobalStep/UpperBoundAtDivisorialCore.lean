import Foliation.Curves.GlobalStep.LowerBoundAtPrimeDivisorCore

namespace Foliation.Curves.GlobalStep
universe u

section S4
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem withTopInt_sub_le_of_le_add {a b c : ℤ} {x : WithTop ℤ} (h : ((a : ℤ) : WithTop ℤ) ≤ (b : WithTop ℤ) + x) (hc : c = a - b) :
    (c : WithTop ℤ) ≤ x := by
  rcases x with _ | x
  · exact le_top
  · change ((a : ℤ) : WithTop ℤ) ≤ (b : WithTop ℤ) + ((x : ℤ) : WithTop ℤ) at h
    rw [← WithTop.coe_add, WithTop.coe_le_coe] at h
    change (c : WithTop ℤ) ≤ ((x : ℤ) : WithTop ℤ)
    exact WithTop.coe_le_coe.2 (by omega)

theorem extended_valuation_derivation_bound (μ : AddValuation L (WithTop ℤ)) (δ : Derivation k L L) (t : L) (T : ℤ) (hT : μ t = T)
    {L2 : Type u} [Field L2] [Algebra L L2] (ν : AddValuation L2 (WithTop ℤ)) (f : L)
    (hQ : ∀ j : ℕ, ν (algebraMap L L2 (δ f)) ≤ μ ((⇑δ)^[j] (δ f)) + ((j * T : ℤ) : WithTop ℤ))
    (δ2f lam : L2) (hδ2 : δ2f = lam * algebraMap L L2 (δ f)) (N : ℕ) (Hn Av : ℤ)
    (hlam : N • ν lam = (Hn : WithTop ℤ)) (hA : ((N * Av : ℤ) : WithTop ℤ) ≤ N • ν δ2f) :
    ∀ j : ℕ, ((N * Av - Hn : ℤ) : WithTop ℤ) ≤ N • μ (t ^ j * (⇑δ)^[j + 1] f) := by
  intro j
  rw [hδ2, AddValuation.map_mul, nsmul_add, hlam] at hA
  have h1 := withTopInt_sub_le_of_le_add hA rfl
  refine le_trans h1 (nsmul_le_nsmul_right ?_ N)
  rw [AddValuation.map_mul, AddValuation.map_pow, hT]
  have := hQ j
  rw [← Function.iterate_succ_apply,
    show ((j * T : ℤ) : WithTop ℤ) = j • (T : WithTop ℤ) by rw [← WithTop.coe_nsmul, nsmul_eq_mul], add_comm] at this
  exact this

theorem valuation_le_tPow_derivation_iterate (μ : AddValuation L (WithTop ℤ)) (δ : Derivation k L L) (t : L) (T : ℤ) (hT : μ t = T)
    (hstrict : ∀ g : L, g ≠ 0 → μ g < μ (δ g) + T) : ∀ (j : ℕ) (f : L), μ f ≤ μ (t ^ j * (⇑δ)^[j] f) := by
  intro j f
  induction j with
  | zero => simp
  | succ j ih =>
    refine le_trans ih ?_
    by_cases h0 : (⇑δ)^[j] f = 0
    · simp [Function.iterate_succ_apply', h0]
    have hs := hstrict _ h0
    rw [Function.iterate_succ_apply', AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_pow,
      AddValuation.map_pow, hT]
    rw [succ_nsmul]
    calc j • (T : WithTop ℤ) + μ ((⇑δ)^[j] f) ≤ j • (T : WithTop ℤ) + (μ (δ ((⇑δ)^[j] f)) + T) :=
          add_le_add le_rfl hs.le
      _ = j • (T : WithTop ℤ) + T + μ (δ ((⇑δ)^[j] f)) := by rw [add_comm (μ _), add_assoc]

theorem min_le_valuation_of_mem_span_tauBracketGenerators (μ : AddValuation L (WithTop ℤ)) (δ : Derivation k L L) (A' : Subalgebra k L)
    (hμA : ∀ x ∈ A', 0 ≤ μ x) (t : L) (T : ℤ) (hT : μ t = T)
    (hstrict : ∀ g : L, g ≠ 0 → μ g < μ (δ g) + T) {r : ℕ} (f : Fin r → L) (b : WithTop ℤ)
    (hb : ∀ i, b ≤ μ (f i)) : ∀ x ∈ Submodule.span A' (tauBracketGenerators δ t f), b ≤ μ x := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem g hg =>
    unfold tauBracketGenerators at hg; obtain ⟨j, i, rfl⟩ := hg
    exact le_trans (hb i) (valuation_le_tPow_derivation_iterate μ δ t T hT hstrict j (f i))
  | zero => rw [AddValuation.map_zero]; exact le_top
  | add x y _ _ hx hy => exact le_trans (le_min hx hy) (AddValuation.map_add μ _ _)
  | smul a x _ hx =>
    show b ≤ μ ((a : L) * x)
    rw [AddValuation.map_mul]; exact le_trans hx (le_add_of_nonneg_left (hμA a a.2))

theorem derivOrder_upper_bound_min (μ : AddValuation L (WithTop ℤ)) (δ : Derivation k L L) (T : ℤ) (N : ℕ) (Hn : ℤ)
    (hV1 : (∀ g : L, g ≠ 0 → μ g < μ (δ g) + T) → ∃ g : L, g ≠ 0 ∧ N • μ (δ g) + (Hn : WithTop ℤ) ≤ N • μ g) :
    ∃ g : L, g ≠ 0 ∧ N • μ (δ g) + ((min (N * T) Hn : ℤ) : WithTop ℤ) ≤ N • μ g := by
  by_cases h : ∀ g : L, g ≠ 0 → μ g < μ (δ g) + T
  · obtain ⟨g, hg, hle⟩ := hV1 h
    exact ⟨g, hg, le_trans (add_le_add le_rfl (WithTop.coe_le_coe.2 (min_le_right _ _))) hle⟩
  · push Not at h
    obtain ⟨g, hg, hle⟩ := h
    refine ⟨g, hg, le_trans (add_le_add le_rfl (WithTop.coe_le_coe.2 (min_le_left _ _))) ?_⟩
    rw [show ((N * T : ℤ) : WithTop ℤ) = N • (T : WithTop ℤ) by rw [← WithTop.coe_nsmul, nsmul_eq_mul], ← nsmul_add]
    exact nsmul_le_nsmul_right hle N

end S4

end Foliation.Curves.GlobalStep
