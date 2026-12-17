import Foliation.Curves.GlobalStep.RatioAlgebraAndDerivation
import Foliation.Curves.GlobalStep.LowerBoundAtPrimeDivisorCore

namespace Foliation.Curves.GlobalStep
open GlobalStep
universe u

section Alg
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem withTopInt_nsmul_coe (N : ℕ) (a : ℤ) : N • (a : WithTop ℤ) = ((N * a : ℤ) : WithTop ℤ) := by
  rw [← WithTop.coe_nsmul, nsmul_eq_mul]

theorem withTopInt_mul_add_le_nsmul_add {N : ℕ} {p q : ℤ} {a b : WithTop ℤ} (ha : (p : WithTop ℤ) ≤ a)
    (hb : (q : WithTop ℤ) ≤ N • b) : ((N * p + q : ℤ) : WithTop ℤ) ≤ N • (a + b) := by
  rw [nsmul_add, WithTop.coe_add, ← withTopInt_nsmul_coe]
  exact add_le_add (nsmul_le_nsmul_right ha N) hb

theorem valuation_tDerivation_bound_pow (μ : AddValuation L (WithTop ℤ)) (δ : Derivation k L L) (A' : Subalgebra k L) (t : L) (N : ℕ)
    (α c : ℤ) (P : Submodule A' L) (hP1 : ∀ x ∈ P, (α : WithTop ℤ) ≤ μ x)
    (hP2 : ∀ x ∈ P, ((N * α + c : ℤ) : WithTop ℤ) ≤ N • μ (t * δ x)) :
    ∀ n : ℕ, ∀ x ∈ P ^ (n + 1), (((n + 1 : ℕ) * α : ℤ) : WithTop ℤ) ≤ μ x ∧
      ((N * ((n + 1 : ℕ) * α) + c : ℤ) : WithTop ℤ) ≤ N • μ (t * δ x) := by
  intro n
  induction n with
  | zero =>
    intro x hx
    rw [zero_add, pow_one] at hx
    simp only [zero_add, Nat.cast_one, one_mul]
    exact ⟨hP1 x hx, hP2 x hx⟩
  | succ n ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on (C := fun x => (((n + 1 + 1 : ℕ) * α : ℤ) : WithTop ℤ) ≤ μ x ∧
      ((N * ((n + 1 + 1 : ℕ) * α) + c : ℤ) : WithTop ℤ) ≤ N • μ (t * δ x)) hx ?_ ?_
    · intro y hy z hz
      obtain ⟨h1, h2⟩ := ih y hy
      have h3 := hP1 z hz
      have h4 := hP2 z hz
      refine ⟨?_, ?_⟩
      · rw [AddValuation.map_mul]
        have : ((((n + 1 + 1 : ℕ) : ℤ) * α : ℤ) : WithTop ℤ) = (((n + 1 : ℕ) * α : ℤ) : WithTop ℤ) + (α : WithTop ℤ) := by
          rw [← WithTop.coe_add]; congr 1; push_cast; ring
        rw [this]; exact add_le_add h1 h3
      · have e1 : t * δ (y * z) = y * (t * δ z) + z * (t * δ y) := by
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
        rw [e1]
        refine le_trans (le_min ?_ ?_) (min_nsmul_le_nsmul_of_min_le N (AddValuation.map_add μ _ _))
        · rw [AddValuation.map_mul]
          have := withTopInt_mul_add_le_nsmul_add (N := N) h1 h4
          refine le_trans (le_of_eq ?_) this
          congr 1; push_cast; ring
        · rw [AddValuation.map_mul]
          have := withTopInt_mul_add_le_nsmul_add (N := N) h3 h2
          refine le_trans (le_of_eq ?_) this
          congr 1; push_cast; ring
    · intro x y hx hy
      refine ⟨le_trans (le_min hx.1 hy.1) (AddValuation.map_add μ _ _), ?_⟩
      rw [δ.map_add, mul_add]
      exact le_trans (le_min hx.2 hy.2) (min_nsmul_le_nsmul_of_min_le N (AddValuation.map_add μ _ _))

end Alg

section Strict
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem withTopInt_lt_of_mul_add_le_nsmul {N : ℕ} (hN : 0 < N) {p q A : ℤ} {x : WithTop ℤ}
    (h : ((N * p + q : ℤ) : WithTop ℤ) ≤ N • x) (hq : 0 < q) (hA : A ≤ p) : (A : WithTop ℤ) < x := by
  induction x using WithTop.recTopCoe with
  | top => exact WithTop.coe_lt_top _
  | coe c =>
    rw [withTopInt_nsmul_coe, WithTop.coe_le_coe] at h
    rw [WithTop.coe_lt_coe]
    by_contra hc; push Not at hc
    have : (N : ℤ) * c ≤ N * A := mul_le_mul_of_nonneg_left hc (by positivity)
    have : (N : ℤ) * A ≤ N * p := mul_le_mul_of_nonneg_left hA (by positivity)
    linarith

theorem withTopInt_lt_of_add_le {b0 T A : ℤ} {x : WithTop ℤ} (h : (b0 : WithTop ℤ) + (T : WithTop ℤ) ≤ x) (hT : 0 < T)
    (hA : A ≤ b0) : (A : WithTop ℤ) < x := by
  induction x using WithTop.recTopCoe with
  | top => exact WithTop.coe_lt_top _
  | coe c =>
    rw [← WithTop.coe_add, WithTop.coe_le_coe] at h
    rw [WithTop.coe_lt_coe]; linarith

theorem span_singleton_valuation_tDerivation_bound (μ : AddValuation L (WithTop ℤ)) (δ : Derivation k L L) (A' : Subalgebra k L)
    (hμA : ∀ x ∈ A', 0 ≤ μ x) (hδA : ∀ x ∈ A', δ x ∈ A') (t : L) (ht : t ∈ A') {y w : L} (hw : w ∈ A')
    (hδy : δ y = y * w) : ∀ x ∈ Submodule.span A' {y}, μ y ≤ μ x ∧ μ y + μ t ≤ μ (t * δ x) := by
  intro x hx
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
  have hsm : (a • y : L) = (a : L) * y := rfl
  rw [hsm]
  refine ⟨?_, ?_⟩
  · rw [AddValuation.map_mul]; exact le_add_of_nonneg_left (hμA a a.2)
  · have e1 : t * δ ((a : L) * y) = y * (t * (δ (a : L) + (a : L) * w)) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hδy]; ring
    rw [e1, AddValuation.map_mul, AddValuation.map_mul]
    refine add_le_add le_rfl (le_add_of_nonneg_right ?_)
    exact hμA _ (A'.add_mem (hδA _ a.2) (A'.mul_mem a.2 hw))

theorem le_valuation_of_mem_span (μ : AddValuation L (WithTop ℤ)) (A' : Subalgebra k L) (hμA : ∀ x ∈ A', 0 ≤ μ x)
    (F : Set L) (α : WithTop ℤ) (h : ∀ x ∈ F, α ≤ μ x) : ∀ x ∈ Submodule.span A' F, α ≤ μ x := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => rw [AddValuation.map_zero]; exact le_top
  | add x y _ _ hx hy => exact le_trans (le_min hx hy) (AddValuation.map_add μ _ _)
  | smul a x _ hx =>
    show α ≤ μ ((a : L) * x)
    rw [AddValuation.map_mul]; exact le_trans hx (le_add_of_nonneg_left (hμA a a.2))

theorem tDerivationStrictBound_of_generatorBounds (μ : AddValuation L (WithTop ℤ)) (δ : Derivation k L L) (A' : Subalgebra k L)
    (hμA : ∀ x ∈ A', 0 ≤ μ x) (hδA : ∀ x ∈ A', δ x ∈ A')
    (t u : L) (ht : t ∈ A') (hu : u ∈ A') (hδt : δ t = t * u) (T : ℤ) (hT : μ t = T)
    (b v : L) (hb : b ∈ A') (hb0 : b ≠ 0) (hv : v ∈ A') (hδb : δ b = b * v)
    (m N M : ℕ) (hm : 0 < m) (hN : 0 < N)
    (F1 F2 : Set L) (α α' : ℤ)
    (h1 : ∀ x ∈ F1, (α : WithTop ℤ) ≤ μ x) (h1a : ∃ x ∈ F1, μ x = α)
    (h2 : ∀ x ∈ F2, (α' : WithTop ℤ) ≤ μ x) (h2a : ∃ x ∈ F2, μ x = α')
    (hH : 0 ≤ α' - M * α)
    (hG1 : ∀ g ∈ F1, ∃ c ∈ A', ∃ w : L, t * δ g = c * t * g + t * w ∧
      ((N * α - (α' - M * α) : ℤ) : WithTop ℤ) ≤ N • μ w)
    (hG2 : ∀ g ∈ F2, ∃ c ∈ A', ∃ w : L, t * δ g = c * t * g + t * w ∧
      ((N * α' - (α' - M * α) : ℤ) : WithTop ℤ) ≤ N • μ w)
    (hs2 : 0 < T → ((m * α : ℤ) : WithTop ℤ) ≤ μ b ∧ ((m * α' : ℤ) : WithTop ℤ) ≤ M • μ b)
    (e e' : L)
    (he : e ∈ ((Submodule.span A' F1) ^ m ⊔ Submodule.span A' {b} : Submodule A' L))
    (he' : e' ∈ ((Submodule.span A' F2) ^ m ⊔ Submodule.span A' {b ^ M} : Submodule A' L))
    (hmin1 : ∀ x ∈ ((Submodule.span A' F1) ^ m ⊔ Submodule.span A' {b} : Submodule A' L), μ e ≤ μ x)
    (hmin2 : ∀ x ∈ ((Submodule.span A' F2) ^ m ⊔ Submodule.span A' {b ^ M} : Submodule A' L), μ e' ≤ μ x)
    (Av Apv : ℤ) (hAv : μ e = Av) (hApv : μ e' = Apv)
    (hlt : Apv - M * Av < ((m * N : ℕ) : ℤ) * T) :
    (∀ x ∈ ((Submodule.span A' F1) ^ m ⊔ Submodule.span A' {b} : Submodule A' L), μ e < μ (t * δ x)) ∧
    ∀ x ∈ ((Submodule.span A' F2) ^ m ⊔ Submodule.span A' {b ^ M} : Submodule A' L), μ e' < μ (t * δ x) := by
  set Hq := α' - M * α with hHq
  have hT0 : 0 ≤ T := by have := hμA t ht; rw [hT] at this; exact_mod_cast this
  obtain ⟨b0, hb0v⟩ := exists_int_valuation_eq' μ hb0
  have hbM : δ (b ^ M) = b ^ M * ((M : L) * v) := by
    rw [Derivation.leibniz_pow, hδb, nsmul_eq_mul, smul_eq_mul]
    rcases M with _ | M
    · simp
    · rw [pow_succ]; push_cast; ring
  have hbMA : (M : L) * v ∈ A' := A'.mul_mem (A'.natCast_mem M) hv
  have hbMv : μ (b ^ M) = ((M * b0 : ℤ) : WithTop ℤ) := by
    rw [AddValuation.map_pow, hb0v, withTopInt_nsmul_coe]

  have hsp1 := le_valuation_of_mem_span μ A' hμA F1 α h1
  have hsp2 := le_valuation_of_mem_span μ A' hμA F2 α' h2
  have hB1 := tDerivation_bound_on_span_of_generators μ δ A' hμA hδA t T hT N hN α Hq hH F1 hG1 hsp1
  have hB2 := tDerivation_bound_on_span_of_generators μ δ A' hμA hδA t T hT N hN α' Hq hH F2 hG2 hsp2
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hP1 := valuation_tDerivation_bound_pow μ δ A' t N α (N * T - Hq) (Submodule.span A' F1) hsp1
    (fun x hx => le_trans (le_of_eq (by congr 1; ring)) (hB1 x hx)) m'
  have hP2 := valuation_tDerivation_bound_pow μ δ A' t N α' (N * T - Hq) (Submodule.span A' F2) hsp2
    (fun x hx => le_trans (le_of_eq (by congr 1; ring)) (hB2 x hx)) m'
  have hS1 := span_singleton_valuation_tDerivation_bound μ δ A' hμA hδA t ht hv hδb
  have hS2 := span_singleton_valuation_tDerivation_bound μ δ A' hμA hδA t ht hbMA hbM

  obtain ⟨x1, hx1, hx1v⟩ := h1a
  obtain ⟨x2, hx2, hx2v⟩ := h2a
  have hx1m : x1 ^ (m' + 1) ∈ ((Submodule.span A' F1) ^ (m' + 1) ⊔ Submodule.span A' {b} : Submodule A' L) :=
    Submodule.mem_sup_left (Submodule.pow_mem_pow _ (Submodule.subset_span hx1) _)
  have hx2m : x2 ^ (m' + 1) ∈ ((Submodule.span A' F2) ^ (m' + 1) ⊔ Submodule.span A' {b ^ M} : Submodule A' L) :=
    Submodule.mem_sup_left (Submodule.pow_mem_pow _ (Submodule.subset_span hx2) _)
  have hbI : b ∈ ((Submodule.span A' F1) ^ (m' + 1) ⊔ Submodule.span A' {b} : Submodule A' L) :=
    Submodule.mem_sup_right (Submodule.subset_span rfl)
  have hbMI : b ^ M ∈ ((Submodule.span A' F2) ^ (m' + 1) ⊔ Submodule.span A' {b ^ M} : Submodule A' L) :=
    Submodule.mem_sup_right (Submodule.subset_span rfl)
  have hu1 : Av ≤ (m' + 1 : ℕ) * α := by
    have := hmin1 _ hx1m
    rw [hAv, AddValuation.map_pow, hx1v, withTopInt_nsmul_coe, WithTop.coe_le_coe] at this; exact this
  have hu2 : Av ≤ b0 := by
    have := hmin1 _ hbI; rw [hAv, hb0v, WithTop.coe_le_coe] at this; exact this
  have hu3 : Apv ≤ (m' + 1 : ℕ) * α' := by
    have := hmin2 _ hx2m
    rw [hApv, AddValuation.map_pow, hx2v, withTopInt_nsmul_coe, WithTop.coe_le_coe] at this; exact this
  have hu4 : Apv ≤ M * b0 := by
    have := hmin2 _ hbMI; rw [hApv, hbMv, WithTop.coe_le_coe] at this; exact this

  have hl2 : (m' + 1 : ℕ) * α' ≤ Apv ∨ M * b0 ≤ Apv := by
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 he'
    have h1' := (hP2 y hy).1
    have h2' := (hS2 z hz).1
    have := AddValuation.map_add μ y z
    rw [hyz, hApv] at this
    rw [hbMv] at h2'
    rcases le_total (μ y) (μ z) with h | h
    · rw [min_eq_left h] at this
      left; exact_mod_cast le_trans h1' this
    · rw [min_eq_right h] at this
      right; exact_mod_cast le_trans h2' this
  have hl1 : (m' + 1 : ℕ) * α ≤ Av ∨ b0 ≤ Av := by
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 he
    have h1' := (hP1 y hy).1
    have h2' := (hS1 z hz).1
    have := AddValuation.map_add μ y z
    rw [hyz, hAv] at this
    rw [hb0v] at h2'
    rcases le_total (μ y) (μ z) with h | h
    · rw [min_eq_left h] at this
      left; exact_mod_cast le_trans h1' this
    · rw [min_eq_right h] at this
      right; exact_mod_cast le_trans h2' this

  have hmpos : (0 : ℤ) < (m' + 1 : ℕ) := by positivity
  have hTpos : 0 < T := by
    rcases lt_or_eq_of_le hT0 with h | h
    · exact h
    · exfalso
      rw [← h, mul_zero] at hlt
      have hMα : (M : ℤ) * ((m' + 1 : ℕ) * α) ≤ (m' + 1 : ℕ) * α' := by nlinarith
      have hM0 : (0 : ℤ) ≤ M := by positivity
      rcases hl2 with h2 | h2
      · have : (M : ℤ) * Av ≤ M * ((m' + 1 : ℕ) * α) := mul_le_mul_of_nonneg_left hu1 hM0
        linarith
      · have : (M : ℤ) * Av ≤ M * b0 := mul_le_mul_of_nonneg_left hu2 hM0
        linarith
  obtain ⟨hs2a, hs2b⟩ := hs2 hTpos
  rw [hb0v, WithTop.coe_le_coe] at hs2a
  rw [hb0v, withTopInt_nsmul_coe, WithTop.coe_le_coe] at hs2b
  have hAveq : Av = (m' + 1 : ℕ) * α := by
    rcases hl1 with h | h
    · exact le_antisymm hu1 h
    · have : ((m' + 1 : ℕ) : ℤ) * α ≤ Av := le_trans hs2a h
      exact le_antisymm hu1 this
  have hApveq : Apv = (m' + 1 : ℕ) * α' := by
    rcases hl2 with h | h
    · exact le_antisymm hu3 h
    · exact le_antisymm hu3 (le_trans hs2b h)
  have hHqT : Hq < N * T := by
    rw [hAveq, hApveq] at hlt
    have : ((m' + 1 : ℕ) : ℤ) * Hq < ((m' + 1 : ℕ) : ℤ) * (N * T) := by
      rw [hHq]; push_cast at hlt ⊢; nlinarith
    exact lt_of_mul_lt_mul_left this hmpos.le
  have hq : 0 < N * T - Hq := by linarith
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    rw [hAv, δ.map_add, mul_add]
    refine lt_of_lt_of_le (lt_min ?_ ?_) (AddValuation.map_add μ _ _)
    · exact withTopInt_lt_of_mul_add_le_nsmul hN (hP1 y hy).2 hq (le_of_eq hAveq)
    · have h := (hS1 z hz).2
      rw [hb0v, hT] at h
      exact withTopInt_lt_of_add_le h hTpos hu2
  · obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    rw [hApv, δ.map_add, mul_add]
    refine lt_of_lt_of_le (lt_min ?_ ?_) (AddValuation.map_add μ _ _)
    · exact withTopInt_lt_of_mul_add_le_nsmul hN (hP2 y hy).2 hq (le_of_eq hApveq)
    · have h := (hS2 z hz).2
      rw [hbMv, hT] at h
      exact withTopInt_lt_of_add_le h hTpos hu4

end Strict

end Foliation.Curves.GlobalStep
