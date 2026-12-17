import Desingularization.BoundedPowerSeries.TruncMonomialSpan

open Module Submodule

namespace Desingularization.PolydiscAutomorphisms.FrobeniusFiltration

noncomputable section
variable {E : Type*} [Field E] (p : ℕ) [Fact p.Prime]

theorem linearIndependent_truncMonomial_of_finrank_eq {Q : Type*} [CommRing Q] [Algebra E Q] [FiniteDimensional E Q] {K : ℕ} (Y : Fin K → Q)
    (hYp : ∀ j, Y j ^ p ∈ span E (Set.range Y)) (hgen : Algebra.adjoin E (Set.range Y) = ⊤)
    (hdim : finrank E Q = p ^ K) : LinearIndependent E (truncMonomial p Y) := by
  classical
  apply linearIndependent_of_top_le_span_of_card_eq_finrank
  · intro f _
    have hβ : ∀ j, Y j ^ p ∈ Subalgebra.toSubmodule (⊥ : Subalgebra E Q) ⊔ span E (Set.range Y) :=
      fun j => mem_sup_right (hYp j)
    have hf : f ∈ Algebra.adjoin E (((⊥ : Subalgebra E Q) : Set Q) ∪ Set.range Y) := by
      have : Algebra.adjoin E (Set.range Y) ≤
          Algebra.adjoin E (((⊥ : Subalgebra E Q) : Set Q) ∪ Set.range Y) :=
        Algebra.adjoin_mono Set.subset_union_right
      exact this (hgen ▸ Algebra.mem_top)
    obtain ⟨x, hx, rfl⟩ := exists_sum_mul_truncMonomial_of_mem p _ Y (mem_spanMulTruncMonomial_of_mem_adjoin p _ Y hβ hf)
    refine sum_mem fun k _ => ?_
    obtain ⟨c, hc⟩ := Algebra.mem_bot.1 (hx k)
    rw [← hc, ← Algebra.smul_def]
    exact smul_mem _ _ (subset_span ⟨k, rfl⟩)
  · rw [hdim, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

theorem linearIndependent_truncMonomial_of_mem_submodule {Q : Type*} [CommRing Q] [Algebra E Q] [FiniteDimensional E Q] (V : Submodule E Q)
    (hVp : ∀ x ∈ V, x ^ p ∈ V) (hgen : Algebra.adjoin E (V : Set Q) = ⊤)
    (hdim : finrank E Q = p ^ finrank E V) {s : ℕ} (α : Fin s → Q) (hαV : ∀ j, α j ∈ V)
    (hα : LinearIndependent E α) : LinearIndependent E (truncMonomial p α) := by
  classical
  have hWV : span E (Set.range α) ≤ V := span_le.2 (by rintro _ ⟨j, rfl⟩; exact hαV j)
  obtain ⟨r, x, hxV, hxi, hVle⟩ := exists_linearIndependentMod_le_sup_span _ V hWV
  let Y : Fin (s + r) → Q := Fin.append α x
  have hspan : span E (Set.range Y) = V := by
    apply le_antisymm
    · rw [span_le]; rintro _ ⟨j, rfl⟩
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp only [Y, Fin.append_left]; exact hαV i
      · simp only [Y, Fin.append_right]; exact hxV i
    · refine hVle.trans (sup_le (span_mono ?_) (span_mono ?_))
      · rintro _ ⟨i, rfl⟩; exact ⟨Fin.castAdd r i, by simp [Y]⟩
      · rintro _ ⟨i, rfl⟩; exact ⟨Fin.natAdd s i, by simp [Y]⟩
  have hfin : finrank E V = s + r := by
    have h1 := finrank_sup_span_range_of_linearIndependentMod (span E (Set.range α)) x hxi
    rw [finrank_span_eq_card hα, Fintype.card_fin, Fintype.card_fin] at h1
    have h2 : span E (Set.range α) ⊔ span E (Set.range x) = V :=
      le_antisymm (sup_le hWV (span_le.2 (by rintro _ ⟨i, rfl⟩; exact hxV i))) hVle
    rw [h2] at h1
    exact h1
  have hY := linearIndependent_truncMonomial_of_finrank_eq p Y (fun j => by rw [hspan]; exact hVp _ (hspan ▸ subset_span ⟨j, rfl⟩))
    (by
      apply eq_top_iff.2
      rw [← hgen]
      apply Algebra.adjoin_le
      intro v hv
      rw [← hspan] at hv
      exact (Algebra.span_le_adjoin E (Set.range Y)) hv)
    (by rw [hdim, hfin])
  let emb : (Fin s → Fin p) → (Fin (s + r) → Fin p) :=
    fun k => Fin.append k (fun _ => ⟨0, (Fact.out : p.Prime).pos⟩)
  have hemb : Function.Injective emb := by
    intro k k' h
    funext i
    have := congrFun h (Fin.castAdd r i)
    simpa [emb] using this
  have := hY.comp emb hemb
  convert this using 1
  funext k
  simp only [Function.comp, truncMonomial, emb, Y, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  simp

theorem exists_finset_of_forall_apply_eq_zero {X V : Type*} [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (f : X → V →ₗ[E] E) (hf : ∀ v, (∀ x, f x v = 0) → v = 0) :
    ∃ F : Finset X, ∀ v, (∀ x ∈ F, f x v = 0) → v = 0 := by
  classical
  let Kf : Finset X → Submodule E V := fun F => ⨅ x ∈ F, LinearMap.ker (f x)
  have hK : ∀ F v, v ∈ Kf F ↔ ∀ x ∈ F, f x v = 0 := by
    intro F v; simp [Kf, Submodule.mem_iInf]
  have hex : ∃ d, ∃ F : Finset X, finrank E (Kf F) = d := ⟨_, ∅, rfl⟩
  obtain ⟨F, hF⟩ := Nat.find_spec hex
  refine ⟨F, fun v hv => ?_⟩
  by_contra hv0
  obtain ⟨x, hx⟩ : ∃ x, f x v ≠ 0 := by
    by_contra h; push Not at h; exact hv0 (hf v h)
  have hlt : Kf (insert x F) < Kf F := by
    refine lt_of_le_of_ne
      (fun w hw => (hK F w).2 fun y hy => (hK _ w).1 hw y (Finset.mem_insert_of_mem hy)) ?_
    intro h
    have : v ∈ Kf (insert x F) := h ▸ (hK F v).2 hv
    exact hx ((hK _ v).1 this x (Finset.mem_insert_self _ _))
  have h1 := Submodule.finrank_lt_finrank_of_lt hlt
  have h2 := Nat.find_min' hex ⟨insert x F, rfl⟩
  omega

end
end Desingularization.PolydiscAutomorphisms.FrobeniusFiltration
