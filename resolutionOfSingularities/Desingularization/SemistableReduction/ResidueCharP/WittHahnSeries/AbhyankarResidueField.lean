import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.TranscendenceDegreeBound

open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace TeichmullerSeries

def baseFieldIntegers (F : Type u) {L : Type u} [Field F] [Field L] [Algebra F L] (w : Valuation L ℝ≥0) : Set L :=
  {x : L | (∃ γ : F, algebraMap F L γ = x) ∧ w x ≤ 1}

def ResiduesAlgebraicIndependent (F : Type u) {L : Type u} [Field F] [Field L] [Algebra F L] (w : Valuation L ℝ≥0) {r : ℕ} (τ : Fin r → L) : Prop :=
  (∀ i, w (τ i) ≤ 1) ∧ ∀ p : MvPolynomial (Fin r) L, (∀ d, p.coeff d ∈ baseFieldIntegers F w) → (∃ d, w (p.coeff d) = 1) →
    w (MvPolynomial.eval τ p) = 1

theorem ResiduesAlgebraicIndependent.algebraicIndependent {F L : Type u} [Field F] [Field L] [Algebra F L] {w : Valuation L ℝ≥0} {r : ℕ} {τ : Fin r → L}
    (h : ResiduesAlgebraicIndependent F w τ) : AlgebraicIndependent F τ := by
  classical
  rw [algebraicIndependent_iff]
  intro p hp
  by_contra hne
  have hsupp : p.support.Nonempty := MvPolynomial.support_nonempty.2 hne
  obtain ⟨d₀, hd₀, hmax⟩ := Finset.exists_max_image p.support (fun d => w (algebraMap F L (p.coeff d))) hsupp
  have hc : p.coeff d₀ ≠ 0 := MvPolynomial.mem_support_iff.1 hd₀
  have hwc : w (algebraMap F L (p.coeff d₀)) ≠ 0 := (Valuation.ne_zero_iff w).2 (by simpa using hc)
  let q : MvPolynomial (Fin r) L := MvPolynomial.map (algebraMap F L) (MvPolynomial.C (p.coeff d₀)⁻¹ * p)
  have hq : ∀ d, q.coeff d = algebraMap F L ((p.coeff d₀)⁻¹ * p.coeff d) := fun d => by
    simp only [q, MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul]
  have ha : ∀ d, q.coeff d ∈ baseFieldIntegers F w := by
    intro d
    refine ⟨⟨_, (hq d).symm⟩, ?_⟩
    rw [hq, map_mul, map_mul, map_inv₀, map_inv₀]
    by_cases hd : d ∈ p.support
    · rw [inv_mul_le_iff₀ (zero_lt_iff.2 hwc), mul_one]
      exact hmax d hd
    · rw [MvPolynomial.notMem_support_iff.1 hd]
      simp
  have hb : w (q.coeff d₀) = 1 := by rw [hq, inv_mul_cancel₀ hc, map_one, map_one]
  have h1 := h.2 q ha ⟨d₀, hb⟩
  have h2 : MvPolynomial.eval τ q = 0 := by
    simp only [q, MvPolynomial.eval_map, ← MvPolynomial.aeval_def, map_mul, hp, mul_zero]
  rw [h2, map_zero] at h1
  exact zero_ne_one h1

theorem eval_mem_of_coeff_mem_baseFieldIntegers {F L : Type u} [Field F] [Field L] [Algebra F L] {w : Valuation L ℝ≥0} {r : ℕ} (τ : Fin r → L)
    (S : Subring L) (hO : baseFieldIntegers F w ⊆ S) (hτ : ∀ i, τ i ∈ S) (p : MvPolynomial (Fin r) L) (hp : ∀ d, p.coeff d ∈ baseFieldIntegers F w) :
    MvPolynomial.eval τ p ∈ S := by
  rw [MvPolynomial.eval_eq']
  exact S.sum_mem fun d _ => S.mul_mem (hO (hp d)) (S.prod_mem fun i _ => S.pow_mem (hτ i) _)

theorem abhyankarResidueAlgebraic : AbhyankarResidueAlgebraic.{u} := by
  classical
  intro F L _ _ _ w t ht
  let P : ℕ → Prop := fun r => ∃ τ : Fin r → L, ResiduesAlgebraicIndependent F w τ
  have hP0 : P 0 := by
    refine ⟨Fin.elim0, fun i => i.elim0, fun p hp ⟨d, hd⟩ => ?_⟩
    have e := MvPolynomial.eq_C_of_isEmpty p
    have hd0 : d = 0 := Subsingleton.elim _ _
    rw [e, MvPolynomial.eval_C, ← hd0]
    exact hd
  have hb : ∀ r, P r → r ≤ t.card := fun r ⟨τ, hτ⟩ => le_card_of_algebraicIndependent t ht τ hτ.algebraicIndependent
  obtain ⟨r, hPr, hPs⟩ : ∃ r, P r ∧ ¬ P (r + 1) :=
    ⟨Nat.findGreatest P t.card, Nat.findGreatest_spec (Nat.zero_le _) hP0, fun h => by
      have := Nat.le_findGreatest (hb _ h) h
      omega⟩
  obtain ⟨τ, hτ⟩ := hPr
  refine ⟨Finset.univ.image τ, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact hτ.1 i
  intro u hu
  set S := Subring.closure ({x : L | (∃ γ : F, algebraMap F L γ = x) ∧ w x ≤ 1} ∪ ((Finset.univ.image τ : Finset L) : Set L)) with hS
  have hOS : baseFieldIntegers F w ⊆ S := fun x hx => Subring.subset_closure (Or.inl hx)
  have hτS : ∀ i, τ i ∈ S := fun i => Subring.subset_closure (Or.inr (by simp))
  have hint : ∀ i, w ((Fin.cons u τ : Fin (r + 1) → L) i) ≤ 1 := by
    intro i
    refine Fin.cases ?_ ?_ i
    · simpa using hu
    · intro j
      simpa using hτ.1 j
  obtain ⟨p, hp, ⟨d, hd⟩, hne⟩ : ∃ p : MvPolynomial (Fin (r + 1)) L, (∀ d, p.coeff d ∈ baseFieldIntegers F w) ∧
      (∃ d, w (p.coeff d) = 1) ∧ w (MvPolynomial.eval (Fin.cons u τ : Fin (r + 1) → L) p) ≠ 1 := by
    by_contra hcon
    exact hPs ⟨_, hint, fun p h1 h2 => by_contra fun h3 => hcon ⟨p, h1, h2, h3⟩⟩
  have hQc : ∀ k m, ((MvPolynomial.finSuccEquiv L r p).coeff k).coeff m ∈ baseFieldIntegers F w := fun k m => by
    rw [MvPolynomial.finSuccEquiv_coeff_coeff]
    exact hp _
  refine ⟨Polynomial.map (MvPolynomial.eval τ) (MvPolynomial.finSuccEquiv L r p), fun k => ?_, ⟨d 0, ?_⟩, ?_⟩
  · rw [Polynomial.coeff_map]
    exact eval_mem_of_coeff_mem_baseFieldIntegers τ S hOS hτS _ (hQc k)
  · rw [Polynomial.coeff_map]
    refine hτ.2 _ (hQc _) ⟨Finsupp.tail d, ?_⟩
    rw [MvPolynomial.finSuccEquiv_coeff_coeff, Finsupp.cons_tail]
    exact hd
  · rw [← MvPolynomial.eval_eq_eval_mv_eval' τ u p]
    refine lt_of_le_of_ne ?_ hne
    exact eval_mem_of_coeff_mem_baseFieldIntegers (F := F) (w := w) (Fin.cons u τ) w.integer (fun x hx => hx.2) hint p hp

end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
