import Desingularization.SemistableReduction.StableCharts.MaximalIdealGenerators
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.CenterSubalgebraRegularity
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.Charts MvPolynomial

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
variable {r : ℕ} {κ : Type} [Fintype κ]

theorem sumElim_apply_mem_adjoin_range (x : Fin r → Ω) (u : κ → Ω) (i : Fin r ⊕ κ) :
    Sum.elim x u i ∈ Algebra.adjoin k (Set.range (Sum.elim x u)) := Algebra.subset_adjoin ⟨i, rfl⟩

theorem left_mem_adjoin_range_sumElim (x : Fin r → Ω) (u : κ → Ω) (i : Fin r) :
    x i ∈ Algebra.adjoin k (Set.range (Sum.elim x u)) := sumElim_apply_mem_adjoin_range x u (Sum.inl i)

theorem adjoin_range_le_adjoin_range_sumElim (x : Fin r → Ω) (u : κ → Ω) :
    Algebra.adjoin k (Set.range u) ≤ Algebra.adjoin k (Set.range (Sum.elim x u)) := by
  rw [Algebra.adjoin_le_iff]
  rintro _ ⟨l, rfl⟩
  exact sumElim_apply_mem_adjoin_range x u (Sum.inr l)

theorem memIdealSpan_aeval_sub_aeval_evalZeroFirst (x : Fin r → Ω) (u : κ → Ω) (F : MvPolynomial (Fin r ⊕ κ) k) :
    MemIdealSpan (Algebra.adjoin k (Set.range (Sum.elim x u))) x (aeval (Sum.elim x u) F - aeval u (evalZeroFirst k r κ F)) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [evalZeroFirst, MemIdealSpan.zero]
  | add p q hp hq =>
    have := hp.add hq
    rw [map_add, map_add, map_add]
    convert this using 1
    ring
  | mul_X p i hp =>
    rcases i with a | l
    · have hs : evalZeroFirst k r κ (X (Sum.inl a)) = 0 := by simp [evalZeroFirst]
      rw [map_mul, map_mul, map_mul, hs, map_zero, mul_zero, sub_zero, aeval_X]
      exact (MemIdealSpan.self a).mul_left (aeval_mem_adjoin_range _ p)
    · have hs : evalZeroFirst k r κ (X (Sum.inr l)) = X l := by simp [evalZeroFirst]
      rw [map_mul, map_mul, map_mul, hs, aeval_X, aeval_X]
      have := hp.mul_left (sumElim_apply_mem_adjoin_range x u (Sum.inr l))
      convert this using 1
      simp only [Sum.elim_inr]
      ring

theorem memIdealSpan_sumElim_of_left {R : Subalgebra k Ω} {d : ℕ} {x : Fin r → Ω} {z : Fin d → Ω} {f : Ω} (h : MemIdealSpan R x f) :
    MemIdealSpan R (Sum.elim x z) f :=
  MemIdealSpan.trans le_rfl (fun i => (MemIdealSpan.self (R := R) (z := Sum.elim x z) (Sum.inl i) : _)) h

theorem memIdealSpan_sumElim_of_right {R : Subalgebra k Ω} {d : ℕ} {x : Fin r → Ω} {z : Fin d → Ω} {f : Ω} (h : MemIdealSpan R z f) :
    MemIdealSpan R (Sum.elim x z) f :=
  MemIdealSpan.trans le_rfl (fun i => (MemIdealSpan.self (R := R) (z := Sum.elim x z) (Sum.inr i) : _)) h

theorem memIdealSpan_sumElim_centerSubalgebra_of_lt_one (x : Fin r → Ω) (u : κ → Ω) (hx : ∀ i, w (x i) < 1)
    (hP : ∀ f ∈ Algebra.adjoin k (Set.range (Sum.elim x u)), w f ≤ 1) {d : ℕ} (z : Fin d → Ω)
    (hzI : ∀ f ∈ localizationAtCenterSubalgebra w (Algebra.adjoin k (Set.range u)), w f < 1 → MemIdealSpan (localizationAtCenterSubalgebra w (Algebra.adjoin k (Set.range u))) z f) :
    ∀ f ∈ localizationAtCenterSubalgebra w (Algebra.adjoin k (Set.range (Sum.elim x u))), w f < 1 →
      MemIdealSpan (localizationAtCenterSubalgebra w (Algebra.adjoin k (Set.range (Sum.elim x u)))) (Sum.elim x z) f := by
  intro f hf hf1
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := hf
  have hg1 : w g < 1 := by
    rw [map_div₀, h1, div_one] at hf1
    exact hf1
  have hg' := hg
  rw [← MvPolynomial.aeval_range] at hg'
  obtain ⟨F, rfl⟩ := hg'
  have hD := memIdealSpan_aeval_sub_aeval_evalZeroFirst x u F
  have hD1 : w (aeval (Sum.elim x u) F - aeval u (evalZeroFirst k r κ F)) < 1 := hD.valuation_lt_one hP hx
  have hG1 : w (aeval u (evalZeroFirst k r κ F)) < 1 := by
    have e : aeval u (evalZeroFirst k r κ F) =
        aeval (Sum.elim x u) F - (aeval (Sum.elim x u) F - aeval u (evalZeroFirst k r κ F)) := by ring
    rw [e]
    exact lt_of_le_of_lt (w.map_sub _ _) (max_lt hg1 hD1)
  have hGz := hzI _ (le_localizationAtCenterSubalgebra _ (aeval_mem_adjoin_range u _)) hG1
  have hle : localizationAtCenterSubalgebra w (Algebra.adjoin k (Set.range u)) ≤ localizationAtCenterSubalgebra w (Algebra.adjoin k (Set.range (Sum.elim x u))) :=
    localizationAtCenterSubalgebra_mono (adjoin_range_le_adjoin_range_sumElim x u)
  have hgI : MemIdealSpan (localizationAtCenterSubalgebra w (Algebra.adjoin k (Set.range (Sum.elim x u)))) (Sum.elim x z)
      (aeval (Sum.elim x u) F) := by
    have := (memIdealSpan_sumElim_of_left (z := z) (hD.mono (le_localizationAtCenterSubalgebra _))).add (memIdealSpan_sumElim_of_right (x := x) (hGz.mono hle))
    simpa using this
  rw [div_eq_inv_mul]
  exact hgI.mul_left (inv_mem_localizationAtCenterSubalgebra (le_localizationAtCenterSubalgebra _ hh) h1)

end Desingularization.SemistableReduction.FormalFlows.CenterSubalgebraRegularity
