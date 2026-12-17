import Desingularization.LogResolution.PurelyInseparableApproximation.EtalePresentation
universe u
namespace Desingularization.LogResolution.DeckTransformations.PPowerSubalgebra
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis
open scoped Pointwise

variable {p : ℕ} {B K : Type u} [Field B] [Field K] [Algebra B K] {m : ℕ}

def pPowerGenerators (p : ℕ) (y : Fin m → K) (R : Subalgebra B K) : Set K :=
  {x | ∃ (J : Fin m → Fin p) (r : K), r ∈ R ∧ x = evalMonomial y J * r ^ p}

noncomputable def pPowerSpan (p : ℕ) (y : Fin m → K) (R : Subalgebra B K) : Submodule B K :=
  Submodule.span B (pPowerGenerators p y R)

lemma evalMonomial_mul_evalMonomial [hp : Fact p.Prime] (y : Fin m → K) (J J' : Fin m → Fin p) :
    evalMonomial y J * evalMonomial y J' = evalMonomial y (fun i => ⟨((J i : ℕ) + J' i) % p, Nat.mod_lt _ hp.out.pos⟩) *
      (∏ i, y i ^ (((J i : ℕ) + J' i) / p)) ^ p := by
  simp only [evalMonomial, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_add, ← pow_mul, ← pow_add, mul_comm _ p, Nat.mod_add_div]

lemma pPowerGenerators_mul_self_subset [hp : Fact p.Prime] (y : Fin m → K) (R : Subalgebra B K) (hy : ∀ i, y i ∈ R) :
    pPowerGenerators p y R * pPowerGenerators p y R ⊆ pPowerGenerators p y R := by
  rintro _ ⟨x, ⟨J, r, hr, rfl⟩, x', ⟨J', r', hr', rfl⟩, rfl⟩
  refine ⟨fun i => ⟨((J i : ℕ) + J' i) % p, Nat.mod_lt _ hp.out.pos⟩,
    r * r' * ∏ i, y i ^ (((J i : ℕ) + J' i) / p),
    R.mul_mem (R.mul_mem hr hr') (R.prod_mem fun i _ => R.pow_mem (hy i) _), ?_⟩
  show evalMonomial y J * r ^ p * (evalMonomial y J' * r' ^ p) = _
  have h := evalMonomial_mul_evalMonomial y J J'
  rw [mul_pow, mul_pow]
  linear_combination (r ^ p * r' ^ p) * h

lemma one_mem_pPowerSpan [hp : Fact p.Prime] (y : Fin m → K) (R : Subalgebra B K) : (1 : K) ∈ pPowerSpan p y R :=
  Submodule.subset_span ⟨fun _ => ⟨0, hp.out.pos⟩, 1, R.one_mem, by simp [evalMonomial]⟩

lemma mul_mem_pPowerSpan [Fact p.Prime] (y : Fin m → K) (R : Subalgebra B K) (hy : ∀ i, y i ∈ R)
    (a b : K) (ha : a ∈ pPowerSpan p y R) (hb : b ∈ pPowerSpan p y R) : a * b ∈ pPowerSpan p y R := by
  have h := Submodule.mul_mem_mul ha hb
  rw [pPowerSpan, Submodule.span_mul_span] at h
  exact Submodule.span_mono (pPowerGenerators_mul_self_subset y R hy) h

noncomputable def pPowerSubalgebra [Fact p.Prime] (y : Fin m → K) (R : Subalgebra B K) (hy : ∀ i, y i ∈ R) :
    Subalgebra B K :=
  (pPowerSpan p y R).toSubalgebra (one_mem_pPowerSpan y R) (fun a b => mul_mem_pPowerSpan y R hy a b)

lemma mem_pPowerSubalgebra_iff [Fact p.Prime] (y : Fin m → K) (R : Subalgebra B K) (hy : ∀ i, y i ∈ R) (x : K) :
    x ∈ pPowerSubalgebra (p := p) y R hy ↔ x ∈ pPowerSpan p y R := Iff.rfl

lemma pow_mem_pPowerSubalgebra [hp : Fact p.Prime] (y : Fin m → K) (R : Subalgebra B K) (hy : ∀ i, y i ∈ R)
    (r : K) (hr : r ∈ R) : r ^ p ∈ pPowerSubalgebra (p := p) y R hy :=
  Submodule.subset_span ⟨fun _ => ⟨0, hp.out.pos⟩, r, hr, by simp [evalMonomial]⟩

lemma generator_mem_pPowerSubalgebra [hp : Fact p.Prime] (y : Fin m → K) (R : Subalgebra B K) (hy : ∀ i, y i ∈ R)
    (l : Fin m) : y l ∈ pPowerSubalgebra (p := p) y R hy := by
  refine Submodule.subset_span ⟨fun i => if i = l then ⟨1, hp.out.one_lt⟩ else ⟨0, hp.out.pos⟩,
    1, R.one_mem, ?_⟩
  simp only [evalMonomial, one_pow, mul_one]
  rw [Finset.prod_eq_single l]
  · simp
  · intro i _ hi; simp [hi]
  · simp

lemma adjoin_le_pPowerSubalgebra [Fact p.Prime] (y : Fin m → K) (R : Subalgebra B K) (hy : ∀ i, y i ∈ R) :
    Algebra.adjoin B (Set.range y) ≤ pPowerSubalgebra (p := p) y R hy :=
  Algebra.adjoin_le (by rintro _ ⟨l, rfl⟩; exact generator_mem_pPowerSubalgebra y R hy l)

lemma inv_mem_pPowerSubalgebra [hp : Fact p.Prime] (y : Fin m → K) (R : Subalgebra B K) (hy : ∀ i, y i ∈ R)
    (b : K) (hb : b ∈ Algebra.adjoin B (Set.range y)) (hbR : b⁻¹ ∈ R) :
    b⁻¹ ∈ pPowerSubalgebra (p := p) y R hy := by
  by_cases h0 : b = 0
  · rw [h0, inv_zero]; exact Subalgebra.zero_mem _
  have e : b⁻¹ = b ^ (p - 1) * (b⁻¹) ^ p := by
    have : b ^ p = b ^ (p - 1) * b := by rw [← pow_succ, Nat.sub_add_cancel hp.out.pos]
    rw [inv_pow, this, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ h0), one_mul]
  rw [e]
  exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (adjoin_le_pPowerSubalgebra y R hy hb) _)
    (pow_mem_pPowerSubalgebra y R hy _ hbR)

end Desingularization.LogResolution.DeckTransformations.PPowerSubalgebra
