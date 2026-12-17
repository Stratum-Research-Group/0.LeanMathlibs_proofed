import Desingularization.SemistableReduction.OrthonormalFrames.EtalePresentation
universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.EtaleGenerators
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis
open scoped Pointwise

variable {p : ℕ} {B K : Type u} [Field B] [Field K] [Algebra B K] {m : ℕ}

def monomialFrobeniusGenerators (p : ℕ) (y : Fin m → K) (R : Subalgebra B K) : Set K :=
  {x | ∃ (J : Fin m → Fin p) (r : K), r ∈ R ∧ x = basisMonomial y J * r ^ p}

noncomputable def monomialFrobeniusSpan (p : ℕ) (y : Fin m → K) (R : Subalgebra B K) : Submodule B K :=
  Submodule.span B (monomialFrobeniusGenerators p y R)

lemma basisMonomial_mul_basisMonomial [hp : Fact p.Prime] (y : Fin m → K) (J J' : Fin m → Fin p) :
    basisMonomial y J * basisMonomial y J' = basisMonomial y (fun i => ⟨((J i : ℕ) + J' i) % p, Nat.mod_lt _ hp.out.pos⟩) *
      (∏ i, y i ^ (((J i : ℕ) + J' i) / p)) ^ p := by
  simp only [basisMonomial, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_add, ← pow_mul, ← pow_add, mul_comm _ p, Nat.mod_add_div]

lemma monomialFrobeniusGenerators_mul_subset [hp : Fact p.Prime] (y : Fin m → K) (R : Subalgebra B K) (hy : ∀ i, y i ∈ R) :
    monomialFrobeniusGenerators p y R * monomialFrobeniusGenerators p y R ⊆ monomialFrobeniusGenerators p y R := by
  rintro _ ⟨x, ⟨J, r, hr, rfl⟩, x', ⟨J', r', hr', rfl⟩, rfl⟩
  refine ⟨fun i => ⟨((J i : ℕ) + J' i) % p, Nat.mod_lt _ hp.out.pos⟩,
    r * r' * ∏ i, y i ^ (((J i : ℕ) + J' i) / p),
    R.mul_mem (R.mul_mem hr hr') (R.prod_mem fun i _ => R.pow_mem (hy i) _), ?_⟩
  show basisMonomial y J * r ^ p * (basisMonomial y J' * r' ^ p) = _
  have h := basisMonomial_mul_basisMonomial y J J'
  rw [mul_pow, mul_pow]
  linear_combination (r ^ p * r' ^ p) * h

lemma one_mem_monomialFrobeniusSpan [hp : Fact p.Prime] (y : Fin m → K) (R : Subalgebra B K) : (1 : K) ∈ monomialFrobeniusSpan p y R :=
  Submodule.subset_span ⟨fun _ => ⟨0, hp.out.pos⟩, 1, R.one_mem, by simp [basisMonomial]⟩

lemma mul_mem_monomialFrobeniusSpan [Fact p.Prime] (y : Fin m → K) (R : Subalgebra B K) (hy : ∀ i, y i ∈ R)
    (a b : K) (ha : a ∈ monomialFrobeniusSpan p y R) (hb : b ∈ monomialFrobeniusSpan p y R) : a * b ∈ monomialFrobeniusSpan p y R := by
  have h := Submodule.mul_mem_mul ha hb
  rw [monomialFrobeniusSpan, Submodule.span_mul_span] at h
  exact Submodule.span_mono (monomialFrobeniusGenerators_mul_subset y R hy) h

noncomputable def monomialFrobeniusSubalgebra [Fact p.Prime] (y : Fin m → K) (R : Subalgebra B K) (hy : ∀ i, y i ∈ R) :
    Subalgebra B K :=
  (monomialFrobeniusSpan p y R).toSubalgebra (one_mem_monomialFrobeniusSpan y R) (fun a b => mul_mem_monomialFrobeniusSpan y R hy a b)

lemma mem_monomialFrobeniusSubalgebra_iff [Fact p.Prime] (y : Fin m → K) (R : Subalgebra B K) (hy : ∀ i, y i ∈ R) (x : K) :
    x ∈ monomialFrobeniusSubalgebra (p := p) y R hy ↔ x ∈ monomialFrobeniusSpan p y R := Iff.rfl

lemma pow_char_mem_monomialFrobeniusSubalgebra [hp : Fact p.Prime] (y : Fin m → K) (R : Subalgebra B K) (hy : ∀ i, y i ∈ R)
    (r : K) (hr : r ∈ R) : r ^ p ∈ monomialFrobeniusSubalgebra (p := p) y R hy :=
  Submodule.subset_span ⟨fun _ => ⟨0, hp.out.pos⟩, r, hr, by simp [basisMonomial]⟩

lemma generator_mem_monomialFrobeniusSubalgebra [hp : Fact p.Prime] (y : Fin m → K) (R : Subalgebra B K) (hy : ∀ i, y i ∈ R)
    (l : Fin m) : y l ∈ monomialFrobeniusSubalgebra (p := p) y R hy := by
  refine Submodule.subset_span ⟨fun i => if i = l then ⟨1, hp.out.one_lt⟩ else ⟨0, hp.out.pos⟩,
    1, R.one_mem, ?_⟩
  simp only [basisMonomial, one_pow, mul_one]
  rw [Finset.prod_eq_single l]
  · simp
  · intro i _ hi; simp [hi]
  · simp

lemma adjoin_range_le_monomialFrobeniusSubalgebra [Fact p.Prime] (y : Fin m → K) (R : Subalgebra B K) (hy : ∀ i, y i ∈ R) :
    Algebra.adjoin B (Set.range y) ≤ monomialFrobeniusSubalgebra (p := p) y R hy :=
  Algebra.adjoin_le (by rintro _ ⟨l, rfl⟩; exact generator_mem_monomialFrobeniusSubalgebra y R hy l)

lemma inv_mem_monomialFrobeniusSubalgebra [hp : Fact p.Prime] (y : Fin m → K) (R : Subalgebra B K) (hy : ∀ i, y i ∈ R)
    (b : K) (hb : b ∈ Algebra.adjoin B (Set.range y)) (hbR : b⁻¹ ∈ R) :
    b⁻¹ ∈ monomialFrobeniusSubalgebra (p := p) y R hy := by
  by_cases h0 : b = 0
  · rw [h0, inv_zero]; exact Subalgebra.zero_mem _
  have e : b⁻¹ = b ^ (p - 1) * (b⁻¹) ^ p := by
    have : b ^ p = b ^ (p - 1) * b := by rw [← pow_succ, Nat.sub_add_cancel hp.out.pos]
    rw [inv_pow, this, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ h0), one_mul]
  rw [e]
  exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (adjoin_range_le_monomialFrobeniusSubalgebra y R hy hb) _)
    (pow_char_mem_monomialFrobeniusSubalgebra y R hy _ hbR)

end Desingularization.SemistableReduction.AffinoidFrames.EtaleGenerators
