import Desingularization.SemistableReduction.OrthonormalFrames.PBasisCoefficientSeries
universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.FrobeniusSpan
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

def frobeniusSpanSet {σ : Type} (p : ℕ) {F E : Type u} [Field F] [Field E] (ι : F →+* E) (x : σ → E) {j m : ℕ}
    (u : Fin j → F) (yt : Fin m → MvPolynomial σ F) : Set E :=
  {e | ∃ s : (Fin j → Fin p) → (Fin m → Fin p) → MvPolynomial σ F, e = ∑ I, ∑ L,
    ι (basisMonomial u I) * (∏ l, MvPolynomial.eval₂ ι x (yt l) ^ (L l : ℕ)) * MvPolynomial.eval₂ ι x (s I L) ^ p}

lemma pow_eq_pow_mod_mul_pow_div_pow {p : ℕ} {M : Type*} [Monoid M] (a : M) (n : ℕ) :
    a ^ n = a ^ (n % p) * (a ^ (n / p)) ^ p := by
  rw [← pow_mul, ← pow_add, mul_comm, Nat.mod_add_div]

lemma prod_pow_eq_prod_pow_mod_mul_prod_pow_div_pow {p : ℕ} {M : Type*} [CommMonoid M] {ι' : Type*} [Fintype ι'] (f : ι' → M)
    (n : ι' → ℕ) : ∏ i, f i ^ n i = (∏ i, f i ^ (n i % p)) * (∏ i, f i ^ (n i / p)) ^ p := by
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => pow_eq_pow_mod_mul_pow_div_pow (f i) (n i)

section
variable {σ : Type} {p : ℕ} [hp : Fact p.Prime] {F : Type u} [Field F] {E : Type u} [Field E]
  [CharP E p] {ι : F →+* E} {x : σ → E} {j m : ℕ} {u : Fin j → F}
  {yt : Fin m → MvPolynomial σ F}

lemma zero_mem_frobeniusSpanSet : (0 : E) ∈ frobeniusSpanSet p ι x u yt :=
  ⟨fun _ _ => 0, by simp [zero_pow hp.out.ne_zero]⟩

lemma add_mem_frobeniusSpanSet {e e' : E} (he : e ∈ frobeniusSpanSet p ι x u yt) (he' : e' ∈ frobeniusSpanSet p ι x u yt) :
    e + e' ∈ frobeniusSpanSet p ι x u yt := by
  obtain ⟨s, rfl⟩ := he
  obtain ⟨s', rfl⟩ := he'
  refine ⟨fun I L => s I L + s' I L, ?_⟩
  simp only [MvPolynomial.eval₂_add, add_pow_char, mul_add, Finset.sum_add_distrib]

lemma sum_mem_frobeniusSpanSet {κ : Type*} (s : Finset κ) (f : κ → E) (h : ∀ i ∈ s, f i ∈ frobeniusSpanSet p ι x u yt) :
    ∑ i ∈ s, f i ∈ frobeniusSpanSet p ι x u yt := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_frobeniusSpanSet
  | insert b s hb ih =>
    rw [Finset.sum_insert hb]
    exact add_mem_frobeniusSpanSet (h b (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma monomial_mul_pow_mem_frobeniusSpanSet (e : Fin j → ℕ) (L' : Fin m → ℕ) (q : MvPolynomial σ F) :
    ι (∏ i, u i ^ e i) * (∏ l, MvPolynomial.eval₂ ι x (yt l) ^ L' l) *
      MvPolynomial.eval₂ ι x q ^ p ∈ frobeniusSpanSet p ι x u yt := by
  classical
  let I0 : Fin j → Fin p := fun i => ⟨e i % p, Nat.mod_lt _ hp.out.pos⟩
  let L0 : Fin m → Fin p := fun l => ⟨L' l % p, Nat.mod_lt _ hp.out.pos⟩
  let q' : MvPolynomial σ F := MvPolynomial.C (∏ i, u i ^ (e i / p)) * (∏ l, yt l ^ (L' l / p)) * q
  refine ⟨fun I L => if I = I0 ∧ L = L0 then q' else 0, ?_⟩
  rw [Finset.sum_eq_single I0, Finset.sum_eq_single L0]
  · simp only [and_self, if_true, q', MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
      MvPolynomial.eval₂_prod, MvPolynomial.eval₂_pow, mul_pow]
    rw [prod_pow_eq_prod_pow_mod_mul_prod_pow_div_pow (p := p) (fun i => u i) e, prod_pow_eq_prod_pow_mod_mul_prod_pow_div_pow (p := p) _ L']
    simp only [map_mul, map_pow, basisMonomial, I0, L0]
    ring
  · intro L _ hL
    simp [hL, zero_pow hp.out.ne_zero]
  · simp
  · intro I _ hI
    apply Finset.sum_eq_zero
    intro L _
    simp [hI, zero_pow hp.out.ne_zero]
  · simp

lemma mul_mem_frobeniusSpanSet {e e' : E} (he : e ∈ frobeniusSpanSet p ι x u yt) (he' : e' ∈ frobeniusSpanSet p ι x u yt) :
    e * e' ∈ frobeniusSpanSet p ι x u yt := by
  obtain ⟨s, rfl⟩ := he
  obtain ⟨s', rfl⟩ := he'
  rw [Finset.sum_mul]; apply sum_mem_frobeniusSpanSet; intro I _
  rw [Finset.sum_mul]; apply sum_mem_frobeniusSpanSet; intro L _
  rw [Finset.mul_sum]; apply sum_mem_frobeniusSpanSet; intro I' _
  rw [Finset.mul_sum]; apply sum_mem_frobeniusSpanSet; intro L' _
  have := monomial_mul_pow_mem_frobeniusSpanSet (ι := ι) (x := x) (u := u) (yt := yt) (p := p)
    (fun i => (I i : ℕ) + I' i) (fun l => (L l : ℕ) + L' l) (s I L * s' I' L')
  convert this using 1
  simp only [basisMonomial, MvPolynomial.eval₂_mul, mul_pow, pow_add, Finset.prod_mul_distrib, map_mul]
  ring

lemma map_mem_frobeniusSpanSet (hu1 : ∀ c : F, ∃ α : (Fin j → Fin p) → F, c = ∑ I, basisMonomial u I * α I ^ p) (c : F) :
    ι c ∈ frobeniusSpanSet p ι x u yt := by
  obtain ⟨α, hα⟩ := hu1 c
  rw [hα, map_sum]
  apply sum_mem_frobeniusSpanSet
  intro I _
  have := monomial_mul_pow_mem_frobeniusSpanSet (ι := ι) (x := x) (u := u) (yt := yt) (p := p)
    (fun i => (I i : ℕ)) (fun _ => 0) (MvPolynomial.C (α I))
  convert this using 1
  simp [basisMonomial]

lemma eval₂_mem_frobeniusSpanSet (hu1 : ∀ c : F, ∃ α : (Fin j → Fin p) → F, c = ∑ I, basisMonomial u I * α I ^ p)
    (hx : ∀ a, x a ∈ frobeniusSpanSet p ι x u yt) (Q : MvPolynomial σ F) :
    MvPolynomial.eval₂ ι x Q ∈ frobeniusSpanSet p ι x u yt := by
  induction Q using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.eval₂_C]; exact map_mem_frobeniusSpanSet hu1 c
  | add f g hf hg => rw [MvPolynomial.eval₂_add]; exact add_mem_frobeniusSpanSet hf hg
  | mul_X f n hf => rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]; exact mul_mem_frobeniusSpanSet hf (hx n)

theorem exists_eval₂_sub_sum_pow_eq_zero (hu1 : ∀ c : F, ∃ α : (Fin j → Fin p) → F, c = ∑ I, basisMonomial u I * α I ^ p)
    (hx : ∀ a, x a ∈ frobeniusSpanSet p ι x u yt) (Q : MvPolynomial σ F) :
    ∃ s : (Fin j → Fin p) → (Fin m → Fin p) → MvPolynomial σ F, MvPolynomial.eval₂ ι x
      (Q - ∑ I, ∑ L, MvPolynomial.C (basisMonomial u I) * (∏ l, yt l ^ (L l : ℕ)) * s I L ^ p) = 0 := by
  obtain ⟨s, hs⟩ := eval₂_mem_frobeniusSpanSet hu1 hx Q
  refine ⟨s, ?_⟩
  rw [MvPolynomial.eval₂_sub, hs, sub_eq_zero]
  simp only [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
    MvPolynomial.eval₂_prod, MvPolynomial.eval₂_pow]

end

end Desingularization.SemistableReduction.AffinoidFrames.FrobeniusSpan
