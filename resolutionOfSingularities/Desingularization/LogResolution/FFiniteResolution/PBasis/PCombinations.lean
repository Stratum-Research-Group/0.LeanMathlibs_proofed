import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasis
namespace Desingularization.LogResolution.PBasisDegree.PDegree

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Finset

variable (p : ℕ) [hp : Fact p.Prime]

section
variable {R : Type*} [CommRing R] [CharP R p] {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → R)

def pCombinations : Set R := {f | ∃ a : (ι → Fin p) → R, f = ∑ I, pMonomial p t I * a I ^ p}

def singleExponent (i : ι) : ι → Fin p := fun j => if j = i then ⟨1, hp.out.one_lt⟩ else ⟨0, hp.out.pos⟩

def zeroExponent : ι → Fin p := fun _ => ⟨0, hp.out.pos⟩

def exponentAddMod (I J : ι → Fin p) : ι → Fin p := fun j => ⟨((I j : ℕ) + J j) % p, Nat.mod_lt _ hp.out.pos⟩

omit [CharP R p] in
theorem pMonomial_zeroExponent : pMonomial p t (zeroExponent p) = 1 := by
  simp [pMonomial, zeroExponent]

omit [CharP R p] in
theorem pMonomial_singleExponent (i : ι) : pMonomial p t (singleExponent p i) = t i := by
  unfold pMonomial singleExponent
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

omit [CharP R p] in
theorem pMonomial_mul (I J : ι → Fin p) :
    pMonomial p t I * pMonomial p t J = pMonomial p t (exponentAddMod p I J) * (∏ j, t j ^ (((I j : ℕ) + J j) / p)) ^ p := by
  unfold pMonomial exponentAddMod
  rw [← Finset.prod_mul_distrib, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← pow_add, ← pow_mul, ← pow_add, Nat.mod_add_div']

omit [CharP R p] in
theorem pMonomial_mul_pow_mem_pCombinations (I : ι → Fin p) (c : R) : pMonomial p t I * c ^ p ∈ pCombinations p t := by
  refine ⟨fun J => if J = I then c else 0, ?_⟩
  rw [Finset.sum_eq_single I]
  · simp
  · intro J _ hJ; simp [hJ, zero_pow hp.out.ne_zero]
  · simp

omit [CharP R p] in
theorem pow_mem_pCombinations (c : R) : c ^ p ∈ pCombinations p t := by
  simpa [pMonomial_zeroExponent] using pMonomial_mul_pow_mem_pCombinations p t (zeroExponent p) c

omit [CharP R p] in
theorem apply_mem_pCombinations (i : ι) : t i ∈ pCombinations p t := by
  simpa [pMonomial_singleExponent] using pMonomial_mul_pow_mem_pCombinations p t (singleExponent p i) 1

omit [CharP R p] in
theorem zero_mem_pCombinations : (0 : R) ∈ pCombinations p t := ⟨0, by simp [zero_pow hp.out.ne_zero]⟩

theorem add_mem_pCombinations {f g : R} (hf : f ∈ pCombinations p t) (hg : g ∈ pCombinations p t) : f + g ∈ pCombinations p t := by
  obtain ⟨a, rfl⟩ := hf
  obtain ⟨b, rfl⟩ := hg
  refine ⟨a + b, ?_⟩
  simp only [Pi.add_apply, add_pow_char, mul_add, Finset.sum_add_distrib]

theorem sum_mem_pCombinations {α : Type*} (s : Finset α) (f : α → R) (h : ∀ i ∈ s, f i ∈ pCombinations p t) :
    ∑ i ∈ s, f i ∈ pCombinations p t :=
  Finset.sum_induction f (· ∈ pCombinations p t) (fun _ _ => add_mem_pCombinations p t) (zero_mem_pCombinations p t) h

theorem mul_mem_pCombinations {f g : R} (hf : f ∈ pCombinations p t) (hg : g ∈ pCombinations p t) : f * g ∈ pCombinations p t := by
  obtain ⟨a, rfl⟩ := hf
  obtain ⟨b, rfl⟩ := hg
  rw [Finset.sum_mul_sum]
  refine sum_mem_pCombinations p t _ _ fun I _ => sum_mem_pCombinations p t _ _ fun J _ => ?_
  have : pMonomial p t I * a I ^ p * (pMonomial p t J * b J ^ p) =
      pMonomial p t (exponentAddMod p I J) * ((∏ j, t j ^ (((I j : ℕ) + J j) / p)) * a I * b J) ^ p := by
    rw [mul_pow, mul_pow]; linear_combination (a I ^ p * b J ^ p) * pMonomial_mul p t I J
  rw [this]; exact pMonomial_mul_pow_mem_pCombinations p t _ _

def pCombinationSubring : Subring R where
  carrier := pCombinations p t
  mul_mem' := mul_mem_pCombinations p t
  one_mem' := by simpa using pow_mem_pCombinations p t 1
  add_mem' := add_mem_pCombinations p t
  zero_mem' := zero_mem_pCombinations p t
  neg_mem' := by
    intro f hf
    have : -f = (-1) ^ p * f := by rw [neg_one_pow_char]; ring
    rw [this]; exact mul_mem_pCombinations p t (pow_mem_pCombinations p t _) hf

theorem isPBasis_iff : IsPBasis p t ↔ (∀ f, f ∈ pCombinations p t) ∧ IsPIndependent p t := by
  constructor
  · intro h
    refine ⟨fun f => (h f).exists, fun a ha I => ?_⟩
    obtain ⟨c, _, hc⟩ := h 0
    have h1 := hc a ha.symm
    have h2 := hc 0 (by simp [zero_pow hp.out.ne_zero])
    rw [h1, ← h2]; rfl
  · rintro ⟨h1, h2⟩ f
    obtain ⟨a, ha⟩ := h1 f
    refine ⟨a, ha, fun b hb => ?_⟩
    funext I
    have := h2 (fun J => b J - a J) (by
      simp only [sub_pow_char, mul_sub, Finset.sum_sub_distrib]; rw [← hb, ← ha, sub_self]) I
    exact sub_eq_zero.1 this

end

section
variable (K : Type*) [Field K] [CharP K p]

abbrev frobeniusFieldRange : Subfield K := (frobenius K p).fieldRange

variable {K}

theorem mem_frobeniusFieldRange {c : K} : c ∈ frobeniusFieldRange p K ↔ ∃ a, a ^ p = c := by
  simp [frobeniusFieldRange, RingHom.mem_fieldRange, frobenius_def]

theorem pow_mem_frobeniusFieldRange (a : K) : a ^ p ∈ frobeniusFieldRange p K := (mem_frobeniusFieldRange p).2 ⟨a, rfl⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → K)

theorem top_le_span_pMonomial_iff : (⊤ ≤ Submodule.span (frobeniusFieldRange p K) (Set.range (pMonomial p t))) ↔ ∀ f, f ∈ pCombinations p t := by
  constructor
  · intro h f
    have hf := h (Submodule.mem_top (x := f))
    rw [Submodule.mem_span_range_iff_exists_fun] at hf
    obtain ⟨c, hc⟩ := hf
    choose a ha using fun I => (mem_frobeniusFieldRange p).1 (c I).2
    refine ⟨a, ?_⟩
    rw [← hc]
    refine Finset.sum_congr rfl fun I _ => ?_
    show (c I : K) * _ = _
    rw [← ha I, mul_comm]
  · intro h f _
    obtain ⟨a, rfl⟩ := h f
    refine Submodule.sum_mem _ fun I _ => ?_
    have : pMonomial p t I * a I ^ p = (⟨a I ^ p, pow_mem_frobeniusFieldRange p _⟩ : frobeniusFieldRange p K) • pMonomial p t I := by
      rw [mul_comm]; rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨I, rfl⟩)

theorem linearIndependent_pMonomial_iff : LinearIndependent (frobeniusFieldRange p K) (pMonomial p t) ↔ IsPIndependent p t := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h a ha I
    have := h (fun J => ⟨a J ^ p, pow_mem_frobeniusFieldRange p _⟩) (by
      rw [← ha]; refine Finset.sum_congr rfl fun J _ => ?_
      rw [mul_comm]; rfl) I
    have : a I ^ p = 0 := congrArg Subtype.val this
    exact pow_eq_zero_iff hp.out.ne_zero |>.1 this
  · intro h g hg I
    choose a ha using fun J => (mem_frobeniusFieldRange p).1 (g J).2
    have := h a (by
      rw [← hg]; refine Finset.sum_congr rfl fun J _ => ?_
      rw [ha, mul_comm]; rfl) I
    apply Subtype.ext
    rw [← ha, this, zero_pow hp.out.ne_zero]; rfl

theorem finrank_frobeniusFieldRange_of_isPBasis (h : IsPBasis p t) :
    FiniteDimensional (frobeniusFieldRange p K) K ∧ Module.finrank (frobeniusFieldRange p K) K = p ^ Fintype.card ι := by
  rw [isPBasis_iff] at h
  let b := Module.Basis.mk ((linearIndependent_pMonomial_iff p t).2 h.2) ((top_le_span_pMonomial_iff p t).2 h.1)
  refine ⟨Module.Finite.of_basis b, ?_⟩
  rw [Module.finrank_eq_card_basis b, Fintype.card_fun, Fintype.card_fin]

end

end Desingularization.LogResolution.PBasisDegree.PDegree
