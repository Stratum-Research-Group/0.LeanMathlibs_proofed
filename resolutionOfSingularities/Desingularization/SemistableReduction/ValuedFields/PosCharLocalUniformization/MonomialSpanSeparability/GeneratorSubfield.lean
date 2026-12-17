import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.MonomialSpanSeparability.ReductionData
open IntermediateField Polynomial

universe u

namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.PBasisSpanning.GeneratorSpan

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma isSeparable_of_le {F E : IntermediateField k K} (h : F ≤ E) {x : K} (hs : IsSeparable F x) :
    IsSeparable E x := by
  have hint := hs.isIntegral
  have hdvd : minpoly E x ∣ (minpoly F x).map (inclusion h).toRingHom := by
    apply minpoly.dvd
    rw [aeval_def, eval₂_map]
    have : (algebraMap E K).comp (inclusion h).toRingHom = algebraMap F K := rfl
    rw [this, ← aeval_def, minpoly.aeval]
  exact Polynomial.Separable.of_dvd ((show (minpoly F x).Separable from hs).map) hdvd

lemma mem_span_of_isSeparable_pow {p : ℕ} [Fact p.Prime] [CharP K p] (E : IntermediateField k K) (x : K)
    (hs : IsSeparable E x) (hp : x ^ p ∈ E) : x ∈ E := by
  have hint : IsIntegral E x := hs.isIntegral
  set m := minpoly E x
  have hdvd : m ∣ X ^ p - C (⟨x ^ p, hp⟩ : E) := by
    apply minpoly.dvd
    simp
  have hmap : m.map (algebraMap E K) ∣ (X - C x) ^ p := by
    have := Polynomial.map_dvd (algebraMap E K) hdvd
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C] at this
    have e : (X - C x) ^ p = X ^ p - C (algebraMap E K ⟨x ^ p, hp⟩) := by
      rw [sub_pow_char, ← C_pow]; rfl
    rwa [e]
  obtain ⟨i, hi, hassoc⟩ := (dvd_prime_pow (prime_X_sub_C x) p).1 hmap
  have heq : m.map (algebraMap E K) = (X - C x) ^ i :=
    eq_of_monic_of_associated ((minpoly.monic hint).map _) ((monic_X_sub_C x).pow i) hassoc
  have hsep : ((X - C x) ^ i).Separable := heq ▸ (show m.Separable from hs).map
  have hdeg : m.natDegree = i := by
    have := congrArg natDegree heq
    rwa [natDegree_map, natDegree_pow, natDegree_X_sub_C, mul_one] at this
  have hi0 : i ≠ 0 := by
    rw [← hdeg]; exact (minpoly.natDegree_pos hint).ne'
  have hi1 := (hsep.of_pow (not_isUnit_X_sub_C x) hi0).2
  have : m.natDegree = 1 := hdeg.trans hi1
  obtain ⟨y, hy⟩ := (minpoly.natDegree_eq_one_iff).mp this
  rw [← hy]; exact y.2

end

section
variable {K : Type u} [Field K] {p n : ℕ} [hpF : Fact p.Prime] [CharP K p] (t : Fin n → K)

def baseIndex : Fin n → Fin p := fun _ => ⟨0, hpF.out.pos⟩

lemma monomial_of_index_zero : monomial p n t baseIndex = 1 := by simp [monomial, baseIndex]

lemma monomial_single (i : Fin n) :
    monomial p n t (Pi.single i ⟨1, hpF.out.one_lt⟩) = t i := by
  classical
  unfold monomial
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_apply, hj]
  · simp

lemma representation_add {f g : K} {a b : (Fin n → Fin p) → K} (hf : IsRepresentative p n t f a) (hg : IsRepresentative p n t g b) :
    IsRepresentative p n t (f + g) (a + b) := by
  unfold IsRepresentative at *
  rw [hf, hg, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Pi.add_apply, add_pow_char, mul_add]

lemma representation_single (J : Fin n → Fin p) (x : K) :
    IsRepresentative p n t (monomial p n t J * x ^ p) (Pi.single J x) := by
  classical
  unfold IsRepresentative
  rw [Finset.sum_eq_single J]
  · simp
  · intro I _ hI; simp [Pi.single_apply, hI, zero_pow hpF.out.ne_zero]
  · simp

lemma representation_smul_pow_char {f : K} {a : (Fin n → Fin p) → K} (hf : IsRepresentative p n t f a) (b : K) :
    IsRepresentative p n t (b ^ p * f) (fun I => b * a I) := by
  unfold IsRepresentative at *
  rw [hf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  ring

lemma representation_zero : IsRepresentative p n t 0 0 := by
  unfold IsRepresentative; simp [zero_pow hpF.out.ne_zero]

lemma monomial_mul (I J : Fin n → Fin p) : monomial p n t I * monomial p n t J =
    monomial p n t (fun i => ⟨((I i : ℕ) + J i) % p, Nat.mod_lt _ hpF.out.pos⟩) *
      (∏ i, t i ^ (((I i : ℕ) + J i) / p)) ^ p := by
  unfold monomial
  rw [← Finset.prod_mul_distrib, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_add, ← pow_mul, ← pow_add]
  congr 1
  exact (Nat.mod_add_div' _ p).symm

def MemGeneratorSet (g : K) : Prop := ∃ a : (Fin n → Fin p) → K, IsRepresentative p n t g a

lemma sum_mem_span {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, MemGeneratorSet (p := p) t (f i)) :
    MemGeneratorSet (p := p) t (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ ⟨_, hx⟩ ⟨_, hy⟩ => ⟨_, representation_add t hx hy⟩) ⟨0, representation_zero t⟩ h

lemma mul_mem_span {f g : K} (hf : MemGeneratorSet (p := p) t f) (hg : MemGeneratorSet (p := p) t g) :
    MemGeneratorSet (p := p) t (f * g) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  rw [ha, hb, Finset.sum_mul_sum]
  refine sum_mem_span t _ _ fun I _ => sum_mem_span t _ _ fun J _ => ?_
  rw [show monomial p n t I * a I ^ p * (monomial p n t J * b J ^ p) =
    (monomial p n t I * monomial p n t J) * (a I * b J) ^ p by ring, monomial_mul, mul_assoc, ← mul_pow]
  exact ⟨_, representation_single t _ _⟩

lemma one_mem_span : MemGeneratorSet (p := p) t (1 : K) := by
  have := representation_single t (baseIndex (p := p)) (1 : K)
  rw [monomial_of_index_zero, one_pow, one_mul] at this
  exact ⟨_, this⟩

lemma pow_mem_span {f : K} (hf : MemGeneratorSet (p := p) t f) (j : ℕ) : MemGeneratorSet (p := p) t (f ^ j) := by
  induction j with
  | zero => rw [pow_zero]; exact one_mem_span t
  | succ j ih => rw [pow_succ]; exact mul_mem_span t ih hf

lemma pow_char_mem_span (x : K) : MemGeneratorSet (p := p) t (x ^ p) := by
  have := representation_single t (baseIndex (p := p)) x
  rw [monomial_of_index_zero, one_mul] at this
  exact ⟨_, this⟩

lemma smul_pow_char_mem_span {f : K} (hf : MemGeneratorSet (p := p) t f) (b : K) : MemGeneratorSet (p := p) t (b ^ p * f) := by
  obtain ⟨a, ha⟩ := hf; exact ⟨_, representation_smul_pow_char t ha b⟩

def generatorSubfield (C : Type u) [Field C] [Algebra C K] [IsAlgClosed C] : IntermediateField C K where
  carrier := {g | MemGeneratorSet (p := p) t g}
  mul_mem' := fun ha hb => mul_mem_span t ha hb
  one_mem' := one_mem_span t
  add_mem' := fun ⟨_, ha⟩ ⟨_, hb⟩ => ⟨_, representation_add t ha hb⟩
  zero_mem' := ⟨0, representation_zero t⟩
  algebraMap_mem' := fun c => by
    obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq c hpF.out.pos
    show MemGeneratorSet t _
    rw [← hc', map_pow]
    exact pow_char_mem_span t _
  inv_mem' := fun g hg => by
    show MemGeneratorSet t _
    have e : g⁻¹ = (g⁻¹) ^ p * g ^ (p - 1) := by
      by_cases h0 : g = 0
      · subst h0
        rw [inv_zero, zero_pow hpF.out.ne_zero, zero_mul]
      · obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hpF.out.pos; omega⟩
        rw [hq, Nat.add_sub_cancel, inv_pow, pow_succ]
        field_simp
    rw [e]
    exact smul_pow_char_mem_span t (pow_mem_span t hg _) _

end

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.PBasisSpanning.GeneratorSpan

namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.PBasisSpanning

open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.PBasisSpanning.GeneratorSpan in
theorem span_monomials_eq_top : polynomialSpan := by
  intro p C K _ _ _ n t hS
  obtain ⟨hp, hch, halg, _, _, hsep⟩ := hS
  haveI := Fact.mk hp
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap C K).injective p
  set T := generatorSubfield (p := p) t C
  have hle : adjoin C (Set.range t) ≤ T := by
    rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have := representation_single t (Pi.single i ⟨1, hp.one_lt⟩) (1 : K)
    rw [monomial_single, one_pow, mul_one] at this
    exact ⟨_, this⟩
  intro f
  have hs : IsSeparable (adjoin C (Set.range t)) f := Algebra.IsSeparable.isSeparable _ f
  exact mem_span_of_isSeparable_pow T f (isSeparable_of_le hle hs) (pow_char_mem_span t f)

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.PBasisSpanning
