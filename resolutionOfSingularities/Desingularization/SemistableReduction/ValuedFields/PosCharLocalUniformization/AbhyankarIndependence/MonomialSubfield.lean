import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationCompatibility.BlowupCompatibility
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationCompatibility.HenselizationMembership
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma isSeparable_of_le {F E : IntermediateField k K} (h : F ≤ E) {x : K} (hs : IsSeparable F x) :
    IsSeparable E x := by
  have hdvd : minpoly E x ∣ (minpoly F x).map (inclusion h).toRingHom := by
    apply minpoly.dvd
    rw [aeval_def, eval₂_map]
    have : (algebraMap E K).comp (inclusion h).toRingHom = algebraMap F K := rfl
    rw [this, ← aeval_def, minpoly.aeval]
  exact Polynomial.Separable.of_dvd ((show (minpoly F x).Separable from hs).map) hdvd

lemma mem_of_pow_mem_of_isSeparable {p : ℕ} [Fact p.Prime] [CharP K p] (E : IntermediateField k K) (x : K)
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

lemma isSeparable_of_isRoot (E : IntermediateField k K) (g : E[X]) (θ : K)
    (h0 : aeval θ g = 0) (h1 : aeval θ (derivative g) ≠ 0) : IsSeparable E θ := by
  have hg0 : g ≠ 0 := by rintro rfl; simp at h1
  have hint : IsIntegral E θ := ⟨g * C g.leadingCoeff⁻¹, monic_mul_leadingCoeff_inv hg0, by
    rw [eval₂_mul, ← aeval_def, h0, zero_mul]⟩
  obtain ⟨q, hq⟩ := minpoly.dvd E θ h0
  have hm : aeval θ (derivative (minpoly E θ)) ≠ 0 := by
    intro hm
    apply h1
    rw [hq, derivative_mul, map_add, map_mul, map_mul, hm, minpoly.aeval]; ring
  show (minpoly E θ).Separable
  refine (Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hint)).2 fun hd => ?_
  rw [hd, map_zero] at hm
  exact hm rfl

end

section
variable {Ω : Type u} [Field Ω] {p : ℕ} [hpF : Fact p.Prime] [CharP Ω p] {Cs : Subfield Ω}
  (K : IntermediateField Cs Ω) {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → Ω)

def IsSumUniformizerMonomialMulPow (q : ℕ) (g : Ω) : Prop :=
  ∃ c : (ι → Fin q) → Ω, (∀ I, c I ∈ K) ∧ g = ∑ I, SemistableNormalForm.uniformizerMonomial t I * c I ^ q

lemma isMonomial_zero : SemistableNormalForm.uniformizerMonomial (p := p) t (fun _ => ⟨0, hpF.out.pos⟩) = 1 := by
  simp [SemistableNormalForm.uniformizerMonomial]

lemma isMonomial_single (i : ι) : SemistableNormalForm.uniformizerMonomial t (Pi.single i (⟨1, hpF.out.one_lt⟩ : Fin p)) = t i := by
  unfold SemistableNormalForm.uniformizerMonomial
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

lemma single_mem (J : ι → Fin p) {y : Ω} (hy : y ∈ K) : IsSumUniformizerMonomialMulPow K t p (SemistableNormalForm.uniformizerMonomial t J * y ^ p) := by
  refine ⟨Pi.single J y, fun I => ?_, ?_⟩
  · by_cases h : I = J
    · subst h; simpa using hy
    · simp [h, zero_mem]
  · rw [Finset.sum_eq_single J]
    · simp
    · intro I _ hI; simp [hI, zero_pow hpF.out.ne_zero]
    · simp

lemma add_mem {f g : Ω} (hf : IsSumUniformizerMonomialMulPow K t p f) (hg : IsSumUniformizerMonomialMulPow K t p g) : IsSumUniformizerMonomialMulPow K t p (f + g) := by
  obtain ⟨a, ha, rfl⟩ := hf
  obtain ⟨b, hb, rfl⟩ := hg
  refine ⟨a + b, fun I => AddMemClass.add_mem (ha I) (hb I), ?_⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Pi.add_apply, add_pow_char, mul_add]

lemma zero_mem : IsSumUniformizerMonomialMulPow K t p 0 :=
  ⟨0, fun _ => ZeroMemClass.zero_mem K, by simp [zero_pow hpF.out.ne_zero]⟩

lemma sum_mem {κ : Type} (s : Finset κ) (f : κ → Ω) (h : ∀ i ∈ s, IsSumUniformizerMonomialMulPow K t p (f i)) :
    IsSumUniformizerMonomialMulPow K t p (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ hx hy => add_mem K t hx hy) (zero_mem K t) h

lemma isMonomial_mul (I J : ι → Fin p) : SemistableNormalForm.uniformizerMonomial t I * SemistableNormalForm.uniformizerMonomial t J =
    SemistableNormalForm.uniformizerMonomial t (fun i => (⟨((I i : ℕ) + J i) % p, Nat.mod_lt _ hpF.out.pos⟩ : Fin p)) *
      (∏ i, t i ^ (((I i : ℕ) + J i) / p)) ^ p := by
  unfold SemistableNormalForm.uniformizerMonomial
  rw [← Finset.prod_mul_distrib, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_add, ← pow_mul, ← pow_add]
  congr 1
  exact (Nat.mod_add_div' _ p).symm

variable {t}

lemma mul_mem (ht : ∀ i, t i ∈ K) {f g : Ω} (hf : IsSumUniformizerMonomialMulPow K t p f) (hg : IsSumUniformizerMonomialMulPow K t p g) :
    IsSumUniformizerMonomialMulPow K t p (f * g) := by
  obtain ⟨a, ha, rfl⟩ := hf
  obtain ⟨b, hb, rfl⟩ := hg
  rw [Finset.sum_mul_sum]
  refine sum_mem K t _ _ fun I _ => sum_mem K t _ _ fun J _ => ?_
  rw [show SemistableNormalForm.uniformizerMonomial t I * a I ^ p * (SemistableNormalForm.uniformizerMonomial t J * b J ^ p) =
    (SemistableNormalForm.uniformizerMonomial t I * SemistableNormalForm.uniformizerMonomial t J) * (a I * b J) ^ p by ring, isMonomial_mul, mul_assoc, ← mul_pow]
  refine single_mem K t _ (MulMemClass.mul_mem (prod_mem fun i _ => pow_mem (ht i) _) (MulMemClass.mul_mem (ha I) (hb J)))

lemma pow_expChar_pow_mem {y : Ω} (hy : y ∈ K) : IsSumUniformizerMonomialMulPow K t p (y ^ p) := by
  have := single_mem K t (fun _ => ⟨0, hpF.out.pos⟩) hy
  rwa [isMonomial_zero, one_mul] at this

lemma pow_mem (ht : ∀ i, t i ∈ K) {f : Ω} (hf : IsSumUniformizerMonomialMulPow K t p f) (j : ℕ) :
    IsSumUniformizerMonomialMulPow K t p (f ^ j) := by
  induction j with
  | zero => rw [pow_zero]; exact pow_expChar_pow_mem K (one_mem K) |>.imp fun c h => by simpa using h
  | succ j ih => rw [pow_succ]; exact mul_mem K ht ih hf

lemma mem_of_le (ht : ∀ i, t i ∈ K) {f : Ω} (hf : IsSumUniformizerMonomialMulPow K t p f) : f ∈ K := by
  obtain ⟨a, ha, rfl⟩ := hf
  exact _root_.sum_mem fun I _ => MulMemClass.mul_mem (prod_mem fun i _ => _root_.pow_mem (ht i) _) (_root_.pow_mem (ha I) _)

def baseField [IsAlgClosed Cs] (ht : ∀ i, t i ∈ K) : IntermediateField Cs Ω where
  carrier := {g | IsSumUniformizerMonomialMulPow K t p g}
  mul_mem' := fun ha hb => mul_mem K ht ha hb
  one_mem' := by simpa using pow_expChar_pow_mem (p := p) (t := t) K (one_mem K)
  add_mem' := fun ha hb => add_mem K t ha hb
  zero_mem' := zero_mem K t
  algebraMap_mem' := fun c => by
    obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq c hpF.out.pos
    show IsSumUniformizerMonomialMulPow K t p _
    rw [← hc', map_pow]
    exact pow_expChar_pow_mem K (K.algebraMap_mem c')
  inv_mem' := fun g hg => by
    show IsSumUniformizerMonomialMulPow K t p _
    have hgK : g ∈ K := mem_of_le K ht hg
    have e : g⁻¹ = (g⁻¹) ^ p * g ^ (p - 1) := by
      by_cases h0 : g = 0
      · subst h0
        rw [inv_zero, zero_pow hpF.out.ne_zero, zero_mul]
      · obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hpF.out.pos; omega⟩
        rw [hq, Nat.add_sub_cancel, inv_pow, pow_succ]
        field_simp
    rw [e]
    obtain ⟨a, ha, ha'⟩ := pow_mem K ht hg (p - 1)
    refine ⟨fun I => g⁻¹ * a I, fun I => MulMemClass.mul_mem (inv_mem hgK) (ha I), ?_⟩
    rw [ha', Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    ring

end

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation
