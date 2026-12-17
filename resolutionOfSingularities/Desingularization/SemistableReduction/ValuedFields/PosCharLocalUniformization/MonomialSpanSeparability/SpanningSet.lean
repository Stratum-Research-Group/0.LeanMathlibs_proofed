import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.MonomialSpanSeparability.GeneratorSubfield
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.MonomialSpanSeparability.MonomialFiltration
open IntermediateField

universe u

namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.PBasisSpanning.SpanningSet

open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.PBasisSpanning.GeneratorSpan

section
variable {C K : Type u} [Field C] [Field K] [Algebra C K] {p n : ℕ} [hpF : Fact p.Prime] [CharP K p]
  (t : Fin n → K) (A : Subalgebra C K)

def MemSpanningSet (g : K) : Prop := ∃ a : (Fin n → Fin p) → K, IsRepresentative p n t g a ∧ ∀ I, a I ∈ A

lemma single_mem_span (J : Fin n → Fin p) {x : K} (hx : x ∈ A) :
    MemSpanningSet (p := p) t A (monomial p n t J * x ^ p) := by
  classical
  refine ⟨_, representation_single t J x, fun I => ?_⟩
  by_cases h : I = J
  · subst h; simpa using hx
  · simp [h]

lemma add_mem_span {f g : K} (hf : MemSpanningSet (p := p) t A f) (hg : MemSpanningSet (p := p) t A g) :
    MemSpanningSet (p := p) t A (f + g) := by
  obtain ⟨a, ha, ha'⟩ := hf
  obtain ⟨b, hb, hb'⟩ := hg
  exact ⟨_, representation_add t ha hb, fun I => add_mem (ha' I) (hb' I)⟩

lemma zero_mem_span : MemSpanningSet (p := p) t A 0 := ⟨0, representation_zero t, fun _ => zero_mem _⟩

lemma sum_mem_span {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, MemSpanningSet (p := p) t A (f i)) :
    MemSpanningSet (p := p) t A (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ hx hy => add_mem_span t A hx hy) (zero_mem_span t A) h

lemma mul_mem_span (ht : ∀ i, t i ∈ A) {f g : K} (hf : MemSpanningSet (p := p) t A f)
    (hg : MemSpanningSet (p := p) t A g) : MemSpanningSet (p := p) t A (f * g) := by
  obtain ⟨a, ha, ha'⟩ := hf
  obtain ⟨b, hb, hb'⟩ := hg
  rw [ha, hb, Finset.sum_mul_sum]
  refine sum_mem_span t A _ _ fun I _ => sum_mem_span t A _ _ fun J _ => ?_
  rw [show monomial p n t I * a I ^ p * (monomial p n t J * b J ^ p) =
    (monomial p n t I * monomial p n t J) * (a I * b J) ^ p by ring, monomial_mul, mul_assoc, ← mul_pow]
  exact single_mem_span t A _ (mul_mem (Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (ht i) _)
    (mul_mem (ha' I) (hb' J)))

lemma smul_pow_char_mem_span {f : K} (hf : MemSpanningSet (p := p) t A f) {b : K} (hb : b ∈ A) :
    MemSpanningSet (p := p) t A (b ^ p * f) := by
  obtain ⟨a, ha, ha'⟩ := hf
  exact ⟨_, representation_smul_pow_char t ha b, fun I => mul_mem hb (ha' I)⟩

def spanningSet [IsAlgClosed C] (ht : ∀ i, t i ∈ A) : Subalgebra C K where
  carrier := {g | MemSpanningSet (p := p) t A g}
  mul_mem' := fun ha hb => mul_mem_span t A ht ha hb
  one_mem' := by
    have := single_mem_span (p := p) t A baseIndex (one_mem A)
    rw [monomial_of_index_zero, one_pow, one_mul] at this
    exact this
  add_mem' := fun ha hb => add_mem_span t A ha hb
  zero_mem' := zero_mem_span t A
  algebraMap_mem' := fun c => by
    obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq c hpF.out.pos
    have := single_mem_span (p := p) t A baseIndex (A.algebraMap_mem c')
    rw [monomial_of_index_zero, one_mul, ← map_pow, hc'] at this
    exact this

end

lemma inv_eq_pow {K : Type u} [Field K] {p : ℕ} (hp : 0 < p) (g : K) :
    g⁻¹ = (g⁻¹) ^ p * g ^ (p - 1) := by
  by_cases h0 : g = 0
  · subst h0
    rw [inv_zero, zero_pow hp.ne', zero_mul]
  · obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    rw [hq, Nat.add_sub_cancel, inv_pow, pow_succ]
    field_simp

lemma exists_denominator {C K : Type u} [Field C] [Field K] [Algebra C K] {n : ℕ} (t : Fin n → K)
    {ι : Type} [Fintype ι] (e : ι → K) (he : ∀ i, e i ∈ adjoin C (Set.range t)) :
    ∃ G ∈ Algebra.adjoin C (Set.range t), G ≠ 0 ∧ ∀ i, e i * G ∈ Algebra.adjoin C (Set.range t) := by
  classical
  have h1 : ∀ i, ∃ g ∈ Algebra.adjoin C (Set.range t), g ≠ 0 ∧
      e i * g ∈ Algebra.adjoin C (Set.range t) := by
    intro i
    obtain ⟨r, hr, s, hs, hrs⟩ := mem_adjoin_iff_div.mp (he i)
    by_cases h0 : s = 0
    · refine ⟨1, one_mem _, one_ne_zero, ?_⟩
      rw [hrs, h0, div_zero, zero_mul]; exact zero_mem _
    · refine ⟨s, hs, h0, ?_⟩
      rw [hrs, div_mul_cancel₀ r h0]; exact hr
  choose g hg hg0 hge using h1
  refine ⟨∏ i, g i, Subalgebra.prod_mem _ fun i _ => hg i,
    Finset.prod_ne_zero_iff.mpr fun i _ => hg0 i, fun i => ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ i), ← mul_assoc]
  exact mul_mem (hge i) (Subalgebra.prod_mem _ fun j _ => hg j)

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.PBasisSpanning.SpanningSet

namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.PBasisSpanning

open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.PBasisSpanning.GeneratorSpan Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.PBasisSpanning.SpanningSet

theorem ringHom_spec (p : ℕ) (C K : Type u) [Field C] [Field K] [Algebra C K] (n : ℕ) (t : Fin n → K)
    (hS : ReductionData p C K n t) (φ : K → K) (hφ : IsComparisonMap p n hS.1.pos t φ) :
    (∀ f g, φ (f + g) = φ f + φ g) ∧ (∀ b f, φ (b ^ p * f) = b * φ f) ∧ φ 1 = 1 := by
  have hp : p.Prime := hS.1
  haveI := Fact.mk hp
  haveI : CharP C p := hS.2.1
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap C K).injective p
  have hspan := span_monomials_eq_top p C K n t hS
  have hφ' : ∀ f a, IsRepresentative p n t f a → φ f = a baseIndex := hφ
  refine ⟨fun f g => ?_, fun b f => ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hspan f
    obtain ⟨b, hb⟩ := hspan g
    rw [hφ' _ _ (representation_add t ha hb), hφ' _ _ ha, hφ' _ _ hb]; rfl
  · obtain ⟨a, ha⟩ := hspan f
    rw [hφ' _ _ (representation_smul_pow_char t ha b), hφ' _ _ ha]
  · have := representation_single t (baseIndex (p := p)) (1 : K)
    rw [monomial_of_index_zero, one_pow, one_mul] at this
    rw [hφ' _ _ this]; simp

theorem mem_span_of_exists_denominator : ExistsSpanningSet := by
  intro p C K _ _ _ n t hS φ hφ x
  have hp : p.Prime := hS.1
  haveI := Fact.mk hp
  haveI : CharP C p := hS.2.1
  haveI : IsAlgClosed C := hS.2.2.1
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap C K).injective p
  set E := adjoin C (Set.range t)
  haveI : FiniteDimensional E K := hS.2.2.2.2.1
  set R := Algebra.adjoin C (Set.range t)
  have hspan := span_monomials_eq_top p C K n t hS
  have hφ' : ∀ f a, IsRepresentative p n t f a → φ f = a baseIndex := hφ
  obtain ⟨hadd, hmul, -⟩ := ringHom_spec p C K n t hS φ hφ
  let bs := Module.finBasis E K
  choose a ha using fun j : Fin (Module.finrank E K) => hspan (bs j)
  obtain ⟨G, hGDenom, hG0, hGe⟩ := exists_denominator t
    (fun q : (Fin (Module.finrank E K) × (Fin n → Fin p) × Fin (Module.finrank E K)) ⊕
      Fin (Module.finrank E K) =>
      Sum.elim (fun r => (bs.repr (a r.1 r.2.1) r.2.2 : K)) (fun l => (bs.repr x l : K)) q)
    (by rintro (r | l) <;> exact SetLike.coe_mem _)
  let y : Fin n ⊕ Fin (Module.finrank E K) ⊕ Unit → K :=
    Sum.elim t (Sum.elim (fun j => bs j) (fun _ => G⁻¹))
  set A := Algebra.adjoin C (Set.range y)
  have hyA : ∀ q, y q ∈ A := fun q => Algebra.subset_adjoin (Set.mem_range_self q)
  have htA : ∀ i, t i ∈ A := fun i => hyA (Sum.inl i)
  have hRA : R ≤ A := Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact htA i)
  have hGinv : G⁻¹ ∈ A := hyA (Sum.inr (Sum.inr ()))
  have hcoord : ∀ z : K, (∀ l, (bs.repr z l : K) * G ∈ R) → z ∈ A := by
    intro z hz
    rw [← bs.sum_repr z]
    refine sum_mem fun l _ => ?_
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply]
    have e : (bs.repr z l : K) = ((bs.repr z l : K) * G) * G⁻¹ := by
      rw [mul_inv_cancel_right₀ hG0]
    rw [e]
    exact mul_mem (mul_mem (hRA (hz l)) hGinv) (hyA (Sum.inr (Sum.inl l)))
  have hxA : x ∈ A := hcoord x fun l => hGe (Sum.inr l)
  have haA : ∀ j I, a j I ∈ A := fun j I => hcoord _ fun l => hGe (Sum.inl (j, I, l))
  set T := spanningSet (p := p) t A htA
  have hLe : R ≤ T := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    have := single_mem_span (p := p) t A (Pi.single i ⟨1, hp.one_lt⟩) (one_mem A)
    rw [monomial_single, one_pow, mul_one] at this
    exact this
  have hAT : A ≤ T := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨q, rfl⟩
    rcases q with i | j | u
    · exact hLe (Algebra.subset_adjoin (Set.mem_range_self i))
    · exact ⟨a j, ha j, haA j⟩
    · show MemSpanningSet t A G⁻¹
      rw [inv_eq_pow hp.pos G]
      exact Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.PBasisSpanning.SpanningSet.smul_pow_char_mem_span t A (T.pow_mem (hLe hGDenom) (p - 1)) hGinv
  have hA : ∀ f ∈ A, φ f ∈ A := by
    intro f hf
    obtain ⟨c, hc, hc'⟩ := hAT hf
    rw [hφ' _ _ hc]; exact hc' _
  exact Filtration.filtration_stable_of_adjoin y hp.two_le φ hadd hmul hA x hxA

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.PBasisSpanning
