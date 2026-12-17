import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.AbhyankarInequality.GaussBoundedPolynomial
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.ImmediateExtensions.DerivationExtension

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]
variable {p : ℕ} [hp : Fact p.Prime] [CharP k p]

def pPowField (p : ℕ) [Fact p.Prime] [Desingularization.PerfectBaseField k] [CharP Ω p] (l : IntermediateField k Ω) :
    IntermediateField k Ω where
  carrier := {x | ∃ c ∈ l, c ^ p = x}
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a * b, l.mul_mem ha hb, mul_pow a b p⟩
  one_mem' := ⟨1, l.one_mem, one_pow p⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a + b, l.add_mem ha hb, add_pow_char a b p⟩
  zero_mem' := ⟨0, l.zero_mem, zero_pow (Fact.out : p.Prime).ne_zero⟩
  algebraMap_mem' r := by
    have : CharP k p := (Algebra.charP_iff k Ω p).2 inferInstance
    obtain ⟨s, hs⟩ := Desingularization.PerfectBaseField.exists_pow_prime_pow_eq k p 1 r
    rw [pow_one] at hs
    exact ⟨algebraMap k Ω s, l.algebraMap_mem s, by rw [← map_pow, hs]⟩
  inv_mem' := by
    rintro _ ⟨a, ha, rfl⟩; exact ⟨a⁻¹, l.inv_mem ha, inv_pow a p⟩

lemma pPowField_le [Desingularization.PerfectBaseField k] [CharP Ω p] (l : IntermediateField k Ω) : pPowField p l ≤ l := by
  rintro _ ⟨c, hc, rfl⟩; exact pow_mem hc p

lemma val_natCast_le_one (w : Valuation Ω ℝ≥0) (n : ℕ) : w (n : Ω) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (Valuation.map_add w _ _).trans (max_le ih (by simp))

lemma mem_adjoin_simple_restrictScalars_of_mem (K : IntermediateField k Ω) (z x : Ω) (hx : x ∈ K) : x ∈ (K⟮z⟯).restrictScalars k :=
  (K⟮z⟯).algebraMap_mem (⟨x, hx⟩ : K)

lemma mem_adjoin_simple_restrictScalars_self (K : IntermediateField k Ω) (z : Ω) : z ∈ (K⟮z⟯).restrictScalars k :=
  mem_adjoin_simple_self K z

lemma adjoin_simple_restrictScalars_le (K l : IntermediateField k Ω) (z : Ω) (hz : z ∉ K) (hzp : z ^ p ∈ K) (hKl : K ≤ l)
    (hzl : z ∈ l) : (K⟮z⟯).restrictScalars k ≤ l := by
  intro x hx
  obtain ⟨P, rfl⟩ := (mem_adjoin_simple_iff_exists_aeval (p := p) K z hz hzp x).1 hx
  rw [aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem (hKl (P.coeff i).2) (pow_mem hzl i)

lemma exists_polynomial_natDegree_lt_aeval_eq (K : IntermediateField k Ω) (z : Ω) (hz : z ∉ K) (hzp : z ^ p ∈ K)
    (s : Ω) (hs : s ∈ (K⟮z⟯).restrictScalars k) :
    ∃ P : K[X], P.natDegree < p ∧ aeval z P = s := by
  obtain ⟨P₀, rfl⟩ := (mem_adjoin_simple_iff_exists_aeval (p := p) K z hz hzp s).1 hs
  have hm : (X ^ p - C (⟨z ^ p, hzp⟩ : K) : K[X]).Monic := monic_X_pow_sub_C _ hp.out.ne_zero
  have hd : (X ^ p - C (⟨z ^ p, hzp⟩ : K) : K[X]).natDegree = p := natDegree_X_pow_sub_C _
  refine ⟨P₀ %ₘ (X ^ p - C (⟨z ^ p, hzp⟩ : K)), ?_, ?_⟩
  · refine lt_of_lt_of_eq (natDegree_modByMonic_lt _ hm (by
      intro h1; have := congrArg natDegree h1; rw [hd, natDegree_one] at this
      exact hp.out.ne_zero this)) hd
  · exact aeval_modByMonic_eq_self_of_root (by simp)

lemma derivation_apply_eq_sum_taylor_coeff (K : IntermediateField k Ω) (z : Ω)
    (D' : Derivation k ((K⟮z⟯).restrictScalars k) Ω) (h : K) (P : K[X]) (n : ℕ)
    (hn : P.natDegree < n) (s : (K⟮z⟯).restrictScalars k) (hs : (s : Ω) = aeval z P) :
    D' s = ∑ j ∈ Finset.range n,
      (((taylor h P).coeff j : Ω) * ((j : Ω) * (z - h) ^ (j - 1) *
          D' ⟨z - h, sub_mem (mem_adjoin_simple_restrictScalars_self K z) (mem_adjoin_simple_restrictScalars_of_mem K z _ h.2)⟩) +
        (z - h) ^ j * D' ⟨((taylor h P).coeff j : Ω), mem_adjoin_simple_restrictScalars_of_mem K z _ ((taylor h P).coeff j).2⟩) := by
  set uL : (K⟮z⟯).restrictScalars k := ⟨z - h, sub_mem (mem_adjoin_simple_restrictScalars_self K z) (mem_adjoin_simple_restrictScalars_of_mem K z _ h.2)⟩ with huL
  have hexp : s = ∑ j ∈ Finset.range n,
      (⟨((taylor h P).coeff j : Ω), mem_adjoin_simple_restrictScalars_of_mem K z _ ((taylor h P).coeff j).2⟩ :
        (K⟮z⟯).restrictScalars k) * uL ^ j := by
    apply Subtype.ext
    rw [hs]
    have e1 : aeval (z - (h : Ω)) (taylor h P) = aeval z P := by
      rw [taylor_apply, aeval_comp]; simp
    rw [← e1, aeval_eq_sum_range' (by rwa [natDegree_taylor])]
    simp [Algebra.smul_def, uL]
  rw [hexp, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow]
  simp only [Algebra.smul_def, huL]
  simp
  ring_nf
  simp

end Desingularization.SemistableReduction.ImmediateExtensions.DerivationExtension
