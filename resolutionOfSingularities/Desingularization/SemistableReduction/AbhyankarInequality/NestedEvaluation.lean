import Desingularization.SemistableReduction.AbhyankarInequality.ValuationResidueField
import Desingularization.SemistableReduction.AbhyankarInequality.AbhyankarInequality
open IntermediateField
open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.ImmediateExtensions.AbhyankarIndependenceBound

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem exists_valuation_sum_eq_of_valuation_injective {ι : Type*} [DecidableEq ι] (S : Finset ι) (hS : S.Nonempty) (T : ι → Ω)
    (hinj : ∀ i ∈ S, ∀ j ∈ S, w (T i) = w (T j) → i = j) :
    ∃ j ∈ S, w (∑ i ∈ S, T i) = w (T j) := by
  obtain ⟨j, hj, hmax⟩ := S.exists_max_image (fun i => w (T i)) hS
  refine ⟨j, hj, w.map_sum_eq_of_lt hj fun i hi => ?_⟩
  rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
  exact lt_of_le_of_ne (hmax i hi.1) fun e => hi.2 (hinj i hi.1 j hj e)

noncomputable def evalNested {R S : ℕ} (x : Fin R → Ω) (W : Fin S → Ω)
    (P : MvPolynomial (Fin R) (MvPolynomial (Fin S) k)) : Ω :=
  eval₂ (aeval W).toRingHom x P

theorem prod_valuation_pow_ne_zero {R : ℕ} {x : Fin R → Ω} (hx : Desingularization.MultiplicativelyIndependentValues w x) (d : Fin R →₀ ℕ) :
    (∏ i, w (x i) ^ d i) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (by simpa using hx.1 i)

theorem exists_valuation_sum_eq_monomial {R : ℕ} {x : Fin R → Ω} (hx : Desingularization.MultiplicativelyIndependentValues w x) (U : Finset (Fin R →₀ ℕ))
    (B : (Fin R →₀ ℕ) → Ω) (hB : ∀ d ∈ U, B d ≠ 0 → w (B d) = 1) (hne : ∃ d ∈ U, B d ≠ 0) :
    ∃ d : Fin R →₀ ℕ, w (∑ e ∈ U, B e * ∏ i, x i ^ e i) = ∏ i, w (x i) ^ d i := by
  classical
  set S := U.filter (fun d => B d ≠ 0)
  have hsum : ∑ d ∈ U, B d * ∏ i, x i ^ d i = ∑ d ∈ S, B d * ∏ i, x i ^ d i := by
    rw [Finset.sum_filter_of_ne]; intro d _ h; exact left_ne_zero_of_mul h
  have hval : ∀ d ∈ S, w (B d * ∏ i, x i ^ d i) = ∏ i, w (x i) ^ d i := by
    intro d hd
    rw [Finset.mem_filter] at hd
    rw [map_mul, hB d hd.1 hd.2, one_mul, map_prod]
    simp only [map_pow]
  obtain ⟨d0, hd0, hS⟩ := hne
  obtain ⟨j, hj, he⟩ := exists_valuation_sum_eq_of_valuation_injective (w := w) S ⟨d0, Finset.mem_filter.2 ⟨hd0, hS⟩⟩
    (fun d => B d * ∏ i, x i ^ d i)
    (fun i hi j hj e => by
      rw [hval i hi, hval j hj] at e; exact AbhyankarIndependence.exponents_eq_of_prod_pow_eq hx e)
  exact ⟨j, by rw [hsum, he, hval j hj]⟩

theorem exists_valuation_evalNested_eq_monomial {R S : ℕ} {x : Fin R → Ω} {W : Fin S → Ω} (hx : Desingularization.MultiplicativelyIndependentValues w x)
    (hW : Desingularization.AlgebraicIndependentResidues k w W) (P : MvPolynomial (Fin R) (MvPolynomial (Fin S) k)) (hP : P ≠ 0) :
    ∃ d : Fin R →₀ ℕ, w (evalNested x W P) = ∏ i, w (x i) ^ d i := by
  unfold evalNested
  rw [MvPolynomial.eval₂_eq']
  refine exists_valuation_sum_eq_monomial hx P.support (fun d => aeval W (P.coeff d)) ?_ ?_
  · intro d hd _; exact hW _ (MvPolynomial.mem_support_iff.1 hd)
  · obtain ⟨d, hd⟩ := MvPolynomial.support_nonempty.2 hP
    refine ⟨d, hd, fun h => ?_⟩
    have := hW _ (MvPolynomial.mem_support_iff.1 hd)
    rw [h, map_zero] at this; exact zero_ne_one this

theorem eq_zero_of_sum_evalNested_mul_of_values_distinct {R S : ℕ} {x : Fin R → Ω} {W : Fin S → Ω} (hx : Desingularization.MultiplicativelyIndependentValues w x)
    (hW : Desingularization.AlgebraicIndependentResidues k w W) {m : ℕ} (a : Fin m → Ω) (ha : ∀ i, a i ≠ 0)
    (hc : ∀ i j (d d' : Fin R →₀ ℕ),
      w (a i) * ∏ l, w (x l) ^ d l = w (a j) * ∏ l, w (x l) ^ d' l → i = j)
    (P : Fin m → MvPolynomial (Fin R) (MvPolynomial (Fin S) k))
    (h : ∑ i, evalNested x W (P i) * a i = 0) : ∀ i, P i = 0 := by
  classical
  by_contra hne
  push Not at hne
  obtain ⟨i0, hi0⟩ := hne
  set S' := Finset.univ.filter (fun i => P i ≠ 0)
  have hsum : ∑ i, evalNested x W (P i) * a i = ∑ i ∈ S', evalNested x W (P i) * a i := by
    rw [Finset.sum_filter_of_ne]; intro i _ hi e; apply hi; rw [e]; simp [evalNested]
  have hd : ∀ i ∈ S', ∃ d : Fin R →₀ ℕ, w (evalNested x W (P i)) = ∏ l, w (x l) ^ d l :=
    fun i hi => exists_valuation_evalNested_eq_monomial hx hW _ (Finset.mem_filter.1 hi).2
  choose! d hd using hd
  obtain ⟨j, hj, he⟩ := exists_valuation_sum_eq_of_valuation_injective (w := w) S' ⟨i0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi0⟩⟩
    (fun i => evalNested x W (P i) * a i)
    (fun i hi j hj e => by
      simp only [map_mul] at e
      rw [hd i hi, hd j hj, mul_comm, mul_comm _ (w (a j))] at e
      exact hc i j _ _ e)
  rw [← hsum, h, map_zero, map_mul, hd j hj] at he
  exact mul_ne_zero (prod_valuation_pow_ne_zero hx _) (by simpa using ha j) he.symm

theorem evalNested_eq_sum {R S : ℕ} (x : Fin R → Ω) (W : Fin S → Ω)
    (P : MvPolynomial (Fin R) (MvPolynomial (Fin S) k)) (U : Finset (Fin R →₀ ℕ))
    (hU : P.support ⊆ U) : evalNested x W P = ∑ d ∈ U, aeval W (P.coeff d) * ∏ i, x i ^ d i := by
  unfold evalNested
  rw [MvPolynomial.eval₂_eq']
  refine Finset.sum_subset hU fun d _ hd => ?_
  rw [MvPolynomial.notMem_support_iff.1 hd]; simp

theorem eq_zero_of_sum_evalNested_mul_of_residues_indep {R S : ℕ} {x : Fin R → Ω} {W : Fin S → Ω} (hx : Desingularization.MultiplicativelyIndependentValues w x)
    {m : ℕ} (a : Fin m → Ω)
    (hR : ∀ Q : Fin m → MvPolynomial (Fin S) k, (∃ i, Q i ≠ 0) →
      w (∑ i, aeval W (Q i) * a i) = 1)
    (P : Fin m → MvPolynomial (Fin R) (MvPolynomial (Fin S) k))
    (h : ∑ i, evalNested x W (P i) * a i = 0) : ∀ i, P i = 0 := by
  classical
  by_contra hne
  push Not at hne
  obtain ⟨i0, hi0⟩ := hne
  set U := Finset.univ.biUnion (fun i => (P i).support)
  have hU : ∀ i, (P i).support ⊆ U := fun i d hd =>
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hd⟩
  have hsum : ∑ i, evalNested x W (P i) * a i =
      ∑ d ∈ U, (∑ i, aeval W ((P i).coeff d) * a i) * ∏ l, x l ^ d l := by
    simp_rw [evalNested_eq_sum x W _ U (hU _), Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun i _ => by ring
  have hB : ∀ d ∈ U, (∑ i, aeval W ((P i).coeff d) * a i) ≠ 0 →
      w (∑ i, aeval W ((P i).coeff d) * a i) = 1 := by
    intro d _ hne
    apply hR
    by_contra hall
    push Not at hall
    apply hne
    simp [hall]
  obtain ⟨d0, hd0⟩ := MvPolynomial.support_nonempty.2 hi0
  obtain ⟨d, hdv⟩ := exists_valuation_sum_eq_monomial hx U (fun d => ∑ i, aeval W ((P i).coeff d) * a i) hB
    ⟨d0, hU i0 hd0, fun e => by
      have := hR (fun i => (P i).coeff d0) ⟨i0, MvPolynomial.mem_support_iff.1 hd0⟩
      rw [e, map_zero] at this; exact zero_ne_one this⟩
  rw [← hsum, h, map_zero] at hdv
  exact prod_valuation_pow_ne_zero hx _ hdv.symm

theorem exists_evalNested_of_mem_adjoin {R S : ℕ} (x : Fin R → Ω) (W : Fin S → Ω) {c : Ω}
    (hc : c ∈ Algebra.adjoin k (Set.range (Sum.elim x W))) :
    ∃ P : MvPolynomial (Fin R) (MvPolynomial (Fin S) k), c = evalNested x W P := by
  rw [Algebra.adjoin_range_eq_range_aeval] at hc
  obtain ⟨Q, rfl⟩ := hc
  exact ⟨_, AbhyankarIndependence.aeval_sumElim_eq_eval₂ x W Q⟩

theorem exists_eq_div_of_mem_adjoin {S : Set Ω} {b : Ω} (hb : b ∈ IntermediateField.adjoin k S) :
    ∃ r ∈ Algebra.adjoin k S, ∃ s ∈ Algebra.adjoin k S, s ≠ 0 ∧ b = r / s := by
  obtain ⟨r, hr, s, hs, rfl⟩ := mem_adjoin_iff_div.1 hb
  by_cases h : s = 0
  · exact ⟨0, Subalgebra.zero_mem _, 1, Subalgebra.one_mem _, one_ne_zero, by simp [h]⟩
  · exact ⟨r, hr, s, hs, h, rfl⟩

theorem eq_zero_of_sum_mul_eq_zero_of_mem_intermediateFieldAdjoin {S : Set Ω} {m : ℕ} (a : Fin m → Ω)
    (H : ∀ c : Fin m → Ω, (∀ i, c i ∈ Algebra.adjoin k S) → ∑ i, c i * a i = 0 → ∀ i, c i = 0)
    (b : Fin m → Ω) (hb : ∀ i, b i ∈ IntermediateField.adjoin k S) (h : ∑ i, b i * a i = 0) :
    ∀ i, b i = 0 := by
  classical
  choose r hr s hs hs0 hbe using fun i => exists_eq_div_of_mem_adjoin (hb i)
  set t := ∏ j, s j
  have ht : t ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hs0 j
  have hct : ∀ i, b i * t = r i * ∏ j ∈ Finset.univ.erase i, s j := by
    intro i
    rw [show t = ∏ j, s j from rfl, ← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ i), hbe i]
    field_simp [hs0 i]
  have H' := H (fun i => b i * t) (fun i => by
      rw [hct i]; exact Subalgebra.mul_mem _ (hr i) (Subalgebra.prod_mem _ fun j _ => hs j))
    (by
      have : ∑ i, b i * t * a i = t * ∑ i, b i * a i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, h, mul_zero])
  intro i
  exact (mul_eq_zero.1 (H' i)).resolve_right ht

theorem le_finrank_of_linearIndependent {K₀ : IntermediateField k Ω} (K₁ : IntermediateField K₀ Ω)
    [FiniteDimensional K₀ K₁] {m : ℕ} (a : Fin m → Ω) (haK : ∀ i, a i ∈ K₁)
    (hind : ∀ b : Fin m → Ω, (∀ i, b i ∈ K₀) → ∑ i, b i * a i = 0 → ∀ i, b i = 0) :
    m ≤ Module.finrank K₀ K₁ := by
  let a' : Fin m → K₁ := fun i => ⟨a i, haK i⟩
  have hli : LinearIndependent K₀ a' := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h1 : ∑ i, (g i : Ω) * a i = 0 := by
      have := congrArg (fun z : K₁ => (z : Ω)) hg
      simpa [a', Algebra.smul_def] using this
    exact Subtype.ext (hind (fun i => g i) (fun i => (g i).2) h1 i)
  simpa using hli.fintype_card_le_finrank

end Desingularization.SemistableReduction.ImmediateExtensions.AbhyankarIndependenceBound
