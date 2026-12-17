import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CohenStructureHypotheses
open Polynomial

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.CohenStructureTheorem

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

variable {p : ℕ} [hp : Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]

abbrev pthPowerSubfield (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] : Subfield κ := (frobenius κ p).fieldRange

abbrev pBasisMonomial (p : ℕ) {e : ℕ} (s : Fin e → κ) : (Fin e → Fin p) → κ := fun α => ∏ i, s i ^ (α i : ℕ)

theorem finiteDimensional_of_isFrobeniusFinite (h : IsFrobeniusFinite p κ) : FiniteDimensional (pthPowerSubfield p κ) κ := by
  have hc : frobenius κ p = (pthPowerSubfield p κ).subtype.comp (frobenius κ p).rangeRestrictField := by
    ext; rfl
  have h2 : ((pthPowerSubfield p κ).subtype).Finite :=
    RingHom.Finite.of_comp_finite (f := (frobenius κ p).rangeRestrictField) (hc ▸ h)
  exact h2

theorem pow_mem_pthPowerSubfield (x : κ) : x ^ p ∈ pthPowerSubfield p κ :=
  RingHom.mem_fieldRange.2 ⟨x, by rw [frobenius_def]⟩

theorem prod_pow_mem_span_pBasisMonomial {e : ℕ} (s : Fin e → κ) (n : Fin e → ℕ) :
    ∏ i, s i ^ n i ∈ Submodule.span (pthPowerSubfield p κ) (Set.range (pBasisMonomial p s)) := by
  have h : ∏ i, s i ^ n i =
      (∏ i, s i ^ (n i / p)) ^ p * pBasisMonomial p s (fun i => ⟨n i % p, Nat.mod_lt _ hp.out.pos⟩) := by
    simp only [pBasisMonomial, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← pow_mul, ← pow_add]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Nat.div_add_mod']
  rw [h]
  have := Submodule.smul_mem (Submodule.span (pthPowerSubfield p κ) (Set.range (pBasisMonomial p s)))
    (⟨_, pow_mem_pthPowerSubfield (∏ i, s i ^ (n i / p))⟩ : pthPowerSubfield p κ)
    (Submodule.subset_span ⟨(fun i => ⟨n i % p, Nat.mod_lt _ hp.out.pos⟩ : Fin e → Fin p), rfl⟩)
  rwa [Subfield.smul_def] at this

theorem span_pBasisMonomial_eq_top [FiniteDimensional (pthPowerSubfield p κ) κ] {e : ℕ} (s : Fin e → κ)
    (hs : IntermediateField.adjoin (pthPowerSubfield p κ) (Set.range s) = ⊤) :
    Submodule.span (pthPowerSubfield p κ) (Set.range (pBasisMonomial p s)) = ⊤ := by
  set M := Submodule.span (pthPowerSubfield p κ) (Set.range (pBasisMonomial p s))
  have hmul : ∀ x y, x ∈ M → y ∈ M → x * y ∈ M := by
    intro x y hx hy
    have hxy : x * y ∈ M * M := Submodule.mul_mem_mul hx hy
    rw [Submodule.span_mul_span] at hxy
    refine Submodule.span_le.2 ?_ hxy
    rintro _ ⟨_, ⟨α, rfl⟩, _, ⟨β, rfl⟩, rfl⟩
    have := prod_pow_mem_span_pBasisMonomial s (fun i => (α i : ℕ) + β i)
    simpa [pBasisMonomial, pow_add, Finset.prod_mul_distrib] using this
  have h1 : (1 : κ) ∈ M := by simpa using prod_pow_mem_span_pBasisMonomial s 0
  have hle : Algebra.adjoin (pthPowerSubfield p κ) (Set.range s) ≤ M.toSubalgebra h1 hmul := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    have h := prod_pow_mem_span_pBasisMonomial s (fun j => if j = i then 1 else 0)
    have he : ∏ j, s j ^ (if j = i then 1 else 0) = s i := by
      rw [Finset.prod_eq_single i (fun b _ hb => by simp [hb]) (by simp)]; simp
    rw [he] at h
    exact h
  rw [← IntermediateField.adjoin_toSubalgebra, hs] at hle
  refine eq_top_iff.2 fun x _ => ?_
  exact hle (show x ∈ (⊤ : IntermediateField (pthPowerSubfield p κ) κ).toSubalgebra from trivial)

theorem natDegree_minpoly_eq_of_pow_mem (L : Subfield κ) (x : κ) (hxL : x ^ p ∈ L) (hx : x ∉ L) :
    (minpoly L x).natDegree = p := by
  have hirr : Irreducible (X ^ p - C (⟨x ^ p, hxL⟩ : L)) := by
    refine X_pow_sub_C_irreducible_of_prime hp.out fun b hb => hx ?_
    have h1 : (b : κ) ^ p = x ^ p := congrArg Subtype.val hb
    have h2 : (b : κ) = x := frobenius_inj κ p (by rw [frobenius_def, frobenius_def, h1])
    rw [← h2]; exact b.2
  have hmin := minpoly.eq_of_irreducible_of_monic hirr (x := x)
    (by rw [map_sub, map_pow, aeval_X, aeval_C]; exact sub_eq_zero.2 rfl)
    (monic_X_pow_sub_C _ hp.out.ne_zero)
  rw [← hmin, natDegree_X_pow_sub_C]

theorem linearIndependent_pBasisMonomial_cons {e : ℕ} (s : Fin e → κ) (hs : LinearIndependent (pthPowerSubfield p κ) (pBasisMonomial p s)) (x : κ)
    (hx : x ∉ IntermediateField.adjoin (pthPowerSubfield p κ) (Set.range s)) :
    LinearIndependent (pthPowerSubfield p κ) (pBasisMonomial p (Fin.cons x s : Fin (e + 1) → κ)) := by
  set L := (IntermediateField.adjoin (pthPowerSubfield p κ) (Set.range s)).toSubfield with hL
  have hxpL : x ^ p ∈ L := by
    have := (IntermediateField.adjoin (pthPowerSubfield p κ) (Set.range s)).algebraMap_mem
      (⟨x ^ p, pow_mem_pthPowerSubfield (p := p) x⟩ : ↥(pthPowerSubfield p κ))
    exact this
  have hdeg := natDegree_minpoly_eq_of_pow_mem L x hxpL hx
  have hli := linearIndependent_pow (K := L) x
  rw [hdeg] at hli
  have hmonoL : ∀ β, pBasisMonomial p s β ∈ L := fun β => prod_mem fun i _ =>
    pow_mem (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)) _
  rw [Fintype.linearIndependent_iff] at hs hli ⊢
  intro g hg
  have hv : ∀ j : Fin p, (∑ β, (g (Fin.cons j β) : κ) * pBasisMonomial p s β) ∈ L := fun j =>
    sum_mem fun β _ => mul_mem ((IntermediateField.adjoin (pthPowerSubfield p κ) (Set.range s)).algebraMap_mem _)
      (hmonoL β)
  have hsum : ∑ j : Fin p, (⟨_, hv j⟩ : L) • x ^ (j : ℕ) = 0 := by
    rw [← hg]
    simp only [Subfield.smul_def, smul_eq_mul]
    rw [← Fintype.sum_equiv (Fin.consEquiv fun _ => Fin p)
      (fun q => (g (Fin.cons q.1 q.2) : κ) * pBasisMonomial p (Fin.cons x s : Fin (e + 1) → κ) (Fin.cons q.1 q.2))
      _ (fun q => rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [pBasisMonomial, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    ring
  have hzero := hli _ hsum
  intro α
  have hj := congrArg Subtype.val (hzero (α 0))
  have hk := hs (fun β => g (Fin.cons (α 0) β)) (by
    simpa [Subfield.smul_def] using hj) (Fin.tail α)
  simpa [Fin.cons_self_tail] using hk

theorem existsFinitePBasis : ExistsFinitePBasis.{u} := by
  intro p _ κ _ _ hF
  have hfd := finiteDimensional_of_isFrobeniusFinite hF
  classical
  set n := Module.finrank (pthPowerSubfield p κ) κ
  let P : ℕ → Prop := fun e => ∃ s : Fin e → κ, LinearIndependent (pthPowerSubfield p κ) (pBasisMonomial p s)
  have hbound : ∀ e, P e → e ≤ n := by
    rintro e ⟨s, hs⟩
    have h1 := hs.fintype_card_le_finrank
    simp only [Fintype.card_fun, Fintype.card_fin] at h1
    exact (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le.trans h1
  have hP0 : P 0 := ⟨Fin.elim0, linearIndependent_unique_iff.2 (by simp [pBasisMonomial])⟩
  obtain ⟨s, hs⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le n) hP0
  have hadj : IntermediateField.adjoin (pthPowerSubfield p κ) (Set.range s) = ⊤ := by
    by_contra hne
    obtain ⟨x, hx⟩ : ∃ x, x ∉ IntermediateField.adjoin (pthPowerSubfield p κ) (Set.range s) := by
      by_contra h
      push Not at h
      exact hne (eq_top_iff.2 fun x _ => h x)
    have hP : P (Nat.findGreatest P n + 1) := ⟨_, linearIndependent_pBasisMonomial_cons s hs x hx⟩
    have := Nat.le_findGreatest (hbound _ hP) hP
    omega
  exact ⟨_, s, hs, span_pBasisMonomial_eq_top s hadj⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.CohenStructureTheorem
