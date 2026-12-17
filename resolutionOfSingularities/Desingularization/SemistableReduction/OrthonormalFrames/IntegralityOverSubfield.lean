import Desingularization.SemistableReduction.OrthonormalFrames.ClosureTateSubring
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.TateDecomposition
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AnalyticFrames.LiftCoefficientApproximation Desingularization.SemistableReduction.AffinoidFrames

open Polynomial

section
variable {E : Type u} [Field E] {A : Subring E}

lemma isIntegral_of_subset_span {Kc : Subfield E} {d : ℕ} (e : Fin d → E)
    (hspanKc : ∀ y ∈ A, y ∈ Submodule.span Kc (Set.range e)) {a : E} (ha : a ∈ A) : IsIntegral Kc a := by
  classical
  by_contra hni
  have hli : LinearIndependent Kc (fun i : Fin (d + 1) => a ^ (i : ℕ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    by_contra hgi
    apply hni
    let Q : Kc[X] := ∑ i : Fin (d + 1), monomial (i : ℕ) (g i)
    have hQc : Q.coeff i = g i := by
      simp only [Q, finsetSum_coeff]
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb
        rw [Polynomial.coeff_monomial_apply, if_neg]
        exact fun h => hb (Fin.ext h)
      · simp
    have hQ0 : Q ≠ 0 := by
      intro h
      rw [h, Polynomial.coeff_zero] at hQc
      exact hgi hQc.symm
    have hQa : aeval a Q = 0 := by
      simp only [Q, map_sum, aeval_monomial]
      rw [← hg]
      exact Finset.sum_congr rfl fun j _ => by rw [Algebra.smul_def]
    exact IsAlgebraic.isIntegral ⟨Q, hQ0, hQa⟩
  have h1 := linearIndependent_le_span' _ hli (Set.range e)
    (by rintro _ ⟨i, rfl⟩; exact hspanKc _ (A.pow_mem ha _))
  rw [Cardinal.mk_fin] at h1
  norm_cast at h1
  have h2 : Fintype.card (Set.range e) ≤ d := (Fintype.card_range_le e).trans (by simp)
  omega

lemma isIntegral_of_minpoly_coeff_mem {L0 Kc : Subfield E} {a : E} (hint : IsIntegral Kc a)
    (hmin : ∀ i, ((minpoly Kc a).coeff i : E) ∈ L0) : IsIntegral L0 a := by
  classical
  set D := (minpoly Kc a).natDegree
  let P : L0[X] := ∑ i ∈ Finset.range (D + 1), monomial i (⟨((minpoly Kc a).coeff i : E), hmin i⟩ : L0)
  have hPc : P.coeff D = ⟨((minpoly Kc a).coeff D : E), hmin D⟩ := by
    simp only [P, finsetSum_coeff]
    rw [Finset.sum_eq_single D]
    · simp
    · intro b _ hb
      rw [Polynomial.coeff_monomial_apply, if_neg hb]
    · intro h
      exact absurd (Finset.mem_range.2 (Nat.lt_succ_self D)) h
  have hP0 : P ≠ 0 := by
    intro h
    rw [h, Polynomial.coeff_zero] at hPc
    have h3 := congrArg Subtype.val hPc
    simp only [ZeroMemClass.coe_zero] at h3
    rw [(minpoly.monic hint).coeff_natDegree] at h3
    simp at h3
  have hPa : aeval a P = 0 := by
    have h1 := aeval_eq_sum_range (R := Kc) (p := minpoly Kc a) a
    rw [minpoly.aeval] at h1
    simp only [P, map_sum, aeval_monomial]
    rw [h1]
    exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def]; rfl
  exact IsAlgebraic.isIntegral ⟨P, hP0, hPa⟩

variable {p : ℕ} [hp : Fact p.Prime] [CharP E p] {L0 Kc : Subfield E}

lemma linearIndependentOverSubfield_of_frobeniusSpan {ι : Type*} [Fintype ι] (M : ι → E) (hLK : L0 ≤ Kc)
    (hspan : ∀ l ∈ L0, ∃ c : ι → E, (∀ α, c α ∈ L0) ∧ l = ∑ α, M α * c α ^ p)
    (hind : ∀ κ : ι → E, (∀ α, κ α ∈ Kc) → ∑ α, M α * κ α ^ p = 0 → ∀ α, κ α = 0)
    (hmin : ∀ a ∈ A, ∀ i, ((minpoly Kc a).coeff i : E) ∈ L0)
    (hint : ∀ a ∈ A, IsIntegral L0 a)
    (hclear : ∀ l ∈ L0, ∃ g, g ∈ L0 ∧ g ∈ A ∧ g ≠ 0 ∧ g * l ∈ A)
    {r : ℕ} (f : Fin r → E) (hf : ∀ i, f i ∈ A) (hL : LinearIndependentOverSubfield L0 f) : LinearIndependentOverSubfield Kc f := by
  classical
  choose N hN using fun i => exists_isSeparable_pow_pow (p := p) (hint _ (hf i))
  exact linearIndependentOverSubfield_of_adjoin_separable_pow M hLK hspan hind hmin hint hclear (Finset.univ.sup N) f hf
    (fun i => isSeparable_pow_pow_of_le (hN i) (Finset.le_sup (Finset.mem_univ i))) f
    (fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩) hL

lemma exists_coords_mem_subfield_of_mem (hLK : L0 ≤ Kc)
    (hclaim : ∀ {r : ℕ} (f : Fin r → E), (∀ i, f i ∈ A) → LinearIndependentOverSubfield L0 f → LinearIndependentOverSubfield Kc f)
    {d : ℕ} (e : Fin d → E) (heA : ∀ i, e i ∈ A) (heK : LinearIndependentOverSubfield Kc e)
    (hspanKc : ∀ y ∈ A, y ∈ Submodule.span Kc (Set.range e)) {y : E} (hy : y ∈ A) :
    ∃ l : Fin d → E, (∀ i, l i ∈ L0) ∧ y = ∑ i, l i * e i := by
  classical
  by_contra hno
  set F : Fin (d + 1) → E := Fin.cons y e
  have hFA : ∀ i, F i ∈ A := fun i => Fin.cases hy heA i
  have heL : LinearIndependentOverSubfield L0 e := fun c hc hs => heK c (fun i => hLK (hc i)) hs
  have hFL : LinearIndependentOverSubfield L0 F := by
    intro a ha hs
    rw [Fin.sum_univ_succ] at hs
    simp only [F, Fin.cons_zero, Fin.cons_succ] at hs
    have h0 : a 0 = 0 := by
      by_contra h0
      apply hno
      refine ⟨fun (i : Fin d) => -(a i.succ) / a 0,
        fun (i : Fin d) => L0.div_mem (L0.neg_mem (ha _)) (ha 0), ?_⟩
      have hy' : a 0 * y = -∑ i : Fin d, a i.succ * e i := eq_neg_of_add_eq_zero_left hs
      calc y = (a 0 * y) / a 0 := by field_simp
        _ = (-∑ i : Fin d, a i.succ * e i) / a 0 := by rw [hy']
        _ = ∑ i : Fin d, -(a i.succ) / a 0 * e i := by
          rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
    have hrest : ∀ i : Fin d, a i.succ = 0 := by
      rw [h0, zero_mul, zero_add] at hs
      exact heL (fun (i : Fin d) => a i.succ) (fun i => ha _) hs
    intro i
    exact Fin.cases h0 hrest i
  have hFK := hclaim F hFA hFL
  obtain ⟨k, hk⟩ := (Submodule.mem_span_range_iff_exists_fun Kc).1 (hspanKc y hy)
  have := hFK (Fin.cons (-1) (fun (i : Fin d) => (k i : E))) (fun (i : Fin (d + 1)) =>
    Fin.cases (by simpa using Kc.neg_mem Kc.one_mem) (fun (i : Fin d) => by simpa using (k i).2) i) ?_ 0
  · simp at this
  · rw [Fin.sum_univ_succ]
    simp only [F, Fin.cons_zero, Fin.cons_succ]
    rw [← hk]
    simp [Subfield.smul_def]

end

end Desingularization.SemistableReduction.AffinoidFrames.TateDecomposition
