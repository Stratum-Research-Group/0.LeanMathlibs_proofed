import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GradedPieceSupremum
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

namespace TorsorBlowupDescent
section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [FaithfulSMul k K']
  [Algebra K K'] [IsScalarTower k K K']

theorem exists_eq_algebraMap_of_weight_zero_of_sum_mul_eq {j : ℕ} (G : TorusGrading k K j) (G' : TorusGrading k K' (j + 1)) {T : K'}
    (hK : ∀ l f, f ∈ G.pc l → algebraMap K K' f ∈ G'.pc (Fin.snoc l 0))
    (hT : T ∈ G'.pc (Fin.snoc 0 1)) (hT0 : T ≠ 0)
    {ly : Fin (j + 1) → ℤ} {y : K'} (hy : y ∈ G'.pc ly) (hly : ly (Fin.last j) = 0)
    (N : ℕ) (A B : ℕ → K) (hA : ∀ i, A i ∈ ⨆ l, G.pc l) (hB : ∀ i, B i ∈ ⨆ l, G.pc l)
    (hA0 : ∃ i < N, A i ≠ 0)
    (h : ∑ i ∈ Finset.range N, algebraMap K K' (A i) * T ^ i * y =
      ∑ i ∈ Finset.range N, algebraMap K K' (B i) * T ^ i) :
    ∃ c : K, y = algebraMap K K' c := by
  classical
  choose sA cA hcA hsA using fun i => exists_finset_sum_eq_of_mem_iSup_piece G (hA i)
  choose sB cB hcB hsB using fun i => exists_finset_sum_eq_of_mem_iSup_piece G (hB i)
  let U := (Finset.range N).biUnion (fun i => sA i ∪ sB i)
  let a : ℕ → (Fin j → ℤ) → K := fun i l => if l ∈ sA i then cA i l else 0
  let b : ℕ → (Fin j → ℤ) → K := fun i l => if l ∈ sB i then cB i l else 0
  have ha : ∀ i l, a i l ∈ G.pc l := fun i l => by
    by_cases h : l ∈ sA i
    · simp only [a, h, if_true]; exact hcA i l
    · simp only [a, h, if_false]; exact zero_mem _
  have hb : ∀ i l, b i l ∈ G.pc l := fun i l => by
    by_cases h : l ∈ sB i
    · simp only [b, h, if_true]; exact hcB i l
    · simp only [b, h, if_false]; exact zero_mem _
  have hAU : ∀ i ∈ Finset.range N, A i = ∑ l ∈ U, a i l := by
    intro i hi
    simp only [a]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2, hsA i]
    intro l hl; exact Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_union_left _ hl⟩
  have hBU : ∀ i ∈ Finset.range N, B i = ∑ l ∈ U, b i l := by
    intro i hi
    simp only [b]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2, hsB i]
    intro l hl; exact Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_union_right _ hl⟩
  let P := Finset.range N ×ˢ U
  let gt : ℕ × (Fin j → ℤ) → K' := fun p => algebraMap K K' (a p.1 p.2) * T ^ p.1 * y
  let ft : ℕ × (Fin j → ℤ) → K' := fun p => algebraMap K K' (b p.1 p.2) * T ^ p.1
  let wf : ℕ × (Fin j → ℤ) → Fin (j + 1) → ℤ := fun p =>
    (Fin.snoc p.2 0 : Fin (j + 1) → ℤ) + p.1 • (Fin.snoc 0 1 : Fin (j + 1) → ℤ)
  let wg : ℕ × (Fin j → ℤ) → Fin (j + 1) → ℤ := fun p => wf p + ly
  have hgt : ∀ p, gt p ∈ G'.pc (wg p) := fun p =>
    G'.mul _ _ _ _ (G'.mul _ _ _ _ (hK _ _ (ha _ _)) (pow_mem_piece G' hT _)) hy
  have hft : ∀ p, ft p ∈ G'.pc (wf p) := fun p => G'.mul _ _ _ _ (hK _ _ (hb _ _)) (pow_mem_piece G' hT _)
  have hsum : ∑ p ∈ P, gt p - ∑ p ∈ P, ft p = 0 := by
    rw [sub_eq_zero, Finset.sum_product, Finset.sum_product]
    have e1 : ∀ i ∈ Finset.range N, ∑ l ∈ U, gt (i, l) = algebraMap K K' (A i) * T ^ i * y := by
      intro i hi; simp only [gt]; rw [← Finset.sum_mul, ← Finset.sum_mul, ← map_sum, ← hAU i hi]
    have e2 : ∀ i ∈ Finset.range N, ∑ l ∈ U, ft (i, l) = algebraMap K K' (B i) * T ^ i := by
      intro i hi; simp only [ft]; rw [← Finset.sum_mul, ← map_sum, ← hBU i hi]
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]; exact h
  obtain ⟨i0, hi0, hA0'⟩ := hA0
  obtain ⟨l0, hl0U, hl0⟩ : ∃ l ∈ U, a i0 l ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hA0' (by rw [hAU i0 (Finset.mem_range.2 hi0)]; exact Finset.sum_eq_zero hc)
  have hp0 : (i0, l0) ∈ P := Finset.mem_product.2 ⟨Finset.mem_range.2 hi0, hl0U⟩
  have wlast : ∀ p, wf p (Fin.last j) = p.1 := by intro p; simp [wf, Fin.snoc_last]
  have wcast : ∀ p m, wf p (Fin.castSucc m) = p.2 m := by intro p m; simp [wf, Fin.snoc_castSucc]
  have winj : ∀ p q, wg p = wg q → p = q := by
    intro p q e
    have e1 := congrFun e (Fin.last j)
    simp only [wg, Pi.add_apply, wlast] at e1
    have e1' : p.1 = q.1 := by exact_mod_cast add_right_cancel e1
    have e2 : p.2 = q.2 := funext fun m => by
      have := congrFun e (Fin.castSucc m)
      simp only [wg, Pi.add_apply, wcast] at this
      linarith
    exact Prod.ext e1' e2
  have split : ∀ (t : ℕ × (Fin j → ℤ) → K') (w : ℕ × (Fin j → ℤ) → Fin (j + 1) → ℤ),
      (∀ p, t p ∈ G'.pc (w p)) →
      (∑ p ∈ P.filter (fun p => w p = wg (i0, l0)), t p ∈ G'.pc (wg (i0, l0))) ∧
      (∑ p ∈ P.filter (fun p => ¬ w p = wg (i0, l0)), t p ∈ ⨆ (e) (_ : e ≠ wg (i0, l0)), G'.pc e) := by
    intro t w ht
    refine ⟨Submodule.sum_mem _ fun p hp => (Finset.mem_filter.1 hp).2 ▸ ht p,
      Submodule.sum_mem _ fun p hp => ?_⟩
    exact Submodule.mem_iSup_of_mem (w p) (Submodule.mem_iSup_of_mem (Finset.mem_filter.1 hp).2 (ht p))
  obtain ⟨g1, g2⟩ := split gt wg hgt
  obtain ⟨f1, f2⟩ := split ft wf hft
  have hE : (∑ p ∈ P.filter (fun p => wg p = wg (i0, l0)), gt p -
      ∑ p ∈ P.filter (fun p => wf p = wg (i0, l0)), ft p) +
      (∑ p ∈ P.filter (fun p => ¬ wg p = wg (i0, l0)), gt p -
      ∑ p ∈ P.filter (fun p => ¬ wf p = wg (i0, l0)), ft p) = 0 := by
    rw [← hsum, ← Finset.sum_filter_add_sum_filter_not P (fun p => wg p = wg (i0, l0)) gt,
      ← Finset.sum_filter_add_sum_filter_not P (fun p => wf p = wg (i0, l0)) ft]
    ring
  have hE1 := eq_zero_of_add_eq_zero_of_iSupIndep G'.indep _ (sub_mem g1 f1) (sub_mem g2 f2) hE
  have hg : P.filter (fun p => wg p = wg (i0, l0)) = {(i0, l0)} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨_, e⟩; exact winj _ _ e
    · rintro rfl; exact ⟨hp0, rfl⟩
  rw [hg, Finset.sum_singleton] at hE1
  have hf : ∑ p ∈ P.filter (fun p => wf p = wg (i0, l0)), ft p =
      algebraMap K K' (∑ p ∈ P.filter (fun p => wf p = wg (i0, l0)), b p.1 p.2) * T ^ i0 := by
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have e := congrFun (Finset.mem_filter.1 hp).2 (Fin.last j)
    simp only [wg, Pi.add_apply, wlast, hly, add_zero] at e
    have : p.1 = i0 := by exact_mod_cast e
    simp only [ft, this]
  rw [hf] at hE1
  refine ⟨(∑ p ∈ P.filter (fun p => wf p = wg (i0, l0)), b p.1 p.2) / a i0 l0, ?_⟩
  have ha' : algebraMap K K' (a i0 l0) ≠ 0 := (map_ne_zero _).2 hl0
  simp only [gt] at hE1
  rw [map_div₀, eq_div_iff ha']
  have h3 : (y * algebraMap K K' (a i0 l0) -
      algebraMap K K' (∑ p ∈ P.filter (fun p => wf p = wg (i0, l0)), b p.1 p.2)) * T ^ i0 = 0 := by
    linear_combination hE1
  exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right (pow_ne_zero _ hT0))
end
end TorsorBlowupDescent

theorem torsorWeightZeroMemRange (k : Type u) [CommRing k] : TorsorWeightZeroMemRange k := by
  classical
  intro K K' _ _ _ _ _ _ _ _ j F W V' Nn Dd r T F' Jp H l y hy hl
  obtain ⟨hTr, hadj, -, -, -, hK, hTw, -⟩ := H.2.2.2.2.2.2.1
  have hT0 : T ≠ 0 := fun h => hTr (h ▸ isAlgebraic_zero)
  have hmem : y ∈ IntermediateField.adjoin K {T} := by rw [hadj]; trivial
  obtain ⟨p, q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K _).1 hmem
  by_cases hq : Polynomial.aeval T q = 0
  · exact ⟨0, by rw [hq, div_zero, map_zero]⟩
  have hq0 : q ≠ 0 := fun h => hq (by rw [h, map_zero])
  obtain ⟨d, hd, hd0, hds⟩ := TorsorBlowupDescent.exists_ne_zero_forall_mul_mem_iSup_piece F.G
    ((Finset.range (max p.natDegree q.natDegree + 1)).image p.coeff ∪
      (Finset.range (max p.natDegree q.natDegree + 1)).image q.coeff)
  have hcoef : ∀ (s : Polynomial K), (s = p ∨ s = q) → ∀ i, d * s.coeff i ∈ ⨆ l, F.G.pc l := by
    intro s hs i
    by_cases hi : i < max p.natDegree q.natDegree + 1
    · refine hds _ (Finset.mem_union.2 ?_)
      rcases hs with rfl | rfl
      · exact Or.inl (Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, rfl⟩)
      · exact Or.inr (Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, rfl⟩)
    · have : s.natDegree < i := by rcases hs with rfl | rfl <;> omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt this, mul_zero]; exact zero_mem _
  refine TorsorBlowupDescent.exists_eq_algebraMap_of_weight_zero_of_sum_mul_eq F.G F'.G hK hTw hT0 hy hl (max p.natDegree q.natDegree + 1)
    (fun i => d * q.coeff i) (fun i => d * p.coeff i) (hcoef q (Or.inr rfl)) (hcoef p (Or.inl rfl))
    ⟨q.natDegree, by omega, mul_ne_zero hd0 (Polynomial.leadingCoeff_ne_zero.2 hq0)⟩ ?_
  have e1 := Polynomial.aeval_eq_sum_range' (p := q) (n := max p.natDegree q.natDegree + 1) (by omega) T
  have e2 := Polynomial.aeval_eq_sum_range' (p := p) (n := max p.natDegree q.natDegree + 1) (by omega) T
  have hs1 : ∑ i ∈ Finset.range (max p.natDegree q.natDegree + 1), algebraMap K K' (d * q.coeff i) * T ^ i *
      (Polynomial.aeval T p / Polynomial.aeval T q) =
      algebraMap K K' d * Polynomial.aeval T q * (Polynomial.aeval T p / Polynomial.aeval T q) := by
    rw [e1, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, map_mul]; ring
  have hs2 : ∑ i ∈ Finset.range (max p.natDegree q.natDegree + 1), algebraMap K K' (d * p.coeff i) * T ^ i =
      algebraMap K K' d * Polynomial.aeval T p := by
    rw [e2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, map_mul]; ring
  rw [hs1, hs2, mul_assoc, mul_div_cancel₀ _ hq]
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
