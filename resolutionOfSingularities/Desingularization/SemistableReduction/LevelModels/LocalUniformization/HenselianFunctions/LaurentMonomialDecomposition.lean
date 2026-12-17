import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChartMonomials
noncomputable section
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ResidueMonomialDecomposition
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} {K : IntermediateField k Ω}

theorem exists_dominant_summand_of_injOn_norm {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (t : ι → Ω) (h0 : ∀ i ∈ s, t i ≠ 0)
    (h : ∀ i ∈ s, ∀ j ∈ s, w (t i) = w (t j) → i = j) :
    ∃ j ∈ s, (∀ i ∈ s, w (t i) ≤ w (t j)) ∧ w (∑ i ∈ s, t i - t j) < w (t j) ∧ w (∑ i ∈ s, t i) = w (t j) := by
  classical
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image s (fun i => w (t i)) hs
  have hj0 : w (t j) ≠ 0 := (Valuation.ne_zero_iff _).2 (h0 j hj)
  have e : ∑ i ∈ s, t i - t j = ∑ i ∈ s.erase j, t i := by
    rw [← Finset.add_sum_erase s t hj]; ring
  have hlt : w (∑ i ∈ s, t i - t j) < w (t j) := by
    rw [e]
    refine Valuation.map_sum_lt w hj0 fun i hi => ?_
    have hi' := Finset.mem_erase.1 hi
    exact lt_of_le_of_ne (hmax i hi'.2) fun he => hi'.1 (h i hi'.2 j hj he)
  refine ⟨j, hj, hmax, hlt, ?_⟩
  calc w (∑ i ∈ s, t i) = w (t j + (∑ i ∈ s, t i - t j)) := by congr 1; ring
    _ = w (t j) := w.map_add_eq_of_lt_left hlt

def laurentMonomial (C : ValuationChart w K) (δ : Fin C.r → ℤ) : Ω := ∏ i, C.x i ^ δ i

theorem laurentMonomial_ne_zero (C : ValuationChart w K) (δ : Fin C.r → ℤ) : laurentMonomial C δ ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (C.valIndep.1 i)

theorem eq_of_norm_laurentMonomial_mul_eq (C : ValuationChart w K) {δ δ' : Fin C.r → ℤ} {β β' : k} (hβ : β ≠ 0) (hβ' : β' ≠ 0)
    (h : w (laurentMonomial C δ) * w (algebraMap k Ω β) = w (laurentMonomial C δ') * w (algebraMap k Ω β')) : δ = δ' := by
  have hx : ∀ i, w (C.x i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (C.valIndep.1 i)
  have hb : w (algebraMap k Ω β) ≠ 0 := (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hβ)
  have hz : w (laurentMonomial C δ') ≠ 0 := (Valuation.ne_zero_iff _).2 (laurentMonomial_ne_zero C δ')
  have key : ∏ i, w (C.x i) ^ ((δ - δ') i) = (w.comap (algebraMap k Ω)) (β' / β) := by
    have e1 : ∏ i, w (C.x i) ^ ((δ - δ') i) = w (laurentMonomial C δ) / w (laurentMonomial C δ') := by
      simp only [laurentMonomial, map_prod, map_zpow₀, Pi.sub_apply]
      rw [← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun i _ => zpow_sub₀ (hx i) _ _
    rw [e1, Valuation.comap_apply, map_div₀, map_div₀, div_eq_div_iff hz hb, h, mul_comm]
  exact sub_eq_zero.1 (C.valIndep.2 (δ - δ') (β' / β) (div_ne_zero hβ' hβ) key)

theorem exists_coeff_norm_eq_norm_aeval_residueCoord (C : ValuationChart w K) (A : MvPolynomial (Fin C.s) k) (hA : A ≠ 0) :
    ∃ β : k, β ≠ 0 ∧ w (MvPolynomial.aeval C.W A) = w (algebraMap k Ω β) ∧
      ∀ e, w (algebraMap k Ω (A.coeff e)) ≤ w (algebraMap k Ω β) := by
  classical
  obtain ⟨e0, he0, hmax⟩ := Finset.exists_max_image A.support (fun e => w (algebraMap k Ω (A.coeff e)))
    (MvPolynomial.support_nonempty.2 hA)
  have hβ : A.coeff e0 ≠ 0 := MvPolynomial.mem_support_iff.1 he0
  have hwβ : w (algebraMap k Ω (A.coeff e0)) ≠ 0 := (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hβ)
  have hle : ∀ e, w (algebraMap k Ω (A.coeff e)) ≤ w (algebraMap k Ω (A.coeff e0)) := fun e => by
    by_cases he : e ∈ A.support
    · exact hmax e he
    · rw [MvPolynomial.notMem_support_iff.1 he, map_zero, map_zero]; exact zero_le'
  refine ⟨A.coeff e0, hβ, ?_, hle⟩
  have hc : ∀ d, (w.comap (algebraMap k Ω)) ((MvPolynomial.C (A.coeff e0)⁻¹ * A).coeff d) =
      w (algebraMap k Ω (A.coeff d)) / w (algebraMap k Ω (A.coeff e0)) := fun d => by
    rw [MvPolynomial.coeff_C_mul, Valuation.comap_apply, map_mul, map_mul, map_inv₀, map_inv₀, div_eq_inv_mul]
  have h1 := C.resIndep (MvPolynomial.C (A.coeff e0)⁻¹ * A)
    (fun d => by rw [hc]; exact div_le_one_of_le₀ (hle d) zero_le') ⟨e0, by rw [hc]; exact div_self hwβ⟩
  rw [map_mul, MvPolynomial.aeval_C, map_mul, map_inv₀, map_inv₀, ← div_eq_inv_mul] at h1
  exact (div_eq_one_iff_eq hwβ).1 h1

theorem complementCoord_pow_mul_prod_boundaryCoord_pow (C : ValuationChart w K) (n : ℕ) (m : Fin C.r → ℕ) :
    C.x0 ^ n * ∏ i, C.x i ^ m i = algebraMap k Ω (C.π ^ n) * laurentMonomial C (fun i => (m i : ℤ) - (n : ℤ)) := by
  have hx : ∀ i, C.x i ≠ 0 := C.valIndep.1
  have hP : ∏ i, C.x i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hx i
  have h0 : C.x0 = algebraMap k Ω C.π / ∏ i, C.x i := eq_div_of_mul_eq hP C.prod_eq
  have h1 : laurentMonomial C (fun i => (m i : ℤ) - (n : ℤ)) = (∏ i, C.x i ^ m i) / (∏ i, C.x i) ^ n := by
    unfold laurentMonomial
    simp_rw [zpow_sub₀ (hx _), zpow_natCast]
    rw [Finset.prod_div_distrib, Finset.prod_pow]
  rw [h1, h0, map_pow, div_pow]
  ring

def shiftToNonneg (C : ValuationChart w K) (δ : Fin C.r → ℤ) : ℕ := Finset.univ.sup fun i => (-δ i).toNat

theorem exists_chartMonomial_eq_mul_laurentMonomial (C : ValuationChart w K) (δ : Fin C.r → ℤ) (b : k)
    (hb : w (algebraMap k Ω b) ≤ w (algebraMap k Ω C.π) ^ shiftToNonneg C δ) :
    ∃ q : groundValuationRing k w × ℕ × (Fin C.r → ℕ), (b ≠ 0 → q.1 ≠ 0) ∧ (chartMonomial C q : Ω) = algebraMap k Ω b * laurentMonomial C δ := by
  have hc : w (algebraMap k Ω (b / C.π ^ shiftToNonneg C δ)) ≤ 1 := by
    rw [map_div₀, map_div₀, map_pow, map_pow]
    exact div_le_one_of_le₀ hb zero_le'
  have hδ : ∀ i, 0 ≤ δ i + (shiftToNonneg C δ : ℤ) := fun i => by
    have : (-δ i).toNat ≤ shiftToNonneg C δ := Finset.le_sup (f := fun i => (-δ i).toNat) (Finset.mem_univ i)
    omega
  have e : (fun i => (((δ i + (shiftToNonneg C δ : ℤ)).toNat : ℕ) : ℤ) - (shiftToNonneg C δ : ℤ)) = δ := by
    funext i; rw [Int.toNat_of_nonneg (hδ i)]; ring
  have e2 : ((⟨b / C.π ^ shiftToNonneg C δ, hc⟩ : groundValuationRing k w) : k) * C.π ^ shiftToNonneg C δ = b :=
    div_mul_cancel₀ _ (pow_ne_zero _ C.pi_ne)
  refine ⟨(⟨b / C.π ^ shiftToNonneg C δ, hc⟩, shiftToNonneg C δ, fun i => (δ i + (shiftToNonneg C δ : ℤ)).toNat), fun h0 h => ?_, ?_⟩
  · exact div_ne_zero h0 (pow_ne_zero _ C.pi_ne) (congrArg Subtype.val h)
  · rw [coe_chartMonomial]
    dsimp only
    rw [complementCoord_pow_mul_prod_boundaryCoord_pow, e, ← mul_assoc, ← map_mul, e2]

def evalLaurent (C : ValuationChart w K) (A : (Fin C.r → ℤ) →₀ MvPolynomial (Fin C.s) k) : Ω :=
  A.sum fun δ f => laurentMonomial C δ * MvPolynomial.aeval C.W f

theorem evalLaurent_zero (C : ValuationChart w K) : evalLaurent C 0 = 0 := Finsupp.sum_zero_index

theorem evalLaurent_add (C : ValuationChart w K) (A B : (Fin C.r → ℤ) →₀ MvPolynomial (Fin C.s) k) :
    evalLaurent C (A + B) = evalLaurent C A + evalLaurent C B :=
  Finsupp.sum_add_index' (fun _ => by rw [map_zero, mul_zero]) fun _ _ _ => by rw [map_add, mul_add]

theorem evalLaurent_single (C : ValuationChart w K) (δ : Fin C.r → ℤ) (f : MvPolynomial (Fin C.s) k) :
    evalLaurent C (Finsupp.single δ f) = laurentMonomial C δ * MvPolynomial.aeval C.W f :=
  Finsupp.sum_single_index (by rw [map_zero, mul_zero])

def LaurentCoeffsBounded (C : ValuationChart w K) (A : (Fin C.r → ℤ) →₀ MvPolynomial (Fin C.s) k) : Prop :=
  ∀ δ e, w (algebraMap k Ω ((A δ).coeff e)) ≤ w (algebraMap k Ω C.π) ^ shiftToNonneg C δ

theorem laurentCoeffsBounded_zero (C : ValuationChart w K) : LaurentCoeffsBounded C 0 := fun δ e => by simp

theorem LaurentCoeffsBounded.add {C : ValuationChart w K} {A B : (Fin C.r → ℤ) →₀ MvPolynomial (Fin C.s) k} (hA : LaurentCoeffsBounded C A) (hB : LaurentCoeffsBounded C B) :
    LaurentCoeffsBounded C (A + B) := fun δ e => by
  rw [Finsupp.add_apply, MvPolynomial.coeff_add_apply, map_add]; exact w.map_add_le (hA δ e) (hB δ e)

theorem exists_evalLaurent_eq_coeff_mul_chart_monomial (C : ValuationChart w K) (c : groundValuationRing k w) (n : ℕ) (m : Fin C.r → ℕ) (e : Fin C.s →₀ ℕ) :
    ∃ A : (Fin C.r → ℤ) →₀ MvPolynomial (Fin C.s) k, LaurentCoeffsBounded C A ∧
      algebraMap k Ω c * (C.x0 ^ n * ∏ i, C.x i ^ m i) * (e.prod fun l j => C.W l ^ j) = evalLaurent C A := by
  classical
  refine ⟨Finsupp.single (fun i => (m i : ℤ) - (n : ℤ)) (MvPolynomial.monomial e ((c : k) * C.π ^ n)), ?_, ?_⟩
  · intro δ e'
    rw [Finsupp.single_apply]
    split_ifs with h
    · subst h
      rw [MvPolynomial.coeff_monomial]
      split_ifs
      · rw [map_mul, map_mul, map_pow, map_pow]
        calc w (algebraMap k Ω c) * w (algebraMap k Ω C.π) ^ n ≤ w (algebraMap k Ω C.π) ^ n :=
              mul_le_of_le_one_left' (show w (algebraMap k Ω c) ≤ 1 from c.2)
          _ ≤ _ := pow_le_pow_right_of_le_one' C.pi_lt.le (Finset.sup_le fun i _ => by
              show (-((m i : ℤ) - (n : ℤ))).toNat ≤ n
              omega)
      · rw [map_zero, map_zero]; exact zero_le'
    · rw [MvPolynomial.coeff_zero_apply, map_zero, map_zero]; exact zero_le'
  · rw [evalLaurent_single, MvPolynomial.aeval_monomial, complementCoord_pow_mul_prod_boundaryCoord_pow, map_mul]
    ring

def baseGenerators (C : ValuationChart w K) : Unit ⊕ Fin C.r ⊕ Fin C.s → Ω := Sum.elim (fun _ => C.x0) (Sum.elim C.x C.W)

theorem exists_evalLaurent_eq_of_mem_baseSubalgebra (C : ValuationChart w K) {a : Ω} (ha : a ∈ baseSubalgebra C) :
    ∃ A : (Fin C.r → ℤ) →₀ MvPolynomial (Fin C.s) k, LaurentCoeffsBounded C A ∧ a = evalLaurent C A := by
  classical
  have hr : Set.range (baseGenerators C) = insert C.x0 (Set.range C.x ∪ Set.range C.W) := by
    simp [baseGenerators, Set.Sum.elim_range, Set.range_const]
  rw [baseSubalgebra, ← hr, Algebra.adjoin_range_eq_range_aeval] at ha
  obtain ⟨p, rfl⟩ := (AlgHom.mem_range _).1 ha
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_induction _ (fun a => ∃ A, LaurentCoeffsBounded C A ∧ a = evalLaurent C A) ?_ ⟨0, laurentCoeffsBounded_zero C, (evalLaurent_zero C).symm⟩
    fun d _ => ?_
  · rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨A + B, hA.add hB, (evalLaurent_add C A B).symm⟩
  · obtain ⟨A, hA, e⟩ := exists_evalLaurent_eq_coeff_mul_chart_monomial C (p.coeff d) (d (Sum.inl ())) (fun i => d (Sum.inr (Sum.inl i)))
      (Finsupp.equivFunOnFinite.symm fun l => d (Sum.inr (Sum.inr l)))
    refine ⟨A, hA, ?_⟩
    have e3 : ∏ j, baseGenerators C j ^ d j = C.x0 ^ d (Sum.inl ()) *
        ((∏ i, C.x i ^ d (Sum.inr (Sum.inl i))) * ∏ l, C.W l ^ d (Sum.inr (Sum.inr l))) := by
      rw [Fintype.prod_sum_type, Fintype.prod_sum_type]; simp [baseGenerators]
    have e4 : ((Finsupp.equivFunOnFinite.symm fun l => d (Sum.inr (Sum.inr l))).prod fun l j => C.W l ^ j) =
        ∏ l, C.W l ^ d (Sum.inr (Sum.inr l)) := Finsupp.prod_fintype _ _ (fun _ => pow_zero _)
    have ec : algebraMap (groundValuationRing k w) Ω (p.coeff d) = algebraMap k Ω ((p.coeff d : groundValuationRing k w) : k) := rfl
    rw [← e, e4, e3, ec]
    ring

theorem exists_dominant_term_evalLaurent (C : ValuationChart w K) (A : (Fin C.r → ℤ) →₀ MvPolynomial (Fin C.s) k) (hA : A ≠ 0) :
    ∃ (δ : Fin C.r → ℤ) (β : k), β ≠ 0 ∧ w (MvPolynomial.aeval C.W (A δ)) = w (algebraMap k Ω β) ∧
      (∀ e, w (algebraMap k Ω ((A δ).coeff e)) ≤ w (algebraMap k Ω β)) ∧
      w (evalLaurent C A - laurentMonomial C δ * MvPolynomial.aeval C.W (A δ)) < w (laurentMonomial C δ) * w (algebraMap k Ω β) ∧
      w (evalLaurent C A) = w (laurentMonomial C δ) * w (algebraMap k Ω β) ∧
      ∀ δ' e, w (laurentMonomial C δ') * w (algebraMap k Ω ((A δ').coeff e)) ≤ w (laurentMonomial C δ) * w (algebraMap k Ω β) := by
  classical
  have hex : ∀ δ, ∃ β : k, δ ∈ A.support → β ≠ 0 ∧ w (MvPolynomial.aeval C.W (A δ)) = w (algebraMap k Ω β) ∧
      ∀ e, w (algebraMap k Ω ((A δ).coeff e)) ≤ w (algebraMap k Ω β) := fun δ => by
    by_cases h : δ ∈ A.support
    · obtain ⟨β, hβ⟩ := exists_coeff_norm_eq_norm_aeval_residueCoord C (A δ) (Finsupp.mem_support_iff.1 h)
      exact ⟨β, fun _ => hβ⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose β hβ using hex
  have hwt : ∀ δ ∈ A.support, w (laurentMonomial C δ * MvPolynomial.aeval C.W (A δ)) = w (laurentMonomial C δ) * w (algebraMap k Ω (β δ)) :=
    fun δ h => by rw [map_mul, (hβ δ h).2.1]
  have ht0 : ∀ δ ∈ A.support, laurentMonomial C δ * MvPolynomial.aeval C.W (A δ) ≠ 0 := fun δ h => by
    rw [← Valuation.ne_zero_iff w, hwt δ h]
    exact mul_ne_zero ((Valuation.ne_zero_iff _).2 (laurentMonomial_ne_zero C δ))
      ((Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 (hβ δ h).1))
  obtain ⟨δ, hδ, hmax, hlt, heq⟩ := exists_dominant_summand_of_injOn_norm (w := w) A.support (Finsupp.support_nonempty_iff.2 hA)
    (fun δ => laurentMonomial C δ * MvPolynomial.aeval C.W (A δ)) ht0
    (fun i hi j hj hij => eq_of_norm_laurentMonomial_mul_eq C (hβ i hi).1 (hβ j hj).1 (by rw [← hwt i hi, ← hwt j hj]; exact hij))
  refine ⟨δ, β δ, (hβ δ hδ).1, (hβ δ hδ).2.1, (hβ δ hδ).2.2, ?_, ?_, ?_⟩
  · rw [← hwt δ hδ]; exact hlt
  · rw [← hwt δ hδ]; exact heq
  · intro δ' e
    by_cases h : δ' ∈ A.support
    · calc w (laurentMonomial C δ') * w (algebraMap k Ω ((A δ').coeff e)) ≤ w (laurentMonomial C δ') * w (algebraMap k Ω (β δ')) :=
            mul_le_mul_right ((hβ δ' h).2.2 e) _
        _ = w (laurentMonomial C δ' * MvPolynomial.aeval C.W (A δ')) := (hwt δ' h).symm
        _ ≤ w (laurentMonomial C δ * MvPolynomial.aeval C.W (A δ)) := hmax δ' h
        _ = _ := hwt δ hδ
    · rw [Finsupp.notMem_support_iff.1 h, MvPolynomial.coeff_zero_apply, map_zero, map_zero, mul_zero]; exact zero_le'

def residueMonomial (C : ValuationChart w K) (e : Fin C.s →₀ ℕ) : C.R := ∏ l, (⟨C.W l, C.W_mem l⟩ : C.R) ^ e l

theorem coe_residueMonomial (C : ValuationChart w K) (e : Fin C.s →₀ ℕ) : (residueMonomial C e : Ω) = ∏ l, C.W l ^ e l := by
  simp only [residueMonomial, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow]

theorem existsMonomialDecompositionOfBaseRing : ExistsMonomialDecompositionOfBaseRing k Ω w := by
  classical
  intro K C a ha
  obtain ⟨A, hInt, rfl⟩ := exists_evalLaurent_eq_of_mem_baseSubalgebra C ha
  by_cases hA : A = 0
  · subst hA; exact ⟨[], by simp, by simp [chartMonomialSum, evalLaurent_zero]⟩
  obtain ⟨δ, β, -, -, -, -, heq, hall⟩ := exists_dominant_term_evalLaurent C A hA
  choose q hq0 hq using fun z : (Σ _ : Fin C.r → ℤ, Fin C.s →₀ ℕ) =>
    exists_chartMonomial_eq_mul_laurentMonomial C z.1 ((A z.1).coeff z.2) (hInt z.1 z.2)
  refine ⟨(A.support.sigma fun δ => (A δ).support).toList.map fun z => (q z, residueMonomial C z.2), ?_, ?_⟩
  · intro p hp
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hp
    have hz' := Finset.mem_sigma.1 (Finset.mem_toList.1 hz)
    refine ⟨hq0 z (MvPolynomial.mem_support_iff.1 hz'.2), ?_⟩
    show w ((chartMonomial C (q z) : C.R) : Ω) ≤ _
    rw [hq z, map_mul, heq, mul_comm]; exact hall z.1 z.2
  · simp only [chartMonomialSum, List.map_map]
    rw [Finset.sum_map_toList, AddSubmonoidClass.coe_finsetSum, Finset.sum_sigma, evalLaurent, Finsupp.sum]
    refine Finset.sum_congr rfl fun δ' _ => ?_
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Function.comp, Subalgebra.coe_mul, coe_residueMonomial]
    rw [hq ⟨δ', e⟩]; ring

theorem aeval_residueCoord_mem_baseSubalgebra (C : ValuationChart w K) (P : MvPolynomial (Fin C.s) k) (hP : ∀ e, w (algebraMap k Ω (P.coeff e)) ≤ 1) :
    MvPolynomial.aeval C.W P ∈ baseSubalgebra C := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine sum_mem fun e _ => mul_mem ?_ (prod_mem fun l _ => pow_mem ?_ _)
  · exact Subalgebra.algebraMap_mem (baseSubalgebra C) (⟨P.coeff e, hP e⟩ : groundValuationRing k w)
  · exact Algebra.subset_adjoin (Or.inr (Or.inr ⟨l, rfl⟩))

theorem inv_mul_aeval_mem_baseSubalgebra_of_coeff_le (C : ValuationChart w K) (A : MvPolynomial (Fin C.s) k) {β : k}
    (h : ∀ e, w (algebraMap k Ω (A.coeff e)) ≤ w (algebraMap k Ω β)) :
    algebraMap k Ω β⁻¹ * MvPolynomial.aeval C.W A ∈ baseSubalgebra C := by
  have := aeval_residueCoord_mem_baseSubalgebra C (MvPolynomial.C β⁻¹ * A) fun e => by
    rw [MvPolynomial.coeff_C_mul, map_mul, map_mul, map_inv₀, map_inv₀, ← div_eq_inv_mul]
    exact div_le_one_of_le₀ (h e) zero_le'
  rwa [map_mul, MvPolynomial.aeval_C] at this

theorem exists_mem_centerSubalgebra_norm_div_sub_lt_one (C : ValuationChart w K) {N D : Ω} (hN : N ∈ baseSubalgebra C) (hD : D ∈ baseSubalgebra C) (hD0 : D ≠ 0) (hle : w N ≤ w D) :
    ∃ a' ∈ localizationAtCenterSubalgebra w (baseSubalgebra C), w (N / D - a') < 1 := by
  have hwD : w D ≠ 0 := (Valuation.ne_zero_iff _).2 hD0
  rcases lt_or_eq_of_le hle with hlt | heq
  · refine ⟨0, zero_mem _, ?_⟩
    rw [sub_zero, map_div₀]; exact (div_lt_one (pos_iff_ne_zero.2 hwD)).2 hlt
  obtain ⟨A, -, rfl⟩ := exists_evalLaurent_eq_of_mem_baseSubalgebra C hN
  obtain ⟨B, -, rfl⟩ := exists_evalLaurent_eq_of_mem_baseSubalgebra C hD
  have hB : B ≠ 0 := by rintro rfl; exact hD0 (evalLaurent_zero C)
  have hA : A ≠ 0 := by rintro rfl; rw [evalLaurent_zero, map_zero] at heq; exact hwD heq.symm
  obtain ⟨δ, β, hβ, hU, hUc, hρ, hNw, -⟩ := exists_dominant_term_evalLaurent C A hA
  obtain ⟨δ', β', hβ', hU', hUc', hρ', hDw, -⟩ := exists_dominant_term_evalLaurent C B hB
  have hδ : δ = δ' := eq_of_norm_laurentMonomial_mul_eq C hβ hβ' (by rw [← hNw, ← hDw]; exact heq)
  subst hδ
  have hz : w (laurentMonomial C δ) ≠ 0 := (Valuation.ne_zero_iff _).2 (laurentMonomial_ne_zero C δ)
  have hββ : w (algebraMap k Ω β) = w (algebraMap k Ω β') := by
    have h := heq; rw [hNw, hDw] at h; exact mul_left_cancel₀ hz h
  have hwβ' : w (algebraMap k Ω β') ≠ 0 := (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hβ')
  have hn := inv_mul_aeval_mem_baseSubalgebra_of_coeff_le C (A δ) (β := β') fun e => by rw [← hββ]; exact hUc e
  have hd := inv_mul_aeval_mem_baseSubalgebra_of_coeff_le C (B δ) hUc'
  generalize MvPolynomial.aeval C.W (A δ) = U at *
  generalize MvPolynomial.aeval C.W (B δ) = U' at *
  have hwU' : w U' ≠ 0 := by rw [hU']; exact hwβ'
  have hU'0 : U' ≠ 0 := (Valuation.ne_zero_iff _).1 hwU'
  have hUU : w U = w U' := by rw [hU, hU', hββ]
  have hd1 : w (algebraMap k Ω β'⁻¹ * U') = 1 := by
    rw [map_mul, map_inv₀, map_inv₀, hU']; exact inv_mul_cancel₀ hwβ'
  refine ⟨(algebraMap k Ω β'⁻¹ * U) / (algebraMap k Ω β'⁻¹ * U'), ⟨_, hn, _, hd, hd1, rfl⟩, ?_⟩
  rw [mul_div_mul_left _ _ ((map_ne_zero _).2 (inv_ne_zero hβ')), div_sub_div _ _ hD0 hU'0, map_div₀, map_mul]
  refine (div_lt_one (pos_iff_ne_zero.2 (mul_ne_zero hwD hwU'))).2 ?_
  have e : evalLaurent C A * U' - evalLaurent C B * U = (evalLaurent C A - laurentMonomial C δ * U) * U' - (evalLaurent C B - laurentMonomial C δ * U') * U := by ring
  rw [e]
  refine Valuation.map_sub_lt w ?_ ?_
  · rw [map_mul]
    exact mul_lt_mul_of_pos_right (by rw [← heq, hNw]; exact hρ) (pos_iff_ne_zero.2 hwU')
  · rw [map_mul, hUU]
    exact mul_lt_mul_of_pos_right (by rw [hDw]; exact hρ') (pos_iff_ne_zero.2 hwU')

theorem existsResidueRepresentative : ExistsResidueRepresentative k Ω w := by
  intro K C a ha c hc hc0 hle
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := ha
  obtain ⟨g', hg', h', hh', h1', rfl⟩ := hc
  have h0 : h ≠ 0 := by rintro rfl; simp at h1
  have h0' : h' ≠ 0 := by rintro rfl; simp at h1'
  have hg0 : g' ≠ 0 := by rintro rfl; simp at hc0
  obtain ⟨a', ha', hlt⟩ := exists_mem_centerSubalgebra_norm_div_sub_lt_one C (mul_mem hg hh') (mul_mem hh hg') (mul_ne_zero h0 hg0) (by
    rw [map_div₀, map_div₀, h1, h1', div_one, div_one] at hle
    rw [map_mul, map_mul, h1, h1', mul_one, one_mul]; exact hle)
  exact ⟨a', ha', by rwa [div_div_div_eq]⟩

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ResidueMonomialDecomposition
