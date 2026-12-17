import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SameTranscendenceDegree.GoodCharts
import Desingularization.SemistableReduction.ChartsOfValuations.MonomialDomination
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.GoodCharts.GoodCharts
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem eval_mem_subalgebra {S : Subalgebra k Ω} {P : Polynomial Ω} (hP : ∀ i, P.coeff i ∈ S) {x : Ω}
    (hx : x ∈ S) : P.eval x ∈ S := by
  rw [eval_eq_sum_range]; exact sum_mem fun i _ => mul_mem (hP i) (pow_mem hx _)

theorem valuation_eval_le_one {P : Polynomial Ω} (hP : ∀ i, w (P.coeff i) ≤ 1) {x : Ω} (hx : w x ≤ 1) :
    w (P.eval x) ≤ 1 := by
  have : P.eval x ∈ w.integer := by
    rw [eval_eq_sum_range]
    exact sum_mem fun i _ => mul_mem ((Valuation.mem_integer_iff _ _).2 (hP i))
      (pow_mem ((Valuation.mem_integer_iff _ _).2 hx) _)
  exact (Valuation.mem_integer_iff _ _).1 this

variable {K : IntermediateField k Ω}

theorem isGoodChart_of_subset {C : MonomialChart w K} {A : Subalgebra k Ω} {U : Ω} {Ψ Ψ' : Finset Ω} {ψ : Polynomial Ω}
    (h : IsGoodChart w C A U Ψ' ψ) (hs : Ψ ⊆ Ψ') : IsGoodChart w C A U Ψ ψ :=
  ⟨h.1, fun a ha => h.2.1 a (hs ha), h.2.2⟩

theorem exists_isGoodChart_isAdaptedMonomial_of_isMonomial (hR : ToricRefinement k Ω w) {C : MonomialChart w K} {A : Subalgebra k Ω} {U : Ω} {Ψ : Finset Ω}
    {ψ : Polynomial Ω} (hG : IsGoodChart w C A U Ψ ψ) {γ : Ω} (hγ : C.IsMonomial γ) :
    ∃ C' : MonomialChart w K, IsGoodChart w C' A U Ψ ψ ∧ C'.IsAdaptedMonomial γ ∧ C.R ≤ C'.R ∧ (∀ g, C.IsAdaptedMonomial g → C'.IsAdaptedMonomial g) ∧
      (∀ g, C.IsMultipleOfFullMonomial g → C'.IsMultipleOfFullMonomial g) ∧ (∀ f ρ, MemMonomialMultiple w C f ρ → MemMonomialMultiple w C' f ρ) := by
  obtain ⟨C', hle, hS, hM, hF, hSe, hD⟩ := hR K C {γ} (by simpa using hγ)
  refine ⟨C', ⟨hD _ hG.1, fun a ha => hSe a (hG.2.1 a ha), hM _ hG.2.2.1, fun hU => ?_⟩,
    hS γ (by simp), hle, hSe, hF, ?_⟩
  · obtain ⟨β, hβ, h1, h2⟩ := hG.2.2.2 hU; exact ⟨β, hM _ hβ, h1, hle h2⟩
  · rintro f ρ ⟨β, hβ, h1, h2⟩; exact ⟨β, hM _ hβ, h1, hle h2⟩

theorem coeff_mem_localRing {C : MonomialChart w K} {P : Polynomial Ω} (hS : ∀ i, P.coeff i ≠ 0 → C.IsAdaptedMonomial (P.coeff i))
    (h1 : ∀ i, w (P.coeff i) ≤ 1) (i : ℕ) : P.coeff i ∈ C.R := by
  by_cases h0 : P.coeff i = 0
  · rw [h0]; exact zero_mem _
  · exact (hS i h0).2.1 (h1 i)

theorem coeff_isMultipleOfFullMonomial {C : MonomialChart w K} {P : Polynomial Ω} (hS : ∀ i, P.coeff i ≠ 0 → C.IsAdaptedMonomial (P.coeff i))
    (h1 : ∀ i, w (P.coeff i) < 1) (i : ℕ) : C.IsMultipleOfFullMonomial (P.coeff i) := by
  by_cases h0 : P.coeff i = 0
  · rw [h0]; exact (MonomialChart.isMultipleOfFullMonomial_zero (C := C))
  · exact (hS i h0).2.2 (h1 i)

theorem isMultipleOfFullMonomial_eval {C : MonomialChart w K} {P : Polynomial Ω} (hP : ∀ i, C.IsMultipleOfFullMonomial (P.coeff i)) {x : Ω}
    (hx : x ∈ C.R) : C.IsMultipleOfFullMonomial (P.eval x) := by
  rw [eval_eq_sum_range]
  exact MonomialChart.IsMultipleOfFullMonomial.sum _ fun i _ => by
    rw [mul_comm]; exact MonomialChart.IsMultipleOfFullMonomial.mul_left (pow_mem hx _) (hP i)

theorem mem_localRing_of_isGoodChart {C : MonomialChart w K} {A : Subalgebra k Ω} {U : Ω} {Ψ : Finset Ω} {ψ : Polynomial Ω}
    (hG : IsGoodChart w C A U Ψ ψ) : U ∈ C.R :=
  hG.1.1 ((le_sup_right : Algebra.adjoin k {U} ≤ _) (Algebra.subset_adjoin rfl))

theorem exists_isGoodChart_isMultipleOfFullMonomial_eval (hR : ToricRefinement k Ω w) {C : MonomialChart w K} {A : Subalgebra k Ω} {U : Ω} {Ψ : Finset Ω}
    {ψ : Polynomial Ω} (hG : IsGoodChart w C A U Ψ ψ) (hU : w U < 1) {h : Polynomial Ω}
    (hS : ∀ i, h.coeff i ≠ 0 → C.IsAdaptedMonomial (h.coeff i)) (h1 : ∀ i, w (h.coeff i) ≤ 1)
    (hs : w (h.eval U) < 1) :
    ∃ C' : MonomialChart w K, IsGoodChart w C' A U Ψ ψ ∧ (∀ f ρ, MemMonomialMultiple w C f ρ → MemMonomialMultiple w C' f ρ) ∧
      C'.IsMultipleOfFullMonomial (h.eval U) := by
  obtain ⟨β, hβ, hβw, hUβ⟩ := hG.2.2.2 hU
  obtain ⟨C', hG', hSβ, hle, hSe, -, hB⟩ := exists_isGoodChart_isAdaptedMonomial_of_isMonomial hR hG hβ
  refine ⟨C', hG', hB, ?_⟩
  have hUR : U ∈ C.R := mem_localRing_of_isGoodChart hG
  have hβF : C'.IsMultipleOfFullMonomial β := hSβ.2.2 (hβw ▸ hU)
  have hβ0 : β ≠ 0 := MonomialChart.IsMonomial.ne_zero hβ
  have hUF : C'.IsMultipleOfFullMonomial U := by
    have : U = U / β * β := (div_mul_cancel₀ U hβ0).symm
    rw [this]; exact MonomialChart.IsMultipleOfFullMonomial.mul_left (hle hUβ) hβF
  have hQ : ∀ i, h.divX.coeff i ∈ C.R := fun i => by rw [coeff_divX]; exact coeff_mem_localRing hS h1 _
  have hQR : h.divX.eval U ∈ C.R := eval_mem_subalgebra hQ hUR
  have hdec : h.eval U = h.divX.eval U * U + h.coeff 0 := by
    conv_lhs => rw [← divX_mul_X_add h]
    simp
  have hc0 : w (h.coeff 0) < 1 := by
    have : h.coeff 0 = h.eval U - h.divX.eval U * U := by rw [hdec]; ring
    rw [this]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hs ?_)
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (MonomialChart.valuation_le_one C hQR)) hU
  rw [hdec]
  refine MonomialChart.IsMultipleOfFullMonomial.add (MonomialChart.IsMultipleOfFullMonomial.mul_left (hle hQR) hUF) ?_
  by_cases h0 : h.coeff 0 = 0
  · rw [h0]; exact (MonomialChart.isMultipleOfFullMonomial_zero (C := C'))
  · exact (hSe _ (hS 0 h0)).2.2 hc0

theorem valuation_coeff_mul_X_sub_C_le_eval {P : Polynomial Ω} {x τ : Ω} (hx : w x ≤ 1) (hτ : 1 ≤ w (x - τ))
    (hP : ∀ i, w (P.coeff i) ≤ w (P.eval x)) (i : ℕ) :
    w ((P * (X - C τ)).coeff i) ≤ w ((P * (X - C τ)).eval x) := by
  have hτ' : w τ ≤ w (x - τ) := by
    have e : τ = x - (x - τ) := by ring
    calc w τ = w (x - (x - τ)) := by rw [← e]
      _ ≤ max (w x) (w (x - τ)) := Valuation.map_sub _ _ _
      _ ≤ w (x - τ) := max_le (hx.trans hτ) le_rfl
  rw [eval_mul, map_mul, eval_sub, eval_X, eval_C, mul_sub, coeff_sub, coeff_mul_C]
  have h1 : w ((P * X).coeff i) ≤ w (P.eval x) := by
    cases i with
    | zero => simp
    | succ n => rw [coeff_mul_X]; exact hP n
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · exact h1.trans (le_mul_of_one_le_right' hτ)
  · rw [map_mul]; exact mul_le_mul' (hP i) hτ'

theorem valuation_coeff_C_mul_prod_le_eval {x : Ω} (hx : w x ≤ 1) (c : Ω) (s : Multiset Ω)
    (hs : ∀ τ ∈ s, 1 ≤ w (x - τ)) (i : ℕ) :
    w ((C c * (s.map fun τ => X - C τ).prod).coeff i) ≤
      w ((C c * (s.map fun τ => X - C τ).prod).eval x) := by
  induction s using Multiset.induction_on generalizing i with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, mul_one, coeff_C, eval_C]
    split_ifs <;> simp
  | cons τ s ih =>
    have := valuation_coeff_mul_X_sub_C_le_eval hx (hs τ (Multiset.mem_cons_self _ _))
      (ih (fun t ht => hs t (Multiset.mem_cons_of_mem ht))) i
    rwa [Multiset.map_cons, Multiset.prod_cons, mul_comm (X - C τ), ← mul_assoc]

theorem valuation_coeff_le_eval_of_roots_far [IsAlgClosed Ω] {r : Polynomial Ω} {x : Ω} (hx : w x ≤ 1)
    (hr : ∀ τ ∈ r.roots, 1 ≤ w (x - τ)) (i : ℕ) : w (r.coeff i) ≤ w (r.eval x) := by
  have e := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := r))
  have := valuation_coeff_C_mul_prod_le_eval hx r.leadingCoeff r.roots hr i
  rwa [e] at this

theorem exists_eq_X_pow_sub_C_mul_add_of_coeff_mem_le_one {l : IntermediateField k Ω} {h : Polynomial Ω}
    (hh : ∀ i, h.coeff i ∈ l ∧ w (h.coeff i) ≤ 1) {a : Ω} (ha : a ∈ l) (ha1 : w a ≤ 1) {q : ℕ}
    (hq : q ≠ 0) :
    ∃ Q r : Polynomial Ω, h = (X ^ q - C a) * Q + r ∧ (∀ i, Q.coeff i ∈ l ∧ w (Q.coeff i) ≤ 1) ∧
      (∀ i, r.coeff i ∈ l ∧ w (r.coeff i) ≤ 1) ∧ r.natDegree < q := by
  let O : Subring Ω := l.toSubalgebra.toSubring ⊓ w.integer
  have hmem : ∀ z, z ∈ O ↔ z ∈ l ∧ w z ≤ 1 := fun z => by
    rw [Subring.mem_inf, Valuation.mem_integer_iff]; exact Iff.rfl
  obtain ⟨hO, hmap⟩ : ∃ hO : Polynomial O, hO.map O.subtype = h := by
    have : h ∈ lifts O.subtype :=
      (lifts_iff_coeff_lifts h).2 fun n => ⟨⟨_, (hmem _).2 (hh n)⟩, rfl⟩
    exact (mem_lifts _).1 this
  let GO : Polynomial O := X ^ q - C ⟨a, (hmem a).2 ⟨ha, ha1⟩⟩
  have hGm : GO.Monic := monic_X_pow_sub_C _ hq
  have hGmap : GO.map O.subtype = X ^ q - C a := by simp [GO]
  refine ⟨(hO /ₘ GO).map O.subtype, (hO %ₘ GO).map O.subtype, ?_, ?_, ?_, ?_⟩
  · conv_lhs => rw [← hmap, ← modByMonic_add_div hO GO]
    rw [Polynomial.map_add, Polynomial.map_mul, hGmap, add_comm]
  · intro i; rw [coeff_map]; exact (hmem _).1 (Subtype.prop _)
  · intro i; rw [coeff_map]; exact (hmem _).1 (Subtype.prop _)
  · have hG1 : GO ≠ 1 := by
      intro h1; have := congrArg natDegree h1
      rw [natDegree_X_pow_sub_C, natDegree_one] at this; exact hq this
    calc _ ≤ (hO %ₘ GO).natDegree := natDegree_map_le
      _ < GO.natDegree := natDegree_modByMonic_lt _ hGm hG1
      _ = q := natDegree_X_pow_sub_C _

theorem infDist_le {E : IntermediateField k Ω} (T : Ω) {b : Ω} (hb : b ∈ E) : LocalMonomialization.infDist w T E ≤ w (T - b) :=
  ciInf_le (OrderBot.bddBelow _) (⟨b, hb⟩ : E)

theorem le_infDist {E : IntermediateField k Ω} {T : Ω} {c : ℝ≥0} (h : ∀ b ∈ E, c ≤ w (T - b)) :
    c ≤ LocalMonomialization.infDist w T E :=
  le_ciInf fun b => h b b.2

theorem existsGoodChartSmall_of_existsGoodChart (hR : ToricRefinement k Ω w) {l : IntermediateField k Ω} {U : Ω} {ψ : Polynomial Ω}
    (hU : w U < 1) (h0 : ExistsGoodChart w l U ψ) : ExistsGoodChartSmall w l U ψ := by
  classical
  intro h hh K hK A hA Ψ hΨ
  obtain ⟨hc, hs⟩ := hh
  obtain ⟨C, hG, -⟩ := h0 K hK A hA (Ψ ∪ h.support.image h.coeff) (by
    intro a ha
    rcases Finset.mem_union.1 ha with ha | ha
    · exact hΨ a ha
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
      exact ⟨(hc i).1, mem_support_iff.1 hi⟩)
  obtain ⟨C', hG', -, hF⟩ := exists_isGoodChart_isMultipleOfFullMonomial_eval hR hG hU (h := h)
    (fun i hi => hG.2.1 _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, mem_support_iff.2 hi, rfl⟩)))
    (fun i => (hc i).2) hs
  exact ⟨C', isGoodChart_of_subset hG' (fun b hb => Finset.mem_union_left _ hb), hF⟩

theorem existsGoodChartMemMultipleSmall_of_lt_one (hR : ToricRefinement k Ω w) {l : IntermediateField k Ω} {U : Ω} {ψ : Polynomial Ω} {f : Ω}
    {ρ : ℝ≥0} (hU : w U < 1) (hO : ExistsGoodChartMemMultiple w l U ψ f ρ) : ExistsGoodChartMemMultipleSmall w l U ψ f ρ := by
  classical
  intro h hh K hK A hA Ψ hΨ
  obtain ⟨hc, hs⟩ := hh
  obtain ⟨C, hG, hB⟩ := hO K hK A hA (Ψ ∪ h.support.image h.coeff) (by
    intro a ha
    rcases Finset.mem_union.1 ha with ha | ha
    · exact hΨ a ha
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
      exact ⟨(hc i).1, mem_support_iff.1 hi⟩)
  obtain ⟨C', hG', hB', hF⟩ := exists_isGoodChart_isMultipleOfFullMonomial_eval hR hG hU (h := h)
    (fun i hi => hG.2.1 _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, mem_support_iff.2 hi, rfl⟩)))
    (fun i => (hc i).2) hs
  exact ⟨C', isGoodChart_of_subset hG' (fun b hb => Finset.mem_union_left _ hb), hB' _ _ hB, hF⟩

theorem existsGoodChartMemMultipleSmall_of_isMinimalPowApprox [IsAlgClosed Ω] {p : ℕ} [Fact p.Prime] (hR : ToricRefinement k Ω w) (hB : ImmediateExtensions.HenselizationIsImmediateIdempotent k Ω w)
    (hI : ImmediateExtensions.HenselizationIsConjugateIsometric k Ω w) (h2 : ImmediateExtensions.InfDistLeRootOfPPowApprox k Ω w p) {l : IntermediateField k Ω} {U : Ω}
    {ψ : Polynomial Ω} {a : Ω} {j : ℕ} (hU : w U = 1) (hA : IsMinimalPowApprox w p l U a j 1)
    (hO : ExistsGoodChartMemMultiple w l U ψ (U ^ p ^ j - a) (1 ^ p ^ j)) : ExistsGoodChartMemMultipleSmall w l U ψ (U ^ p ^ j - a) (1 ^ p ^ j) := by
  classical
  intro h hh K hK A hAff Ψ hΨ
  obtain ⟨hc, hs⟩ := hh
  have hq : p ^ j ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hlt : w (U ^ p ^ j - a) < 1 := by simpa using hA.2.1
  have hUq : w (U ^ p ^ j) = 1 := by rw [map_pow, hU, one_pow]
  have ha1 : w a ≤ 1 := by
    have e : a = U ^ p ^ j - (U ^ p ^ j - a) := by ring
    rw [e]; exact (Valuation.map_sub _ _ _).trans (max_le hUq.le hlt.le)
  obtain ⟨Q, r, hdec, hQ, hr, hdeg⟩ := exists_eq_X_pow_sub_C_mul_add_of_coeff_mem_le_one hc hA.1 ha1 hq
  have hev : h.eval U = (U ^ p ^ j - a) * Q.eval U + r.eval U := by
    rw [hdec]; simp
  have hQ1 : w (Q.eval U) ≤ 1 := valuation_eval_le_one (fun i => (hQ i).2) hU.le
  have hrU : w (r.eval U) < 1 := by
    have e : r.eval U = h.eval U - (U ^ p ^ j - a) * Q.eval U := by rw [hev]; ring
    rw [e]; refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hs ?_)
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hQ1) hlt
  have hroots : ∀ τ ∈ r.roots, 1 ≤ w (U - τ) := by
    intro τ hτ
    have hr0 : r ≠ 0 := ne_zero_of_mem_roots hτ
    have hτ0 : r.eval τ = 0 := (mem_roots hr0).1 hτ
    rcases Nat.eq_zero_or_pos j with hj | hj
    · exfalso
      subst hj
      have : r.natDegree = 0 := by simpa using hdeg
      rw [eq_C_of_natDegree_eq_zero this, roots_C] at hτ
      simp at hτ
    · obtain ⟨⟨E, hE⟩, hsub, -, hE'⟩ := hB l
      have hd : ∀ T, LocalMonomialization.infDist w T E = LocalMonomialization.infDist w T l := (hE' E hE).2.2
      have hlE : ∀ b ∈ l, b ∈ E := fun b hb => by
        have : b ∈ (E : Set Ω) := hE ▸ hsub hb
        exact this
      have hdU : LocalMonomialization.infDist w U E = 1 := by
        rw [hd]
        refine le_antisymm ?_ (le_infDist fun b hb => ?_)
        · have := infDist_le (w := w) U (zero_mem l); simpa [hU] using this
        · have := hA.2.2 0 hj b hb; simpa using this
      have := h2 E U a j (hI l E hE) (hlE a hA.1) (by rw [hdU, one_pow]; exact hlt)
        (fun i hi b hb => by
          rw [hdU, one_pow]
          refine le_trans ?_ (infDist_le _ hb)
          rw [hd]; exact le_infDist fun c hc => by have := hA.2.2 i hi c hc; simpa using this)
        r hr0 (fun i => hlE _ (hr i).1) hdeg τ hτ0
      rwa [hdU] at this
  have hrc : ∀ i, w (r.coeff i) < 1 := fun i => (valuation_coeff_le_eval_of_roots_far hU.le hroots i).trans_lt hrU
  let Ψ' := Ψ ∪ Q.support.image Q.coeff ∪ r.support.image r.coeff
  have hΨ' : ∀ b ∈ Ψ', b ∈ l ∧ b ≠ 0 := by
    intro b hb
    simp only [Ψ', Finset.mem_union, Finset.mem_image, mem_support_iff] at hb
    rcases hb with (hb | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
    · exact hΨ b hb
    · exact ⟨(hQ i).1, hi⟩
    · exact ⟨(hr i).1, hi⟩
  obtain ⟨C, hG, β, hβ, hβw, hfβ⟩ := hO K hK A hAff Ψ' hΨ'
  have hCoeffAdapted : ∀ i, Q.coeff i ≠ 0 → C.IsAdaptedMonomial (Q.coeff i) := fun i hi => hG.2.1 _
    (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, mem_support_iff.2 hi, rfl⟩)))
  have hSr : ∀ i, r.coeff i ≠ 0 → C.IsAdaptedMonomial (r.coeff i) := fun i hi => hG.2.1 _
    (Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, mem_support_iff.2 hi, rfl⟩))
  obtain ⟨C', hG', hSβ, hle, -, hF, hB'⟩ := exists_isGoodChart_isAdaptedMonomial_of_isMonomial hR hG hβ
  refine ⟨C', isGoodChart_of_subset hG' (fun b hb => Finset.mem_union_left _ (Finset.mem_union_left _ hb)),
    hB' _ _ ⟨β, hβ, hβw, hfβ⟩, ?_⟩
  have hUR : U ∈ C.R := mem_localRing_of_isGoodChart hG
  have hβ0 : β ≠ 0 := MonomialChart.IsMonomial.ne_zero hβ
  have hβF : C'.IsMultipleOfFullMonomial β := hSβ.2.2 (by simpa using hβw)
  have hfF : C'.IsMultipleOfFullMonomial (U ^ p ^ j - a) := by
    rw [← div_mul_cancel₀ (U ^ p ^ j - a) hβ0]; exact MonomialChart.IsMultipleOfFullMonomial.mul_left (hle hfβ) hβF
  have hQR : Q.eval U ∈ C.R := eval_mem_subalgebra (coeff_mem_localRing hCoeffAdapted fun i => (hQ i).2) hUR
  have hrF : C.IsMultipleOfFullMonomial (r.eval U) := isMultipleOfFullMonomial_eval (coeff_isMultipleOfFullMonomial hSr hrc) hUR
  rw [hev, mul_comm]
  exact MonomialChart.IsMultipleOfFullMonomial.add (MonomialChart.IsMultipleOfFullMonomial.mul_left (hle hQR) hfF) (hF _ hrF)

theorem existsGoodChartMemMultiple_of_existsGoodChart_taylor (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) (hR : ToricRefinement k Ω w) {l : IntermediateField k Ω} {U : Ω}
    {ψ : Polynomial Ω} {a : Ω} {ρ : ℝ≥0} (ha : a ∈ l) (hUa : w (U - a) < ρ) (hρ : ρ ≤ w U)
    (hU1 : w U ≤ 1) (hO : ExistsGoodChart w l (U - a) (taylor a ψ)) : ExistsGoodChartMemMultiple w l U ψ (U - a) ρ := by
  classical
  intro K hK A hAff Ψ hΨ
  have hlt : w (U - a) < w U := hUa.trans_le hρ
  have hwa : w a = w U := by
    have e : a = U - (U - a) := by ring
    rw [e]; exact Valuation.map_sub_eq_of_lt_left _ hlt
  have ha0 : a ≠ 0 := by
    rintro rfl; rw [sub_zero] at hlt; exact lt_irrefl _ hlt
  obtain ⟨g, hg, d, hd, hgd⟩ := (hAff.2.2 a).1 ha
  have hd0 : d ≠ 0 := by rintro rfl; rw [div_zero] at hgd; exact ha0 hgd
  let A' := A ⊔ Algebra.adjoin k ((({a} : Finset Ω)) : Set Ω)
  have hA'0 := hAff.sup_adjoin hw {a} (by simpa using hwa.le.trans hU1)
  have hl : l ⊔ IntermediateField.adjoin k (({a} : Finset Ω) : Set Ω) = l := by
    rw [Finset.coe_singleton]; exact sup_eq_left.2 ((adjoin_simple_le_iff).2 ha)
  have hA' : IsAffineModel w l A' := by rw [← hl]; exact hA'0
  have hK' : K = l ⊔ k⟮U - a⟯ := by
    rw [hK]
    apply le_antisymm
    · refine sup_le le_sup_left ((adjoin_simple_le_iff).2 ?_)
      have := add_mem ((le_sup_right : k⟮U - a⟯ ≤ l ⊔ k⟮U - a⟯) (mem_adjoin_simple_self k (U - a)))
        ((le_sup_left : l ≤ l ⊔ k⟮U - a⟯) ha)
      rwa [sub_add_cancel] at this
    · refine sup_le le_sup_left ((adjoin_simple_le_iff).2 ?_)
      exact sub_mem ((le_sup_right : k⟮U⟯ ≤ _) (mem_adjoin_simple_self k _)) ((le_sup_left : l ≤ _) ha)
  let Ψ' := Ψ ∪ {a, d}
  have haΨ : a ∈ Ψ' := Finset.mem_union_right _ (by simp)
  have hdΨ : d ∈ Ψ' := Finset.mem_union_right _ (by simp)
  have hΨ' : ∀ b ∈ Ψ', b ∈ l ∧ b ≠ 0 := by
    intro b hb
    rcases Finset.mem_union.1 hb with hb | hb
    · exact hΨ b hb
    · rcases Finset.mem_insert.1 hb with rfl | hb
      · exact ⟨ha, ha0⟩
      · rw [Finset.mem_singleton.1 hb]; exact ⟨hAff.le_toSubalgebra hd, hd0⟩
  obtain ⟨C, hG, -⟩ := hO K hK' A' hA' Ψ' hΨ'
  obtain ⟨β₁, hβ₁, hβ₁w, hβ₁R⟩ := hG.2.2.2 (hUa.trans_le (hρ.trans hU1))
  have hMa : C.IsMonomial a := (hG.2.1 a haΨ).1
  obtain ⟨C', hG', hSγ, hle, hSe, -, hB'⟩ := exists_isGoodChart_isAdaptedMonomial_of_isMonomial hR hG (MonomialChart.IsMonomial.div hβ₁ hMa)
  have hSa : C'.IsAdaptedMonomial a := hSe _ (hG.2.1 a haΨ)
  have hSd : C'.IsAdaptedMonomial d := hSe _ (hG.2.1 d hdΨ)
  have hβ₁0 : β₁ ≠ 0 := MonomialChart.IsMonomial.ne_zero hβ₁
  have hR' : A' ⊔ Algebra.adjoin k {U - a} ≤ C'.R := hG'.1.1
  have hAR : A ≤ C'.R := fun x hx => hR' ((le_sup_left : A' ≤ _) ((le_sup_left : A ≤ A') hx))
  have haR : a ∈ C'.R := hR' ((le_sup_left : A' ≤ _) ((le_sup_right : _ ≤ A')
    (Algebra.subset_adjoin (by simp))))
  have hUaR : U - a ∈ C'.R := hR' ((le_sup_right : Algebra.adjoin k {U - a} ≤ _)
    (Algebra.subset_adjoin rfl))
  have hUR : U ∈ C'.R := by
    have := add_mem hUaR haR; rwa [sub_add_cancel] at this
  let B := A ⊔ Algebra.adjoin k {U}
  have hBR : B ≤ C'.R := sup_le hAR (Algebra.adjoin_le (by simpa using hUR))
  let S : Subalgebra k Ω :=
    { carrier := {f | C'.HasMonomialDenominator B f}
      mul_mem' := fun hf hg => MonomialChart.HasMonomialDenominator.mul hf hg
      add_mem' := fun hf hg => MonomialChart.HasMonomialDenominator.add hf hg
      algebraMap_mem' := fun c => MonomialChart.HasMonomialDenominator.of_mem (B.algebraMap_mem c) }
  have hBS : B ≤ S := fun x hx => MonomialChart.HasMonomialDenominator.of_mem hx
  have haS : a ∈ S := ⟨d, (le_sup_left : A ≤ B) hd, hSd.1, by
    rw [hgd, div_mul_cancel₀ g hd0]; exact (le_sup_left : A ≤ B) hg⟩
  have hUS : U ∈ S := hBS ((le_sup_right : Algebra.adjoin k {U} ≤ B) (Algebra.subset_adjoin rfl))
  have hA'S : A' ⊔ Algebra.adjoin k {U - a} ≤ S := by
    refine sup_le (sup_le (fun x hx => hBS ((le_sup_left : A ≤ B) hx)) (Algebra.adjoin_le ?_))
      (Algebra.adjoin_le ?_)
    · simpa using haS
    · simpa using sub_mem hUS haS
  refine ⟨C', ⟨MonomialChart.HasMonomialDenominatorsOver.of_hasMonomialDenominator hG'.1 hBR fun x hx => hA'S hx, fun b hb => hG'.2.1 b
    (Finset.mem_union_left _ hb), ?_, fun _ => ⟨a, hSa.1, hwa, ?_⟩⟩,
    hB' _ _ ⟨β₁, hβ₁, hβ₁w ▸ hUa, hβ₁R⟩⟩
  · have := hG'.2.2.1; rwa [taylor_eval, sub_add_cancel] at this
  · have hγ1 : w (β₁ / a) ≤ 1 := by
      rw [map_div₀, hβ₁w, hwa]; exact div_le_one_of_le₀ hlt.le zero_le
    have hγR : β₁ / a ∈ C'.R := hSγ.2.1 hγ1
    have e : U / a = 1 + (U - a) / β₁ * (β₁ / a) := by field_simp; ring
    rw [e]; exact add_mem (one_mem _) (mul_mem (hle hβ₁R) hγR)

end Desingularization.SemistableReduction.GoodCharts.GoodCharts

namespace Desingularization.SemistableReduction.GoodCharts
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.GoodCharts.GoodCharts

theorem smallFactorAndRecentring_of_toricRefinement {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    {p : ℕ} [Desingularization.PerfectBaseField k] [Fact p.Prime] [CharP k p] [IsAlgClosed Ω] (hw : ImmediateExtensions.IsTrivialOnBase k Ω w)
    (hR : ToricRefinement k Ω w) (hB : ImmediateExtensions.HenselizationIsImmediateIdempotent k Ω w) (hI : ImmediateExtensions.HenselizationIsConjugateIsometric k Ω w) (h2 : ImmediateExtensions.InfDistLeRootOfPPowApprox k Ω w p) :
    SmallFactorAndRecentring k Ω w p := by
  intro l U ψ
  refine ⟨fun hU h0 => existsGoodChartSmall_of_existsGoodChart hR hU h0, fun a j ρ _ hA hc hO => ?_,
    fun a ρ ha h1 h2' h3 h0 => existsGoodChartMemMultiple_of_existsGoodChart_taylor hw hR ha h1 h2' h3 h0⟩
  rcases hc with hU | ⟨hU, rfl⟩
  · exact existsGoodChartMemMultipleSmall_of_lt_one hR hU hO
  · exact existsGoodChartMemMultipleSmall_of_isMinimalPowApprox hR hB hI h2 hU hA hO

end Desingularization.SemistableReduction.GoodCharts
