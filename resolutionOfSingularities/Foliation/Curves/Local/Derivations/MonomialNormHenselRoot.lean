import Foliation.Curves.Local.Derivations.LocalDerivationStatements

namespace Foliation.Curves.Local.Derivations
open Polynomial

universe u
variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

section xpow
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem xpow_zero_of_isMonomialFrame (hF : F.IsMonomialFrame) : F.valuePow 0 = 1 := by
  have h := hF.valuePow_add 0 (divisibleValueGroup K).zero_mem 0 (divisibleValueGroup K).zero_mem
  have hne := hF.valuePow_ne_zero 0 (divisibleValueGroup K).zero_mem
  simp only [add_zero] at h
  exact mul_left_cancel₀ hne (h.symm.trans (mul_one _).symm)

theorem xpow_neg_of_mem_divisibleValueGroup (hF : F.IsMonomialFrame) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) :
    F.valuePow (-γ) = (F.valuePow γ)⁻¹ := by
  have h := hF.valuePow_add γ hγ (-γ) ((divisibleValueGroup K).neg_mem hγ)
  rw [add_neg_cancel, xpow_zero_of_isMonomialFrame hF] at h
  exact (eq_inv_of_mul_eq_one_right h.symm)

theorem xpow_sub_of_mem_divisibleValueGroup (hF : F.IsMonomialFrame) {γ δ : ℝ} (hγ : γ ∈ divisibleValueGroup K) (hδ : δ ∈ divisibleValueGroup K) :
    F.valuePow (γ - δ) = F.valuePow γ * (F.valuePow δ)⁻¹ := by
  rw [sub_eq_add_neg, hF.valuePow_add γ hγ (-δ) ((divisibleValueGroup K).neg_mem hδ), xpow_neg_of_mem_divisibleValueGroup hF hδ]

theorem norm_xpow_eq_exp_neg' (hF : F.IsMonomialFrame) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) :
    ‖F.valuePow γ‖ = Real.exp (-γ) := by
  have h1 := hF.addValReal_valuePow γ hγ
  unfold addValReal at h1
  have hpos : 0 < ‖F.valuePow γ‖ := norm_pos_iff.2 (hF.valuePow_ne_zero γ hγ)
  rw [show -γ = Real.log ‖F.valuePow γ‖ by linarith, Real.exp_log hpos]

theorem norm_xpow_lt_one_of_pos (hF : F.IsMonomialFrame) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) (hpos : 0 < γ) :
    ‖F.valuePow γ‖ < 1 := by
  rw [norm_xpow_eq_exp_neg' hF hγ]; exact Real.exp_lt_one_iff.2 (by linarith)

theorem norm_xpow_le_one_of_nonneg (hF : F.IsMonomialFrame) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) (hpos : 0 ≤ γ) :
    ‖F.valuePow γ‖ ≤ 1 := by
  rw [norm_xpow_eq_exp_neg' hF hγ]; exact Real.exp_le_one_iff.2 (by linarith)

end xpow

section ultra
variable [IsUltrametricDist Ω]

theorem norm_finset_sum_lt_one {ι : Type*} (s : Finset ι) (f : ι → Ω) (h : ∀ i ∈ s, ‖f i‖ < 1) :
    ‖∑ i ∈ s, f i‖ < 1 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hs f
    exact lt_of_le_of_lt hle (h i hi)

theorem norm_finset_sum_le_one {ι : Type*} (s : Finset ι) (f : ι → Ω) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ‖∑ i ∈ s, f i‖ ≤ 1 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hs f
    exact le_trans hle (h i hi)

theorem norm_add_eq_one_of_norm_lt_one {a b : Ω} (ha : ‖a‖ = 1) (hb : ‖b‖ < 1) : ‖a + b‖ = 1 := by
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [ha]; exact hb.ne'), ha]
  exact max_eq_left hb.le

theorem hensel_root_unique_of_norm_lt_one (G : Polynomial Ω) (hG : ∀ i, ‖G.coeff i‖ ≤ 1) (h1 : ‖G.coeff 1‖ = 1) {a b : Ω}
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hra : G.IsRoot a) (hrb : G.IsRoot b) : a = b := by
  by_contra hab
  set N := G.natDegree + 1 with hN
  have hdeg : 1 ≤ G.natDegree := by
    by_contra h0
    push Not at h0
    have : G.coeff 1 = 0 := G.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [this, norm_zero] at h1; exact zero_ne_one h1
  let gs : ℕ → Ω := fun i => ∑ j ∈ Finset.range i, a ^ j * b ^ (i - 1 - j)
  have hgs : ∀ i, a ^ i - b ^ i = gs i * (a - b) := fun i => (geom_sum₂_mul a b i).symm
  have hdiff : G.eval a - G.eval b = (∑ i ∈ Finset.range N, G.coeff i * gs i) * (a - b) := by
    rw [eval_eq_sum_range, eval_eq_sum_range, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_sub, hgs, mul_assoc]
  have hra' : G.eval a = 0 := hra
  have hrb' : G.eval b = 0 := hrb
  rw [hra', hrb', sub_zero] at hdiff
  have hH : (∑ i ∈ Finset.range N, G.coeff i * gs i) = 0 := by
    rcases mul_eq_zero.1 hdiff.symm with h | h
    · exact h
    · exact absurd (sub_eq_zero.1 h) hab
  have h1mem : 1 ∈ Finset.range N := Finset.mem_range.2 (by omega)
  rw [← Finset.add_sum_erase _ _ h1mem] at hH
  have hgs1 : gs 1 = 1 := by simp [gs]
  have hrest : ‖∑ i ∈ (Finset.range N).erase 1, G.coeff i * gs i‖ < 1 := by
    apply norm_finset_sum_lt_one
    intro i hi
    have hi1 : i ≠ 1 := Finset.ne_of_mem_erase hi
    rw [norm_mul]
    have hgi : ‖gs i‖ < 1 := by
      rcases Nat.lt_or_ge i 2 with hi2 | hi2
      · have : i = 0 := by omega
        subst this; simp [gs]
      · apply norm_finset_sum_lt_one
        intro j hj
        rw [Finset.mem_range] at hj
        rw [norm_mul, norm_pow, norm_pow]
        have ha1 : ‖a‖ ≤ 1 := ha.le
        have hb1 : ‖b‖ ≤ 1 := hb.le
        rcases Nat.eq_zero_or_pos j with hj0 | hj0
        · subst hj0
          simp only [pow_zero, one_mul]
          exact pow_lt_one₀ (norm_nonneg _) hb (by omega)
        · calc ‖a‖ ^ j * ‖b‖ ^ (i - 1 - j) ≤ ‖a‖ ^ j * 1 :=
                mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hb1) (by positivity)
            _ < 1 := by rw [mul_one]; exact pow_lt_one₀ (norm_nonneg _) ha (by omega)
    calc ‖G.coeff i‖ * ‖gs i‖ ≤ 1 * ‖gs i‖ := mul_le_mul_of_nonneg_right (hG i) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hgi
  have := norm_add_eq_one_of_norm_lt_one (a := G.coeff 1 * gs 1) (by rw [hgs1, mul_one, h1]) hrest
  rw [hH, norm_zero] at this
  exact zero_ne_one this

end ultra

section hens
variable [IsUltrametricDist Ω]

def unitBallSubalgebra (htriv : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1) : Subalgebra k Ω where
  carrier := {a | ‖a‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, norm_mul] at *
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    exact (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  algebraMap_mem' c := htriv c

theorem isDominatedHenselianSubring_unitBallSubalgebra (hac : IsAlgClosed Ω) (htriv : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1) :
    IsDominatedHenselianSubring (unitBallSubalgebra htriv) := by
  refine ⟨⟨fun h hh => hh, fun h hh h1 => ?_⟩, fun G hG hc hc0 hc1 => ?_⟩
  · show ‖h⁻¹‖ ≤ 1
    rw [norm_inv, h1, inv_one]
  · have hspl : Splits G := IsAlgClosed.splits G
    have hprod := hspl.coeff_zero_eq_prod_roots_of_monic hG
    by_contra hno
    push Not at hno
    have hall : ∀ x ∈ G.roots, 1 ≤ ‖x‖ := by
      intro x hx
      by_contra hlt
      push Not at hlt
      exact absurd (hno x hlt.le (isRoot_of_mem_roots hx)) (not_le.2 hlt)
    have key : ∀ s : Multiset Ω, (∀ x ∈ s, 1 ≤ ‖x‖) → 1 ≤ ‖s.prod‖ := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        intro hs
        rw [Multiset.prod_cons, norm_mul]
        have h1 := hs a (Multiset.mem_cons_self a s)
        have h2 := ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
        nlinarith
    have := key _ hall
    rw [hprod, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at hc0
    linarith

theorem subset_henselizationIn_self (C : Set Ω) : C ⊆ henselizationIn k C := by
  intro c hc
  exact Algebra.mem_sInf.2 fun H hH => hH.1 hc

theorem henselizationIn_le_of_subset_of_isDominatedHenselianSubring {C : Set Ω} {H : Subalgebra k Ω} (hC : C ⊆ H) (hH : IsDominatedHenselianSubring H) :
    henselizationIn k C ≤ H :=
  sInf_le ⟨hC, hH⟩

theorem henselizationIn_monotone {C D : Set Ω} (h : C ⊆ D) : henselizationIn k C ≤ henselizationIn k D :=
  sInf_le_sInf fun _ hH => ⟨h.trans hH.1, hH.2⟩

theorem isDominatedHenselianSubring_henselizationIn_of_norm_le_one (hac : IsAlgClosed Ω) (htriv : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1)
    (C : Set Ω) (hC : ∀ c ∈ C, ‖c‖ ≤ 1) : IsDominatedHenselianSubring (henselizationIn k C) := by
  have hOO : unitBallSubalgebra htriv ∈ {H : Subalgebra k Ω | C ⊆ H ∧ IsDominatedHenselianSubring H} :=
    ⟨fun c hc => hC c hc, isDominatedHenselianSubring_unitBallSubalgebra hac htriv⟩
  have hle1 : ∀ h ∈ henselizationIn k C, ‖h‖ ≤ 1 := fun h hh => Algebra.mem_sInf.1 hh _ hOO
  refine ⟨⟨hle1, fun h hh h1 => Algebra.mem_sInf.2 fun H hH => hH.2.1.2 h
    (Algebra.mem_sInf.1 hh H hH) h1⟩, fun G hG hc hc0 hc1 => ?_⟩
  obtain ⟨η, hηO, hηr, hη1⟩ := (isDominatedHenselianSubring_unitBallSubalgebra hac htriv).2 G hG
    (fun i => Algebra.mem_sInf.1 (hc i) _ hOO) hc0 hc1
  refine ⟨η, Algebra.mem_sInf.2 fun H hH => ?_, hηr, hη1⟩
  obtain ⟨η', hη'H, hη'r, hη'1⟩ := hH.2.2 G hG (fun i => Algebra.mem_sInf.1 (hc i) H hH) hc0 hc1
  have := hensel_root_unique_of_norm_lt_one G (fun i => hle1 _ (hc i)) hc1 hη'1 hη1 hη'r hηr
  rw [← this]; exact hη'H

end hens

section intclosed
variable [IsUltrametricDist Ω]

def integerSubalgebraOfField (L : IntermediateField k Ω) (htriv : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1) :
    Subalgebra k Ω where
  carrier := normLeOneIn L
  mul_mem' {a b} ha hb := ⟨L.mul_mem ha.1 hb.1, by
    rw [norm_mul]; exact mul_le_one₀ ha.2 (norm_nonneg _) hb.2⟩
  one_mem' := ⟨L.one_mem, by simp⟩
  add_mem' {a b} ha hb := ⟨L.add_mem ha.1 hb.1,
    (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha.2 hb.2)⟩
  zero_mem' := ⟨L.zero_mem, by simp⟩
  algebraMap_mem' c := ⟨L.algebraMap_mem c, htriv c⟩

theorem coe_integerSubalgebraOfField (L : IntermediateField k Ω) (htriv : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1) :
    ((integerSubalgebraOfField L htriv : Subalgebra k Ω) : Set Ω) = normLeOneIn L := rfl

def integerSubalgebraOfFieldInclusion (L : IntermediateField k Ω) (htriv : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1) :
    integerSubalgebraOfField L htriv →+* L where
  toFun a := ⟨(a : Ω), a.2.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem isIntegrallyClosed_integerSubalgebraOfField (L : IntermediateField k Ω)
    (htriv : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1) : IsIntegrallyClosed (integerSubalgebraOfField L htriv) := by
  let _ : Algebra (integerSubalgebraOfField L htriv) L := (integerSubalgebraOfFieldInclusion L htriv).toAlgebra
  let v : Valuation L NNReal := (NormedField.valuation (K := Ω)).comap (algebraMap L Ω)
  have hv : Valuation.Integers v (integerSubalgebraOfField L htriv) := by
    refine ⟨?_, ?_, ?_⟩
    · intro a b hab
      apply Subtype.ext
      have := congrArg (fun z : L => (z : Ω)) hab
      exact this
    · intro a
      show ‖((a : Ω))‖₊ ≤ 1
      have := a.2.2
      exact_mod_cast this
    · intro r hr
      have hr' : ‖(r : Ω)‖₊ ≤ 1 := hr
      refine ⟨⟨(r : Ω), r.2, by exact_mod_cast hr'⟩, ?_⟩
      rfl
  exact hv.isIntegrallyClosed

end intclosed

end Foliation.Curves.Local.Derivations
