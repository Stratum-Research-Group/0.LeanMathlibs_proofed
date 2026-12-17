import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ThickGroundChange
import Desingularization.LogResolution.AbhyankarInequality.HenselizationBasicProperties
import Desingularization.LogResolution.AbhyankarInequality.IsometricConjugates
import Desingularization.LogResolution.AbhyankarInequality.HenselNewton
import Desingularization.LogResolution.AbhyankarInequality.TermSums
import Desingularization.LogResolution.AbhyankarInequality.ArtinSchreierSubextension
import Desingularization.LogResolution.AbhyankarInequality.MonomialNoImmediateInseparable
import Desingularization.LogResolution.AbhyankarInequality.MonomialNoImmediateSeparable
open scoped NNReal IntermediateField
open IntermediateField

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.LeadingMonomial
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

private theorem valuation_le_one_of_isIntegral {κ' : Subfield Ω} (htv : IsTriviallyValued w κ') {z : Ω} (hz : IsIntegral κ' z) : w z ≤ 1 := by
  classical
  by_contra h
  push_neg at h
  set P := minpoly κ' z with hP
  have hm : P.Monic := minpoly.monic hz
  have h0 : Polynomial.aeval z P = 0 := minpoly.aeval κ' z
  set n := P.natDegree
  rw [hm.as_sum, map_add, map_sum] at h0
  simp only [map_pow, Polynomial.aeval_X, map_mul, Polynomial.aeval_C] at h0
  have hlt : w (∑ i ∈ Finset.range n, algebraMap κ' Ω (P.coeff i) * z ^ i) < w z ^ n := by
    apply Valuation.map_sum_lt
    · exact pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one h))
    · intro i hi
      rw [map_mul, map_pow]
      have hc : w (algebraMap κ' Ω (P.coeff i)) ≤ 1 := by
        by_cases hc0 : (algebraMap κ' Ω (P.coeff i)) = 0
        · rw [hc0, map_zero]; exact zero_le_one
        · exact (htv (P.coeff i) hc0).le
      calc w (algebraMap κ' Ω (P.coeff i)) * w z ^ i ≤ 1 * w z ^ i := by gcongr
        _ = w z ^ i := one_mul _
        _ < w z ^ n := pow_lt_pow_right₀ h (Finset.mem_range.1 hi)
  have he : z ^ n = -(∑ i ∈ Finset.range n, algebraMap κ' Ω (P.coeff i) * z ^ i) := eq_neg_of_add_eq_zero_left h0
  have := congrArg w he
  rw [Valuation.map_neg, map_pow] at this
  exact absurd this (ne_of_gt hlt)

private theorem valuation_eq_one_of_isIntegral {κ' : Subfield Ω} (htv : IsTriviallyValued w κ') {z : Ω} (hz : IsIntegral κ' z) (h0 : z ≠ 0) :
    w z = 1 := by
  have h1 := valuation_le_one_of_isIntegral htv hz
  have hzi : IsIntegral κ' z⁻¹ := (hz.isAlgebraic.inv).isIntegral
  have h2 := valuation_le_one_of_isIntegral htv hzi
  rw [map_inv₀] at h2
  have hw0 : w z ≠ 0 := (Valuation.ne_zero_iff w).2 h0
  have : 1 ≤ w z := by
    by_contra hh; push_neg at hh
    have : 1 < (w z)⁻¹ := one_lt_inv₀ (pos_iff_ne_zero.2 hw0) |>.2 hh
    exact absurd h2 (not_le.2 this)
  exact le_antisymm h1 this

private theorem exists_leadingMonomial_aeval {κ' : Subfield Ω} (htv : IsTriviallyValued w κ') {r : ℕ} {x : Fin r → Ω} (hx : Desingularization.MultiplicativelyIndependentValues w x)
    (P : MvPolynomial (Fin r) κ') (hP : MvPolynomial.aeval x P ≠ 0) :
    ∃ c : κ', (c : Ω) ≠ 0 ∧ ∃ m : Fin r → ℕ,
      w (MvPolynomial.aeval x P - c * ∏ i, x i ^ m i) < w (MvPolynomial.aeval x P) := by
  classical
  set f : (Fin r →₀ ℕ) → Ω := fun m => ((P.coeff m : κ') : Ω) * ∏ i, x i ^ m i with hf
  have hsum : MvPolynomial.aeval x P = ∑ m ∈ P.support, f m := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]; refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]; rfl
  have hne : P.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro h; apply hP; rw [hsum, h, Finset.sum_empty]
  obtain ⟨m0, hm0, hmax⟩ := Finset.exists_max_image P.support (fun m => w (f m)) hne
  have hxw : ∀ i, w (x i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).2 (hx.1 i)
  have hwf : ∀ m ∈ P.support, w (f m) = ∏ i, w (x i) ^ m i := by
    intro m hm
    have hc : ((P.coeff m : κ') : Ω) ≠ 0 := by
      rw [MvPolynomial.mem_support_iff] at hm; exact_mod_cast hm
    simp only [hf, map_mul, map_prod, map_pow, htv _ hc, one_mul]
  have hf0 : w (f m0) ≠ 0 := by
    rw [hwf m0 hm0]; exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hxw i)
  have hstrict : ∀ m ∈ P.support.erase m0, w (f m) < w (f m0) := by
    intro m hm
    obtain ⟨hmm0, hm⟩ := Finset.mem_erase.1 hm
    refine lt_of_le_of_ne (hmax m hm) fun heq => hmm0 ?_
    rw [hwf m hm, hwf m0 hm0] at heq
    have h1 : ∏ i, w (x i) ^ (((m i : ℕ) : ℤ) - ((m0 i : ℕ) : ℤ)) = 1 := by
      simp only [zpow_sub₀ (hxw _), zpow_natCast]
      rw [Finset.prod_div_distrib, heq, div_self]
      exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hxw i)
    have h2 := hx.2 _ h1
    ext i
    have := congrFun h2 i
    simp only [Pi.zero_apply] at this
    omega
  have hrest : MvPolynomial.aeval x P - f m0 = ∑ m ∈ P.support.erase m0, f m := by
    rw [hsum, ← Finset.add_sum_erase _ _ hm0]; ring
  have hlt : w (MvPolynomial.aeval x P - f m0) < w (f m0) := by
    rw [hrest]; exact Valuation.map_sum_lt _ hf0 hstrict
  have hweq : w (MvPolynomial.aeval x P) = w (f m0) := by
    have : MvPolynomial.aeval x P = f m0 + (MvPolynomial.aeval x P - f m0) := by ring
    rw [this]; exact Valuation.map_add_eq_of_lt_left _ hlt
  refine ⟨P.coeff m0, ?_, m0, ?_⟩
  · rw [MvPolynomial.mem_support_iff] at hm0; exact_mod_cast hm0
  · rw [hweq]; exact hlt

private theorem exists_leadingMonomial_of_mem_adjoin {κ' : Subfield Ω} (htv : IsTriviallyValued w κ') {r : ℕ} {x : Fin r → Ω} (hx : Desingularization.MultiplicativelyIndependentValues w x)
    {c : Ω} (hc : c ∈ IntermediateField.adjoin κ' (Set.range x)) (hc0 : c ≠ 0) :
    ∃ c0 : κ', (c0 : Ω) ≠ 0 ∧ ∃ a : Fin r → ℤ, w (c - c0 * ∏ i, x i ^ a i) < w c := by
  classical
  obtain ⟨A, hA, B, hB, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hc
  rw [Algebra.adjoin_range_eq_range_aeval] at hA hB
  obtain ⟨P, rfl⟩ := hA
  obtain ⟨Q, rfl⟩ := hB
  set a := MvPolynomial.aeval x P
  set b := MvPolynomial.aeval x Q
  change a / b ≠ 0 at hc0
  change ∃ c0 : κ', (c0 : Ω) ≠ 0 ∧ ∃ e : Fin r → ℤ, w (a / b - c0 * ∏ i, x i ^ e i) < w (a / b)
  have ha0 : a ≠ 0 := fun h => hc0 (by rw [h, zero_div])
  have hb0 : b ≠ 0 := fun h => hc0 (by rw [h, div_zero])
  obtain ⟨ca, hca, ma, hla⟩ := exists_leadingMonomial_aeval htv hx P ha0
  obtain ⟨cb, hcb, mb, hlb⟩ := exists_leadingMonomial_aeval htv hx Q hb0
  have hxz : ∀ i, x i ≠ 0 := hx.1
  set ta : Ω := ca * ∏ i, x i ^ ma i
  set tb : Ω := cb * ∏ i, x i ^ mb i
  have hwa : w ta = w a := Valuation.map_eq_of_sub_lt w (by rw [Valuation.map_sub_swap]; exact hla)
  have hwb : w tb = w b := Valuation.map_eq_of_sub_lt w (by rw [Valuation.map_sub_swap]; exact hlb)
  have hwb0 : w b ≠ 0 := (Valuation.ne_zero_iff w).2 hb0
  have htb0 : tb ≠ 0 := fun h => hwb0 (by rw [← hwb, h, map_zero])
  refine ⟨ca / cb, ?_, fun i => ((ma i : ℕ) : ℤ) - ((mb i : ℕ) : ℤ), ?_⟩
  · rw [Subfield.coe_div]; exact div_ne_zero hca hcb
  have ht : ((ca / cb : κ') : Ω) * ∏ i, x i ^ (((ma i : ℕ) : ℤ) - ((mb i : ℕ) : ℤ)) = ta / tb := by
    simp only [zpow_sub₀ (hxz _), zpow_natCast]
    rw [Finset.prod_div_distrib, Subfield.coe_div, div_mul_div_comm]
  rw [ht, div_sub_div _ _ hb0 htb0, map_div₀, map_div₀, map_mul]
  have hnum : w (a * tb - b * ta) < w a * w b := by
    have e : a * tb - b * ta = (a - ta) * tb + ta * (tb - b) := by ring
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · rw [map_mul, hwb]; exact mul_lt_mul_of_pos_right hla (pos_iff_ne_zero.2 hwb0)
    · rw [map_mul, hwa, Valuation.map_sub_swap]
      have ha0' : w a ≠ 0 := (Valuation.ne_zero_iff w).2 ha0
      exact mul_lt_mul_of_pos_left hlb (pos_iff_ne_zero.2 ha0')
  rw [hwb]
  calc w (a * tb - b * ta) / (w b * w b) < w a * w b / (w b * w b) :=
        div_lt_div_of_pos_right hnum (mul_pos (pos_iff_ne_zero.2 hwb0) (pos_iff_ne_zero.2 hwb0))
    _ = w a / w b := mul_div_mul_right _ _ hwb0

section
variable {κ' : Subfield Ω} (htv : IsTriviallyValued w κ') {r : ℕ} {x : Fin r → Ω} (hx : Desingularization.MultiplicativelyIndependentValues w x)
  {E : IntermediateField κ' Ω}
  (himm : ∀ a ∈ E, a ≠ 0 → ∃ c ∈ IntermediateField.adjoin κ' (Set.range x), w (a - c) < w a)
include htv hx himm

private theorem exists_leadingMonomial_of_mem {e : Ω} (he : e ∈ E) (he0 : e ≠ 0) :
    ∃ c0 : κ', (c0 : Ω) ≠ 0 ∧ ∃ α : Fin r → ℤ, w (e - c0 * ∏ i, x i ^ α i) < w e := by
  obtain ⟨c, hc, hec⟩ := himm e he he0
  have hwc : w c = w e := Valuation.map_eq_of_sub_lt w (by rw [Valuation.map_sub_swap]; exact hec)
  have hc0 : c ≠ 0 := by
    intro h; rw [h, map_zero] at hwc; exact he0 ((Valuation.zero_iff w).1 hwc.symm)
  obtain ⟨c0, hc0', α, hα⟩ := exists_leadingMonomial_of_mem_adjoin htv hx hc hc0
  refine ⟨c0, hc0', α, ?_⟩
  have e1 : e - c0 * ∏ i, x i ^ α i = (e - c) + (c - c0 * ∏ i, x i ^ α i) := by ring
  rw [e1]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hec (hwc ▸ hα))

private theorem exists_valuation_sub_lt_one_of_mem {u : Ω} (hu : u ∈ E) (hu1 : w u ≤ 1) : ∃ c0 : κ', w (u - c0) < 1 := by
  by_cases h : w u < 1
  · exact ⟨0, by simpa using h⟩
  have hu1' : w u = 1 := le_antisymm hu1 (not_lt.1 h)
  have hu0 : u ≠ 0 := by intro h0; rw [h0, map_zero] at hu1'; exact zero_ne_one hu1'
  obtain ⟨c0, hc0, α, hα⟩ := exists_leadingMonomial_of_mem htv hx himm hu hu0
  have hwt : w (c0 * ∏ i, x i ^ α i) = 1 := by
    rw [← hu1']; exact Valuation.map_eq_of_sub_lt w (by rw [Valuation.map_sub_swap]; exact hα)
  rw [map_mul, htv c0 hc0, one_mul, map_prod] at hwt
  simp only [map_zpow₀] at hwt
  have hα0 := hx.2 α hwt
  subst hα0
  refine ⟨c0, ?_⟩
  simpa [hu1'] using hα

private theorem valuation_le_sum_and_exists_leadingTerm (A : IntermediateField κ' Ω) (hA1 : ∀ z ∈ A, z ≠ 0 → w z = 1) {ι : Type*} [Fintype ι]
    (bs : ι → Ω) (hli : LinearIndependent κ' bs) (hbA : ∀ j, bs j ∈ A) (e : ι → Ω) (he : ∀ j, e j ∈ E) :
    (∀ j, w (e j) ≤ w (∑ j, bs j * e j)) ∧ (∑ j, bs j * e j ≠ 0 → ∃ γ ∈ A, γ ≠ 0 ∧ ∃ c0 : κ', (c0 : Ω) ≠ 0 ∧
      ∃ α : Fin r → ℤ, w (∑ j, bs j * e j - γ * (c0 * ∏ i, x i ^ α i)) < w (∑ j, bs j * e j)) := by
  classical
  by_cases hall : ∀ j, e j = 0
  · refine ⟨fun j => by rw [hall j, map_zero]; exact zero_le, fun h => absurd ?_ h⟩
    exact Finset.sum_eq_zero fun j _ => by rw [hall j, mul_zero]
  push_neg at hall
  obtain ⟨j1, hj1⟩ := hall
  obtain ⟨j0, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun j => w (e j)) ⟨j1, Finset.mem_univ _⟩
  have hM : w (e j0) ≠ 0 := by
    intro h
    have := hmax j1 (Finset.mem_univ _)
    rw [h] at this
    exact hj1 ((Valuation.zero_iff w).1 (le_antisymm this zero_le))
  have he0 : e j0 ≠ 0 := (Valuation.ne_zero_iff w).1 hM
  set u : ι → Ω := fun j => e j / e j0 with hu
  have huE : ∀ j, u j ∈ E := fun j => div_mem (he j) (he j0)
  have hu1 : ∀ j, w (u j) ≤ 1 := fun j => by
    simp only [hu, map_div₀]; exact div_le_one_of_le₀ (hmax j (Finset.mem_univ _)) zero_le
  choose c hc using fun j => exists_valuation_sub_lt_one_of_mem htv hx himm (huE j) (hu1 j)
  have hcj0 : (c j0 : Ω) ≠ 0 := by
    intro h
    have := hc j0
    rw [h, sub_zero, hu] at this
    simp only [div_self he0, map_one] at this
    exact lt_irrefl _ this
  set γ : Ω := ∑ j, bs j * (c j : Ω) with hγ
  have hγA : γ ∈ A := sum_mem fun j _ => mul_mem (hbA j) (A.algebraMap_mem (c j))
  have hγ0 : γ ≠ 0 := by
    intro h
    have h2 : ∑ j, c j • bs j = 0 := by
      rw [← h, hγ]; exact Finset.sum_congr rfl fun j _ => by rw [Algebra.smul_def, mul_comm]; rfl
    have := Fintype.linearIndependent_iff.1 hli c h2 j0
    exact hcj0 (by rw [this]; rfl)
  have hwγ : w γ = 1 := hA1 γ hγA hγ0
  set δ : Ω := ∑ j, bs j * (u j - c j) with hδ
  have hbs1 : ∀ j, w (bs j) ≤ 1 := fun j => by
    by_cases h : bs j = 0
    · rw [h, map_zero]; exact zero_le
    · exact (hA1 _ (hbA j) h).le
  have hδ1 : w δ < 1 := by
    apply Valuation.map_sum_lt _ one_ne_zero
    intro j _
    rw [map_mul]
    calc w (bs j) * w (u j - c j) ≤ 1 * w (u j - c j) := by gcongr; exact hbs1 j
      _ = w (u j - c j) := one_mul _
      _ < 1 := hc j
  have hsum : ∑ j, bs j * e j = e j0 * (γ + δ) := by
    rw [hγ, hδ, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hu]
    field_simp
    ring
  have hγδ : w (γ + δ) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [hwγ]; exact hδ1), hwγ]
  have hwa : w (∑ j, bs j * e j) = w (e j0) := by rw [hsum, map_mul, hγδ, mul_one]
  refine ⟨fun j => hwa ▸ hmax j (Finset.mem_univ _), fun _ => ?_⟩
  obtain ⟨c0, hc0, α, hα⟩ := exists_leadingMonomial_of_mem htv hx himm (he j0) he0
  refine ⟨γ, hγA, hγ0, c0, hc0, α, ?_⟩
  rw [hwa, hsum]
  have e1 : e j0 * (γ + δ) - γ * (c0 * ∏ i, x i ^ α i) =
      γ * (e j0 - c0 * ∏ i, x i ^ α i) + e j0 * δ := by ring
  rw [e1]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · rw [map_mul, hwγ, one_mul]; exact hα
  · rw [map_mul]
    calc w (e j0) * w δ < w (e j0) * 1 := mul_lt_mul_of_pos_left hδ1 (pos_iff_ne_zero.2 hM)
      _ = w (e j0) := mul_one _

end

private theorem exists_linearIndependent_expansion {κ' : Subfield Ω} (A : IntermediateField κ' Ω) {n : ℕ} (g : Fin n → Ω) (hg : ∀ i, g i ∈ A) :
    ∃ (m : ℕ) (bs : Fin m → Ω) (lam : Fin n → Fin m → κ'), LinearIndependent κ' bs ∧ (∀ j, bs j ∈ A) ∧
      ∀ i, g i = ∑ j, (lam i j : Ω) * bs j := by
  classical
  obtain ⟨b, hbsub, hspan, hli⟩ := exists_linearIndependent κ' (Set.range g)
  letI : Fintype b := ((Set.finite_range g).subset hbsub).fintype
  let eqv := Fintype.equivFin b
  have hmem : ∀ i, ∃ c : b → κ', ∑ j, c j • (j : Ω) = g i := fun i => by
    have : g i ∈ Submodule.span κ' (Set.range (Subtype.val : b → Ω)) := by
      rw [Subtype.range_coe, hspan]; exact Submodule.subset_span ⟨i, rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun κ').1 this
  choose c hc using hmem
  refine ⟨Fintype.card b, fun j => (eqv.symm j : Ω), fun i j => c i (eqv.symm j),
    hli.comp _ eqv.symm.injective, fun j => ?_, fun i => ?_⟩
  · obtain ⟨i, hi⟩ := hbsub (eqv.symm j).2
    show (eqv.symm j : Ω) ∈ A
    rw [← hi]; exact hg i
  · rw [← hc i, ← Equiv.sum_comp eqv.symm]
    exact Finset.sum_congr rfl fun j _ => by rw [Algebra.smul_def]; rfl

private theorem exists_sum_mul_of_mem_adjoin {κ' : Subfield Ω} (A : IntermediateField κ' Ω) (hAalg : ∀ z ∈ A, IsAlgebraic κ' z)
    (Φ : IntermediateField κ' Ω) {a : Ω} (ha : a ∈ IntermediateField.adjoin (↥A) (Φ : Set Ω)) :
    ∃ (n : ℕ) (g h : Fin n → Ω), (∀ i, g i ∈ A) ∧ (∀ i, h i ∈ Φ) ∧ a = ∑ i, g i * h i := by
  classical
  let X : IntermediateField Φ Ω := IntermediateField.adjoin Φ (A : Set Ω)
  have hXalg : X.toSubalgebra = Algebra.adjoin Φ (A : Set Ω) :=
    IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun z hz => (hAalg z hz).tower_top Φ
  let Y : IntermediateField A Ω :=
    X.toSubfield.toIntermediateField (fun c => IntermediateField.subset_adjoin Φ (A : Set Ω) c.2)
  have hle : IntermediateField.adjoin (↥A) (Φ : Set Ω) ≤ Y :=
    IntermediateField.adjoin_le_iff.2 fun z hz => X.algebraMap_mem (⟨z, hz⟩ : Φ)
  have haX : a ∈ X := hle ha
  have haS : a ∈ Algebra.adjoin Φ (A : Set Ω) := by rw [← hXalg]; exact haX
  have haSp : a ∈ Submodule.span Φ (A : Set Ω) := by
    have h1 : a ∈ Subalgebra.toSubmodule (Algebra.adjoin Φ (A : Set Ω)) := haS
    rw [Algebra.adjoin_eq_span] at h1
    refine Submodule.span_mono ?_ h1
    exact (Submonoid.closure_le (S := A.toSubfield.toSubmonoid)).2 (fun z hz => hz)
  obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.1 haSp
  refine ⟨n, fun i => g i, fun i => f i, fun i => (g i).2, fun i => (f i).2, ?_⟩
  rw [← hfg]
  exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, mul_comm]; rfl

private theorem isSeparable_of_algebraMap_comp {S T : Type*} [Field S] [Field T] [Algebra S Ω] [Algebra T Ω] (φ : S →+* T)
    (hφ : ∀ s, algebraMap T Ω (φ s) = algebraMap S Ω s) {a : Ω} (ha : IsSeparable S a) : IsSeparable T a := by
  refine Polynomial.Separable.of_dvd (Polynomial.Separable.map ha (f := φ)) (minpoly.dvd T a ?_)
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have : (algebraMap T Ω).comp φ = algebraMap S Ω := by ext s; exact hφ s
  rw [this, ← Polynomial.aeval_def, minpoly.aeval]

private theorem sum_mul_eq_sum_basis_mul {n m : ℕ} {κ' : Subfield Ω} (g h : Fin n → Ω) (bs : Fin m → Ω) (lam : Fin n → Fin m → κ')
    (hgl : ∀ i, g i = ∑ j, (lam i j : Ω) * bs j) :
    ∑ i, g i * h i = ∑ j, bs j * (∑ i, (lam i j : Ω) * h i) := by
  simp only [hgl, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.LeadingMonomial

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.LeadingMonomial Desingularization.LogResolution.Henselization Desingularization.LogResolution.Henselization.HenselizationField

variable (p : ℕ) [Fact p.Prime]

theorem immediateSeparableSubsetClosure : ImmediateSeparableSubsetClosure.{u} p := by
  intro Ω _ _ _ w _hc κ' htv r x' hxi M y hsep himm
  classical
  set K := IntermediateField.adjoin κ' (Set.range x') with hK
  set E := IntermediateField.adjoin κ' (Set.range x' ∪ Set.range y) with hE
  have hKE : K ≤ E := IntermediateField.adjoin.mono κ' _ _ Set.subset_union_left
  set A : IntermediateField κ' Ω := algebraicClosure κ' Ω with hAdef
  have hAalg : ∀ z ∈ A, IsAlgebraic κ' z := fun z hz => mem_algebraicClosure_iff.1 hz
  have hA1 : ∀ z ∈ A, z ≠ 0 → w z = 1 := fun z hz h0 => valuation_eq_one_of_isIntegral htv (hAalg z hz).isIntegral h0
  haveI : IsAlgClosed A := IsAlgClosure.isAlgClosed κ'
  haveI : CharP A p := (RingHom.charP_iff_charP (algebraMap A Ω) p).2 inferInstance
  have hw : Desingularization.LogResolution.Henselization.IsTrivialOn A Ω w := fun c hc => hA1 (algebraMap A Ω c) c.2 ((map_ne_zero _).2 hc)
  set κ₀ : IntermediateField A Ω := ⊥ with hκ₀def
  have hκ₀ : ∀ c ∈ κ₀, c ≠ 0 → w c = 1 := by
    intro c hc hc0
    obtain ⟨d, rfl⟩ := IntermediateField.mem_bot.1 hc
    exact hA1 _ d.2 hc0
  set G : IntermediateField A Ω := κ₀ ⊔ IntermediateField.adjoin A (Set.range x') with hG
  set F : IntermediateField A Ω := henselizationField w G with hF
  set M0 : IntermediateField A Ω := IntermediateField.adjoin A (E : Set Ω) with hM0
  set L : IntermediateField A Ω := F ⊔ IntermediateField.adjoin A (Set.range y) with hL
  have hAdjoinLe : G ≤ M0 := sup_le bot_le (IntermediateField.adjoin_le_iff.2 (by
    rintro z ⟨i, rfl⟩
    exact IntermediateField.subset_adjoin A _ (hKE (IntermediateField.subset_adjoin κ' _ ⟨i, rfl⟩))))
  have hLM : L ≤ henselizationField w M0 := sup_le
    (fun a ha => henselization_subset_of_subset w M0 (fun b hb => self_subset_henselization w M0 (hAdjoinLe hb)) ha)
    (IntermediateField.adjoin_le_iff.2 (by
      rintro z ⟨j, rfl⟩
      exact self_subset_henselization w M0 (IntermediateField.subset_adjoin A _
        (IntermediateField.subset_adjoin κ' _ (Or.inr ⟨j, rfl⟩)))))
  have hLeadM : ∀ a ∈ M0, a ≠ 0 → ∃ t ∈ Desingularization.LogResolution.Henselization.monomialTerms κ₀ x', w (a - t) < w a := by
    intro a ha ha0
    obtain ⟨n, g, h, hg, hh, rfl⟩ := exists_sum_mul_of_mem_adjoin A hAalg E ha
    obtain ⟨m, bs, lam, hli, hbA, hgl⟩ := exists_linearIndependent_expansion A g hg
    rw [sum_mul_eq_sum_basis_mul g h bs lam hgl] at ha0 ⊢
    obtain ⟨γ, hγA, hγ0, c0, hc0, α, hlt⟩ := (valuation_le_sum_and_exists_leadingTerm htv hxi himm A hA1 bs hli hbA _
      (fun j => sum_mem fun i _ => mul_mem (E.algebraMap_mem _) (hh i))).2 ha0
    refine ⟨γ * (c0 * ∏ i, x' i ^ α i), ⟨γ * c0, ?_, mul_ne_zero hγ0 hc0, α, by ring⟩, hlt⟩
    exact IntermediateField.mem_bot.2 ⟨⟨γ * c0, mul_mem hγA (A.algebraMap_mem c0)⟩, rfl⟩
  have hLead : Desingularization.LogResolution.Henselization.HasLeadingTerms w (Desingularization.LogResolution.Henselization.monomialTerms κ₀ x') L := by
    intro a ha ha0
    have hwa : 0 < w a := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 ha0)
    obtain ⟨b, hb, hab⟩ := ((mem_henselization_iff w M0).1 (hLM ha)).2 (w a) hwa
    have hwb : w b = w a := Valuation.map_eq_of_sub_lt w (by rw [Valuation.map_sub_swap]; exact hab)
    have hb0 : b ≠ 0 := by
      intro h; rw [h, map_zero] at hwb; exact ha0 ((Valuation.zero_iff w).1 hwb.symm)
    obtain ⟨t, ht, hbt⟩ := hLeadM b hb hb0
    refine ⟨t, ht, ?_⟩
    have e1 : a - t = (a - b) + (b - t) := by ring
    rw [e1]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hab (hwb ▸ hbt))
  have hKF : ∀ z ∈ K, z ∈ F := by
    intro z hz
    have hKG : K ≤ G.restrictScalars κ' := IntermediateField.adjoin_le_iff.2 (by
      rintro z ⟨i, rfl⟩
      exact (le_sup_right : IntermediateField.adjoin A (Set.range x') ≤ G)
        (IntermediateField.subset_adjoin A _ ⟨i, rfl⟩))
    exact self_subset_henselization w G (hKG hz)
  let φ : K →+* F :=
    { toFun := fun c => ⟨c.1, hKF c.1 c.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hsepL : ∀ a ∈ L, IsSeparable F a := by
    have hle : L ≤ (separableClosure F Ω).restrictScalars A :=
      sup_le (fun b hb => (mem_separableClosure_iff).2 (isSeparable_of_mem F hb))
        (IntermediateField.adjoin_le_iff.2 (by
          rintro z ⟨j, rfl⟩
          exact (mem_separableClosure_iff).2 (isSeparable_of_algebraMap_comp φ (fun _ => rfl) (hsep j))))
    exact fun b hb => (mem_separableClosure_iff).1 (hle hb)
  have hABH := monomialHenselizationNoImmediateSeparable_of_isTrivialOn (p := p) hw (henselizationHasIsometricConjugates_of_isTrivialOn (p := p) hw (henselizationBasicProperties_of_isTrivialOn hw)) (isometricConjugatesHenselianUp_of_isTrivialOn hw) (termSpanBestApproximation_of_isTrivialOn hw)
    (noImmediateArtinSchreierExtension_of_termSumsDense hw (henselNewtonOneVariable hw (henselizationBasicProperties_of_isTrivialOn hw) (newtonPolygonRootCount_of_isTrivialOn hw) (henselizationHasIsometricConjugates_of_isTrivialOn (p := p) hw (henselizationBasicProperties_of_isTrivialOn hw))) (termSumsDense_of_isTrivialOn hw)) (containsArtinSchreierExtension_of_isTrivialOn hw)
  have hLF : L = F := hABH κ₀ F L r x' hxi hκ₀ rfl le_sup_left hLead hsepL
  have hyF : ∀ j, IsInClosure w G (y j) := fun j => by
    have : y j ∈ L := (le_sup_right : IntermediateField.adjoin A (Set.range y) ≤ L)
      (IntermediateField.subset_adjoin A _ ⟨j, rfl⟩)
    rw [hLF] at this
    exact ((mem_henselization_iff w G).1 this).2
  have hyK : ∀ j, IsInClosure w K (y j) := by
    intro j ε hε
    obtain ⟨b, hb, hyb⟩ := hyF j ε hε
    have hGK : G ≤ IntermediateField.adjoin A (K : Set Ω) := sup_le bot_le
      (IntermediateField.adjoin_le_iff.2 (by
        rintro z ⟨i, rfl⟩
        exact IntermediateField.subset_adjoin A _ (IntermediateField.subset_adjoin κ' _ ⟨i, rfl⟩)))
    obtain ⟨n, g, h, hg, hh, rfl⟩ := exists_sum_mul_of_mem_adjoin A hAalg K (hGK hb)
    let g' : Fin (n + 1) → Ω := Fin.cons 1 g
    let h' : Fin (n + 1) → Ω := Fin.cons (y j) (fun i => -h i)
    have hg' : ∀ i, g' i ∈ A := fun i => Fin.cases (by simp only [g', Fin.cons_zero]; exact A.one_mem) (fun i => by simp only [g', Fin.cons_succ]; exact hg i) i
    have hh' : ∀ i, h' i ∈ E := fun i => Fin.cases
      (by simp only [h', Fin.cons_zero]; exact IntermediateField.subset_adjoin κ' _ (Or.inr ⟨j, rfl⟩))
      (fun i => by simp only [h', Fin.cons_succ]; exact neg_mem (hKE (hh i))) i
    obtain ⟨m, bs, lam, hli, hbA, hgl⟩ := exists_linearIndependent_expansion A g' hg'
    have hre0 : y j - ∑ i, g i * h i = ∑ i, g' i * h' i := by
      rw [Fin.sum_univ_succ]
      simp only [g', h', Fin.cons_zero, Fin.cons_succ, one_mul, mul_neg, Finset.sum_neg_distrib]
      ring
    rw [hre0, sum_mul_eq_sum_basis_mul g' h' bs lam hgl] at hyb
    have hon := (valuation_le_sum_and_exists_leadingTerm htv hxi himm A hA1 bs hli hbA (fun β => ∑ i, (lam i β : Ω) * h' i)
      (fun β => sum_mem fun i _ => mul_mem (E.algebraMap_mem _) (hh' i))).1
    have h1 : (1 : Ω) = ∑ β, (lam 0 β : Ω) * bs β := hgl 0
    obtain ⟨β, hβ⟩ : ∃ β, (lam 0 β : Ω) ≠ 0 := by
      by_contra hc
      push_neg at hc
      simp [hc] at h1
    set ℓ : Ω := (lam 0 β : Ω) with hℓ
    have hwℓ : w ℓ = 1 := htv (lam 0 β) hβ
    refine ⟨(∑ i : Fin n, (lam i.succ β : Ω) * h i) / ℓ, ?_, ?_⟩
    · exact div_mem (sum_mem fun i _ => mul_mem (K.algebraMap_mem _) (hh i)) (K.algebraMap_mem _)
    · have he : ∑ i, (lam i β : Ω) * h' i = ℓ * (y j - (∑ i : Fin n, (lam i.succ β : Ω) * h i) / ℓ) := by
        rw [Fin.sum_univ_succ]
        simp only [h', Fin.cons_zero, Fin.cons_succ, mul_neg, Finset.sum_neg_distrib]
        field_simp
        ring
      have := hon β
      rw [he, map_mul, hwℓ, one_mul] at this
      exact lt_of_le_of_lt this hyb
  have hEH : E ≤ henselizationField w K := IntermediateField.adjoin_le_iff.2 (by
    rintro z (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact self_subset_henselization w K (IntermediateField.subset_adjoin κ' _ ⟨i, rfl⟩)
    · exact (mem_henselization_iff w K).2 ⟨hsep j, hyK j⟩)
  intro a ha ε hε
  exact ((mem_henselization_iff w K).1 (hEH ha)).2 ε hε

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
