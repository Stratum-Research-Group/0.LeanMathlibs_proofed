import Mathlib

namespace Foliation.CodimOne.ExponentLists

open Finset

structure MonomialChart (r : ℕ) where
  γ : Fin r → ℝ
  pos : ∀ i, 0 < γ i
  linearIndependent : LinearIndependent ℚ γ

namespace MonomialChart
variable {r : ℕ}

def exponentMonoid (c : MonomialChart r) : Submodule ℕ ℝ := Submodule.span ℕ (Set.range c.γ)

def exponentLattice (c : MonomialChart r) : Submodule ℤ ℝ := Submodule.span ℤ (Set.range c.γ)

def IsExponent (c : MonomialChart r) (N : ℝ) : Prop := N ∈ c.exponentMonoid

def IsPositiveExponent (c : MonomialChart r) (N : ℝ) : Prop := c.IsExponent N ∧ 0 < N

variable {c : MonomialChart r} {a b : ℝ}

theorem isExponent_iff_exists_nat_combination {N : ℝ} : c.IsExponent N ↔ ∃ n : Fin r → ℕ, ∑ i, (n i : ℝ) * c.γ i = N := by
  unfold IsExponent exponentMonoid
  rw [Submodule.mem_span_range_iff_exists_fun]
  simp only [nsmul_eq_mul]

theorem IsExponent.zero : c.IsExponent 0 := c.exponentMonoid.zero_mem
theorem IsExponent.coordValue (i : Fin r) : c.IsExponent (c.γ i) := Submodule.subset_span ⟨i, rfl⟩
theorem IsExponent.add (ha : c.IsExponent a) (hb : c.IsExponent b) : c.IsExponent (a + b) := c.exponentMonoid.add_mem ha hb
theorem IsExponent.nsmul (n : ℕ) (ha : c.IsExponent a) : c.IsExponent (n * a) := by
  have h := c.exponentMonoid.smul_mem n ha
  rwa [nsmul_eq_mul] at h
theorem IsExponent.of_eq (ha : c.IsExponent a) (e : a = b) : c.IsExponent b := e ▸ ha
theorem IsExponent.nonneg (ha : c.IsExponent a) : 0 ≤ a := by
  obtain ⟨n, rfl⟩ := isExponent_iff_exists_nat_combination.1 ha
  exact Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (c.pos i).le
theorem IsExponent.mem_exponentLattice (ha : c.IsExponent a) : a ∈ c.exponentLattice := by
  obtain ⟨n, rfl⟩ := isExponent_iff_exists_nat_combination.1 ha
  refine Submodule.sum_mem _ fun i _ => ?_
  have h := Submodule.smul_mem c.exponentLattice (n i : ℤ) (Submodule.subset_span ⟨i, rfl⟩ : c.γ i ∈ c.exponentLattice)
  rwa [zsmul_eq_mul, Int.cast_natCast] at h
theorem IsExponent.of_abs (h : c.IsExponent |a|) (ha : 0 ≤ a) : c.IsExponent a := by rwa [abs_of_nonneg ha] at h
theorem IsExponent.of_abs_neg (h : c.IsExponent |a|) (ha : a ≤ 0) : c.IsExponent (-a) := by rwa [abs_of_nonpos ha] at h
theorem mem_exponentLattice_of_isExponent_abs (h : c.IsExponent |a|) : a ∈ c.exponentLattice := by
  rcases le_total 0 a with ha | ha
  · exact (h.of_abs ha).mem_exponentLattice
  · have h' := c.exponentLattice.neg_mem (h.of_abs_neg ha).mem_exponentLattice
    simpa using h'

theorem IsPositiveExponent.isExponent (h : c.IsPositiveExponent a) : c.IsExponent a := h.1
theorem IsPositiveExponent.pos (h : c.IsPositiveExponent a) : 0 < a := h.2
theorem IsPositiveExponent.mk (h : c.IsExponent a) (p : 0 < a) : c.IsPositiveExponent a := ⟨h, p⟩
theorem IsPositiveExponent.add_isExponent (h : c.IsPositiveExponent a) (hb : c.IsExponent b) : c.IsPositiveExponent (a + b) :=
  ⟨h.1.add hb, by linarith [hb.nonneg, h.2]⟩
theorem IsPositiveExponent.of_eq (h : c.IsPositiveExponent a) (e : a = b) : c.IsPositiveExponent b := e ▸ h

theorem IsPositiveExponent.of_abs_neg (h : c.IsExponent |a|) (ha : a < 0) : c.IsPositiveExponent (-a) := ⟨h.of_abs_neg ha.le, by linarith⟩

end MonomialChart

open MonomialChart

theorem linearIndependent_abs_div_natCast {r : ℕ} (v : Fin r → ℝ) (hv : LinearIndependent ℚ v) (Mx : ℕ) (hM : 0 < Mx) :
    LinearIndependent ℚ (fun j => |v j| / (Mx : ℝ)) := by
  classical
  have hMq : (Mx : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  let w : Fin r → ℚˣ := fun j => Units.mk0 ((if 0 ≤ v j then 1 else -1) / (Mx : ℚ))
    (div_ne_zero (by split_ifs <;> norm_num) hMq)
  have hfun : (fun j => |v j| / (Mx : ℝ)) = w • v := by
    funext j
    change |v j| / (Mx : ℝ) = (w j) • v j
    rw [Units.smul_def]
    simp only [w, Units.val_mk0, Rat.smul_def]
    split_ifs with h
    · rw [abs_of_nonneg h]; push_cast; ring
    · rw [abs_of_neg (lt_of_not_ge h)]; push_cast; ring
  rw [hfun]
  exact hv.units_smul w

theorem exists_nat_combination_all_ge_one_of_linearIndependent {r : ℕ} {c : MonomialChart r} (e : Fin r → ℝ) (he : ∀ j, c.IsExponent (e j))
    (hind : LinearIndependent ℚ e) (ga : ℝ) (hga : c.IsExponent (ga - ∑ j, e j)) :
    ∃ n : Fin r → ℕ, (∀ i, 1 ≤ n i) ∧ ∑ i, (n i : ℝ) * c.γ i = ga := by
  classical
  choose A hA using fun j => isExponent_iff_exists_nat_combination.1 (he j)
  obtain ⟨B, hB⟩ := isExponent_iff_exists_nat_combination.1 hga
  have hcol : ∀ i, ∃ j, 1 ≤ A j i := by
    intro i
    by_contra hcon
    push Not at hcon
    let Aq : Fin r → (Fin r → ℚ) := fun j k => (A j k : ℚ)
    let φ : (Fin r → ℚ) →ₗ[ℚ] ℝ :=
      { toFun := fun a => ∑ k, a k • c.γ k
        map_add' := by intro a b; simp [add_smul, Finset.sum_add_distrib]
        map_smul' := by intro q a; simp [Finset.smul_sum, smul_smul] }
    have hcomp : φ ∘ Aq = e := by
      funext j
      simp only [Function.comp_apply, φ, LinearMap.coe_mk, AddHom.coe_mk, Aq, Rat.smul_def,
        Rat.cast_natCast]
      exact hA j
    have hAq : LinearIndependent ℚ Aq := LinearIndependent.of_comp φ (by rw [hcomp]; exact hind)
    have htop := hAq.span_eq_top_of_card_eq_finrank' (by simp)
    have hmem : (Pi.single i 1 : Fin r → ℚ) ∈ Submodule.span ℚ (Set.range Aq) := by
      rw [htop]; exact Submodule.mem_top
    have hker : Submodule.span ℚ (Set.range Aq) ≤ LinearMap.ker (LinearMap.proj i : (Fin r → ℚ) →ₗ[ℚ] ℚ) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have : A j i = 0 := by have := hcon j; omega
      simp [Aq, this]
    have := hker hmem
    simp at this
  refine ⟨fun i => ∑ j, A j i + B i, fun i => ?_, ?_⟩
  · obtain ⟨j, hj⟩ := hcol i
    show 1 ≤ ∑ j, A j i + B i
    exact le_trans hj (le_trans (Finset.single_le_sum (f := fun j => A j i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
      (Nat.le_add_right _ _))
  · have h1 : ∑ i, ((∑ j, A j i + B i : ℕ) : ℝ) * c.γ i
        = ∑ j, ∑ i, (A j i : ℝ) * c.γ i + ∑ i, (B i : ℝ) * c.γ i := by
      simp only [Nat.cast_add, Nat.cast_sum, add_mul, Finset.sum_mul, Finset.sum_add_distrib]
      rw [Finset.sum_comm]
    rw [h1, hB]
    simp only [hA]
    ring

theorem isExponent_nat_combination_sub_coordValue {r : ℕ} {c : MonomialChart r} (n : Fin r → ℕ) (hn : ∀ i, 1 ≤ n i) (i : Fin r) :
    c.IsExponent ((∑ k, (n k : ℝ) * c.γ k) - c.γ i) := by
  classical
  refine isExponent_iff_exists_nat_combination.2 ⟨fun k => if k = i then n k - 1 else n k, ?_⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h2 : ∑ k ∈ Finset.univ.erase i, ((if k = i then n k - 1 else n k : ℕ) : ℝ) * c.γ k
      = ∑ k ∈ Finset.univ.erase i, (n k : ℝ) * c.γ k :=
    Finset.sum_congr rfl fun k hk => by rw [if_neg (Finset.ne_of_mem_erase hk)]
  dsimp only
  rw [h2, if_pos rfl, Nat.cast_sub (hn i)]
  push_cast
  ring

theorem exists_isExponent_dominating_of_mem_exponentLattice {r : ℕ} {c : MonomialChart r} {s : ℝ} (hs : s ∈ c.exponentLattice) : ∃ P, c.IsExponent P ∧ c.IsExponent (P - s) := by
  unfold exponentLattice at hs
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨c.γ i, IsExponent.coordValue i, IsExponent.zero.of_eq (by ring)⟩
  | zero => exact ⟨0, IsExponent.zero, IsExponent.zero.of_eq (by ring)⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, hP, hP'⟩ := hx
    obtain ⟨Q, hQ, hQ'⟩ := hy
    exact ⟨P + Q, hP.add hQ, (hP'.add hQ').of_eq (by ring)⟩
  | smul a x _ hx =>
    obtain ⟨P, hP, hP'⟩ := hx
    rcases Int.eq_nat_or_neg a with ⟨n, rfl | rfl⟩
    · exact ⟨n * P, hP.nsmul n, (hP'.nsmul n).of_eq (by rw [zsmul_eq_mul]; push_cast; ring)⟩
    · exact ⟨n * (P - x), hP'.nsmul n, (hP.nsmul n).of_eq (by rw [zsmul_eq_mul]; push_cast; ring)⟩

theorem exists_isExponent_dominating_finset {r : ℕ} {c : MonomialChart r} (S : Finset ℝ) (hS : ∀ s ∈ S, s ∈ c.exponentLattice) :
    ∃ N, N ∈ c.exponentLattice ∧ c.IsExponent N ∧ ∀ s ∈ S, c.IsExponent (N - s) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, Submodule.zero_mem _, IsExponent.zero, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨N, hNl, hN, hNs⟩ := ih (fun s hs => hS s (Finset.mem_insert_of_mem hs))
    obtain ⟨P, hP, hP'⟩ := exists_isExponent_dominating_of_mem_exponentLattice (hS a (Finset.mem_insert_self a S))
    refine ⟨N + P, Submodule.add_mem _ hNl hP.mem_exponentLattice, hN.add hP, ?_⟩
    intro s hs
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact (hN.add hP').of_eq (by ring)
    · exact ((hNs s hs).add hP).of_eq (by ring)

noncomputable def unitValueChart : MonomialChart 1 where
  γ := fun _ => 1
  pos := fun _ => one_pos
  linearIndependent := linearIndependent_unique_iff.2 one_ne_zero

theorem unitValueChart_isExponent_natCast (n : ℕ) : unitValueChart.IsExponent (n : ℝ) :=
  isExponent_iff_exists_nat_combination.2 ⟨fun _ => n, by simp [unitValueChart]⟩

noncomputable def sqrtTwoChart : MonomialChart 2 where
  γ := ![1, Real.sqrt 2]
  pos := by
    intro i; fin_cases i
    · simp
    · simp
  linearIndependent := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    simp only [Rat.smul_def, mul_one] at hst
    by_cases ht : t = 0
    · subst ht; simp at hst; exact ⟨by exact_mod_cast hst, rfl⟩
    · exfalso
      have htR : (t : ℝ) ≠ 0 := by exact_mod_cast ht
      have : Real.sqrt 2 = ((-s / t : ℚ) : ℝ) := by
        push_cast; field_simp; linarith
      exact irrational_sqrt_two.ne_rat _ this

theorem sqrtTwoChart_exists_lattice_pos_not_isExponent : (Real.sqrt 2 - 1) ∈ sqrtTwoChart.exponentLattice ∧ 0 < Real.sqrt 2 - 1 ∧ ¬ sqrtTwoChart.IsExponent (Real.sqrt 2 - 1) := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (1 : ℝ) ∈ sqrtTwoChart.exponentLattice := Submodule.subset_span ⟨0, by simp [sqrtTwoChart]⟩
    have h2 : Real.sqrt 2 ∈ sqrtTwoChart.exponentLattice := Submodule.subset_span ⟨1, by simp [sqrtTwoChart]⟩
    exact Submodule.sub_mem _ h2 h1
  · have : (1 : ℝ) < Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  · intro h
    obtain ⟨n, hn⟩ := isExponent_iff_exists_nat_combination.1 h
    simp only [Fin.sum_univ_two, sqrtTwoChart, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at hn
    have hn0 : (0 : ℝ) ≤ n 0 := Nat.cast_nonneg _
    by_cases h1 : (n 1 : ℝ) - 1 = 0
    · have : (n 1 : ℝ) = 1 := by linarith
      rw [this] at hn; linarith
    · have : Real.sqrt 2 = ((-(n 0 + 1) / ((n 1 : ℚ) - 1) : ℚ) : ℝ) := by
        push_cast; field_simp; linarith
      exact irrational_sqrt_two.ne_rat _ this

theorem nat_bounds_of_accumulated_double_degrees {r : ℕ} (L N : ℕ) (cl : ℕ → Fin r → ℕ) (a : ℕ → ℕ) (ha0 : a 0 = 0)
    (ha : ∀ l, a (l + 1) = a l + 2 * ∑ i, cl (l + 1) i) (hN : a L < N + 1) :
    ∀ l, l + 1 ≤ L → ∀ i,
      2 * cl (l + 1) i ≤ 2 * ∑ k, cl (l + 1) k ∧
      2 * cl (l + 1) i + (N + 1 - a (l + 1)) ≤ N + 1 - a l ∧
      1 ≤ N + 1 - a (l + 1) ∧
      cl (l + 1) i + 1 ≤ N + 1 - a l := by
  have hmono : Monotone a := monotone_nat_of_le_succ fun l => by rw [ha l]; omega
  intro l hl i
  have h1 : cl (l + 1) i ≤ ∑ k, cl (l + 1) k :=
    Finset.single_le_sum (f := fun k => cl (l + 1) k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h2 : a (l + 1) ≤ a L := hmono hl
  have h3 := ha l
  have _ := ha0
  omega

section LemmaC
variable {r : ℕ} {c : MonomialChart r} {Q : Type*}

theorem exponent_differences_of_least_value (νf : Q → ℝ) (nz : Q → Prop) (q0 : Q) (hq0 : nz q0)
    (hleast : ∀ q, nz q → νf q0 ≤ νf q) (hmu : ∀ q, nz q → c.IsExponent |νf q|)
    (hlist : ∀ q, nz q → c.IsExponent (νf q - νf q0)) :
    (∀ q, nz q → 0 ≤ νf q - νf q0) ∧ (∀ q, nz q → c.IsExponent (νf q - νf q0)) ∧ c.IsExponent |νf q0| :=
  ⟨fun q hq => by linarith [hleast q hq], hlist, hmu q0 hq0⟩

theorem isExponent_coefficients_shifted_by_min_value (νG νz Nq : Q → ℝ) (nzG nzz : Q → Prop) (e gp νh ρ : ℝ) (he : 0 < e)
    (hN1 : ∀ q, nzz q → Nq q = νz q + e) (hN0 : ∀ q, ¬ nzz q → Nq q = 0)
    (hgp0 : gp ≤ 0) (hgpG : ∀ q, nzG q → gp ≤ νG q) (hgpz : ∀ q, nzz q → gp ≤ νz q)

    (hh : c.IsExponent |νh|) (hρ : ρ ∈ c.exponentLattice) (hgpl : gp ∈ c.exponentLattice)
    (L1 : c.IsExponent (-gp)) (L2 : ∀ q, nzG q → c.IsExponent (νG q - gp)) (L3 : ∀ q, nzz q → c.IsExponent (νz q - gp))
    (L4 : ∀ q, c.IsExponent (Nq q - gp)) (L5 : c.IsExponent |νh + ρ + gp|) :
    (0 ≤ -gp ∧ (∀ q, nzG q → 0 ≤ νG q - gp) ∧ (∀ q, nzz q → 0 ≤ νz q - gp) ∧ (∀ q, 0 ≤ Nq q - gp)) ∧
    ((νh + ρ + gp) ∈ c.exponentLattice ∧ c.IsExponent |νh + ρ + gp|) ∧
    (c.IsExponent (-gp) ∧ (∀ q, nzG q → c.IsExponent (νG q - gp)) ∧ (∀ q, nzz q → c.IsExponent (νz q - gp)) ∧
      (∀ q, c.IsExponent (Nq q - gp))) := by
  refine ⟨⟨by linarith, fun q hq => by linarith [hgpG q hq], fun q hq => by linarith [hgpz q hq],
    fun q => ?_⟩, ⟨?_, L5⟩, ⟨L1, L2, L3, L4⟩⟩
  · by_cases hq : nzz q
    · rw [hN1 q hq]; linarith [hgpz q hq]
    · rw [hN0 q hq]; linarith
  · exact Submodule.add_mem _ (Submodule.add_mem _ (mem_exponentLattice_of_isExponent_abs hh) hρ) hgpl

theorem isExponent_shifted_of_min_value_attained (νG νz Nq : Q → ℝ) (nzz : Q → Prop) (e gp : ℝ) (he : 0 < e)
    (hN1 : ∀ q, nzz q → Nq q = νz q + e) (hgpz : ∀ q, nzz q → gp ≤ νz q) (q0 : Q) (hq0 : νG q0 = gp)
    (L1 : c.IsExponent (-gp)) (L3 : ∀ q, nzz q → c.IsExponent (νz q - gp)) (L4 : ∀ q, c.IsExponent (Nq q - gp)) :
    νG q0 - gp = 0 ∧ c.IsExponent (-gp) ∧ (nzz q0 → c.IsExponent (νz q0 - gp)) ∧ (nzz q0 → c.IsPositiveExponent (Nq q0 - gp)) := by
  refine ⟨by linarith, L1, L3 q0, fun hz => IsPositiveExponent.mk (L4 q0) ?_⟩
  rw [hN1 q0 hz]; linarith [hgpz q0 hz]

theorem isPositiveExponent_shifted_of_min_value_lt (νG νz Nq : Q → ℝ) (nzG nzz : Q → Prop) (e gp : ℝ) (he : 0 < e)
    (hN1 : ∀ q, nzz q → Nq q = νz q + e) (hN0 : ∀ q, ¬ nzz q → Nq q = 0)
    (hgp : gp < 0) (hgpG : ∀ q, nzG q → gp < νG q) (hgpz : ∀ q, nzz q → gp ≤ νz q)
    (L1 : c.IsExponent (-gp)) (L2 : ∀ q, nzG q → c.IsExponent (νG q - gp)) (L3 : ∀ q, nzz q → c.IsExponent (νz q - gp))
    (L4 : ∀ q, c.IsExponent (Nq q - gp)) :
    c.IsPositiveExponent (-gp) ∧ (-gp) ∈ c.exponentLattice ∧ (∀ q, nzG q → c.IsPositiveExponent (νG q + -gp)) ∧
    (∀ q, nzz q → gp < νz q → c.IsPositiveExponent (νz q + -gp)) ∧ (∀ q, nzz q → c.IsPositiveExponent (Nq q + -gp)) := by
  refine ⟨IsPositiveExponent.mk L1 (by linarith), L1.mem_exponentLattice, fun q hq => ?_, fun q hq hlt => ?_, fun q hq => ?_⟩
  · exact IsPositiveExponent.mk ((L2 q hq).of_eq (by ring)) (by linarith [hgpG q hq])
  · exact IsPositiveExponent.mk ((L3 q hq).of_eq (by ring)) (by linarith)
  · refine IsPositiveExponent.mk ((L4 q).of_eq (by ring)) ?_
    rw [hN1 q hq]; linarith [hgpz q hq]

end LemmaC

section SCases
variable {r : ℕ} {c : MonomialChart r}

theorem isExponent_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h : ∀ i ∈ s, c.IsExponent (f i)) :
    c.IsExponent (∑ i ∈ s, f i) := Submodule.sum_mem c.exponentMonoid h

theorem isExponent_partial_sums_of_denominators {m : ℕ} (C ρ : Fin m → ℝ) (ρm : ℝ) (hρm0 : 0 ≤ ρm) (hρm : ∀ q, -ρ q ≤ ρm)
    (hC : ∀ q, c.IsExponent (C q)) (hρmL : c.IsExponent ρm) (hρq : ∀ q, c.IsExponent (ρm + ρ q)) :
    (0 ≤ ρm ∧ ∀ q, 0 ≤ ρm + ρ q) ∧ c.IsExponent ρm ∧
    ∀ q, c.IsExponent (∑ q' ∈ univ.filter (· ≤ q), C q' + (ρm + ρ q)) ∧
      c.IsExponent ((∑ q', C q' + ρm) - (∑ q' ∈ univ.filter (· ≤ q), C q' + ρm)) := by
  classical
  refine ⟨⟨hρm0, fun q => by linarith [hρm q]⟩, hρmL, fun q => ⟨?_, ?_⟩⟩
  · exact (isExponent_finset_sum _ _ fun q' _ => hC q').add (hρq q)
  · have h := Finset.sum_filter_add_sum_filter_not (s := univ) (p := (· ≤ q)) (f := C)
    exact (isExponent_finset_sum (univ.filter (fun x => ¬ x ≤ q)) C fun q' _ => hC q').of_eq (by linarith)

theorem isExponent_remainders_above_half_threshold (M C CT : ℝ) (hM2 : c.IsExponent (M / 2)) (hCT : c.IsExponent CT) :
    let Nh := M / 2 - C - CT
    (∀ Mi, (Mi = 2 * M ∨ Mi = M ∨ Mi = 3 * M / 2) →
      c.IsExponent ((Mi - C - CT) - Nh) ∧ c.IsExponent ((Mi - C) - Nh)) ∧
    (∀ Ml, (Ml = M ∨ Ml = 3 * M / 2) → c.IsExponent ((2 * M - Ml - C) - Nh)) ∧
    (∀ Ml Ml' Ml'', (Ml = M ∨ Ml = 3 * M / 2) → (Ml' = M ∨ Ml' = 3 * M / 2) → (Ml'' = M ∨ Ml'' = 3 * M / 2) →
      c.IsExponent ((Ml' + Ml'' - Ml - C) - Nh)) := by
  intro Nh
  have k : ∀ j : ℕ, c.IsExponent (j * (M / 2)) := fun j => hM2.nsmul j
  refine ⟨fun Mi hMi => ?_, fun Ml hMl => ?_, fun Ml Ml' Ml'' h h' h'' => ?_⟩
  · rcases hMi with rfl | rfl | rfl
    · exact ⟨(k 3).of_eq (by simp only [Nh]; push_cast; ring), ((k 3).add hCT).of_eq (by simp only [Nh]; push_cast; ring)⟩
    · exact ⟨(k 1).of_eq (by simp only [Nh]; push_cast; ring), ((k 1).add hCT).of_eq (by simp only [Nh]; push_cast; ring)⟩
    · exact ⟨(k 2).of_eq (by simp only [Nh]; push_cast; ring), ((k 2).add hCT).of_eq (by simp only [Nh]; push_cast; ring)⟩
  · rcases hMl with rfl | rfl
    · exact ((k 1).add hCT).of_eq (by simp only [Nh]; push_cast; ring)
    · exact ((k 0).add hCT).of_eq (by simp only [Nh]; push_cast; ring)
  · rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> rcases h'' with rfl | rfl
    · exact ((k 1).add hCT).of_eq (by simp only [Nh]; push_cast; ring)
    · exact ((k 2).add hCT).of_eq (by simp only [Nh]; push_cast; ring)
    · exact ((k 2).add hCT).of_eq (by simp only [Nh]; push_cast; ring)
    · exact ((k 3).add hCT).of_eq (by simp only [Nh]; push_cast; ring)
    · exact ((k 0).add hCT).of_eq (by simp only [Nh]; push_cast; ring)
    · exact ((k 1).add hCT).of_eq (by simp only [Nh]; push_cast; ring)
    · exact ((k 1).add hCT).of_eq (by simp only [Nh]; push_cast; ring)
    · exact ((k 2).add hCT).of_eq (by simp only [Nh]; push_cast; ring)

theorem isExponent_remainders_above_half_threshold_general_range (M C CT : ℝ) (hM : 0 < M) (hCT : c.IsExponent CT) (Ms : Type*) (Mv : Ms → ℝ)
    (hrange : ∀ l, M ≤ Mv l ∧ Mv l ≤ 3 * M / 2)
    (L1 : ∀ l, c.IsExponent (Mv l - M / 2)) (L1' : c.IsExponent (2 * M - M / 2)) (L2 : ∀ l, c.IsExponent (3 * M / 2 - Mv l))
    (L3 : ∀ l l' l'', c.IsExponent (Mv l' + Mv l'' - Mv l - M / 2)) :
    let Nh := M / 2 - C - CT
    ((∀ l, 0 ≤ Mv l - M / 2) ∧ 0 ≤ 2 * M - M / 2 ∧ (∀ l, 0 ≤ 3 * M / 2 - Mv l) ∧
      ∀ l l' l'', 0 ≤ Mv l' + Mv l'' - Mv l - M / 2) ∧
    (∀ l, c.IsExponent ((Mv l - C - CT) - Nh) ∧ c.IsExponent ((Mv l - C) - Nh)) ∧
    c.IsExponent ((2 * M - C - CT) - Nh) ∧ c.IsExponent ((2 * M - C) - Nh) ∧
    (∀ l, c.IsExponent ((2 * M - Mv l - C) - Nh)) ∧
    (∀ l l' l'', c.IsExponent ((Mv l' + Mv l'' - Mv l - C) - Nh)) := by
  intro Nh
  refine ⟨⟨fun l => by linarith [hrange l], by linarith, fun l => by linarith [hrange l],
    fun l l' l'' => by linarith [hrange l, hrange l', hrange l'']⟩,
    fun l => ⟨(L1 l).of_eq (by simp only [Nh]; ring), ((L1 l).add hCT).of_eq (by simp only [Nh]; ring)⟩,
    L1'.of_eq (by simp only [Nh]; ring), (L1'.add hCT).of_eq (by simp only [Nh]; ring),
    fun l => ((L2 l).add hCT).of_eq (by simp only [Nh]; ring),
    fun l l' l'' => ((L3 l l' l'').add hCT).of_eq (by simp only [Nh]; ring)⟩

theorem isExponent_scaled_field_least_coefficient {L : Type*} (vE : L → ℝ) (nzE : L → Prop) (l0 : L) (hl0 : nzE l0) (M C CT eA : ℝ)
    (heA : eA = vE l0) (hmin : ∀ l, nzE l → eA ≤ vE l) (hmu : ∀ l, nzE l → c.IsExponent |vE l|)
    (hM : M > eA + C + CT) (hM2 : c.IsPositiveExponent (M / 2)) (hCT : c.IsExponent CT)
    (L1 : c.IsExponent (M - eA - C - CT)) (L2 : ∀ l, nzE l → c.IsExponent (vE l - eA)) :
    let Nh := M / 2 - C - CT
    (0 < M - eA - C - CT ∧ ∀ l, nzE l → 0 ≤ vE l - eA) ∧
    c.IsPositiveExponent (M - eA - C) ∧ c.IsExponent ((M - eA - C) - (M - eA - C - CT)) ∧ c.IsExponent (M - eA - C - CT) ∧
    c.IsPositiveExponent (M - eA + Nh) ∧ (∀ l, nzE l → c.IsExponent (vE l - eA)) ∧ vE l0 - eA = 0 ∧ (eA - M) ∈ c.exponentLattice := by
  intro Nh
  refine ⟨⟨by linarith, fun l hl => by linarith [hmin l hl]⟩, ?_, hCT.of_eq (by ring), L1, ?_, L2,
    by rw [heA]; ring, ?_⟩
  · exact IsPositiveExponent.mk (L1.add hCT |>.of_eq (by ring)) (by linarith [hCT.nonneg])
  · exact (hM2.add_isExponent L1).of_eq (by simp only [Nh]; ring)
  · have h1 : eA ∈ c.exponentLattice := heA ▸ mem_exponentLattice_of_isExponent_abs (hmu l0 hl0)
    have h2 : M ∈ c.exponentLattice := by
      have := (hM2.isExponent.nsmul 2).mem_exponentLattice
      rwa [show ((2 : ℕ) : ℝ) * (M / 2) = M by push_cast; ring] at this
    exact Submodule.sub_mem _ h1 h2

theorem isExponent_scaled_field_shifted_coefficients {I : Type*} (vA : I → ℝ) (nzA : I → Prop) (M C CT eX Mz : ℝ)
    (hMz : ∀ i, nzA i → Mz ≥ eX - vA i) (hM : M / 2 > C + CT + (eX - Mz))
    (hmu : ∀ i, nzA i → c.IsExponent |vA i|)
    (L1 : ∀ i, nzA i → c.IsExponent (vA i - (eX - Mz))) (L2 : c.IsExponent (M / 2 - C - CT - (eX - Mz))) :
    ((∀ i, nzA i → 0 ≤ vA i - (eX - Mz)) ∧ 0 < M / 2 - C - CT - (eX - Mz)) ∧
    (∀ i, nzA i → c.IsExponent (vA i - (eX - Mz))) ∧ c.IsPositiveExponent (M / 2 - C - CT - (eX - Mz)) :=
  ⟨⟨fun i hi => by linarith [hMz i hi], by linarith⟩, L1, IsPositiveExponent.mk L2 (by linarith)⟩

example : ∃ M C CT γ : ℝ, M / 2 > C + CT + γ ∧ M < 0 := ⟨-1, 0, 0, -10, by norm_num, by norm_num⟩

theorem isPositiveExponent_half_weight_remainder (M C CT γ : ℝ) (hM : M / 2 > C + CT + γ) (hCT : c.IsExponent CT)
    (L1 : c.IsExponent (M / 2 - C - CT - γ)) :
    (3 * M / 2 - M = M / 2) ∧ c.IsExponent ((M / 2 - C) - (M / 2 - C - CT)) ∧ c.IsPositiveExponent (M / 2 - C - CT - γ) :=
  ⟨by ring, hCT.of_eq (by ring), IsPositiveExponent.mk L1 (by linarith)⟩

theorem exponents_errorForm_equalWeights (M C COm ng γd : ℝ) (hM : M > C + COm + ng + γd) (hng : c.IsExponent |ng|)
    (hCOm : c.IsExponent COm) (L1 : c.IsExponent (M - C - COm - ng - γd)) :
    ng ∈ c.exponentLattice ∧ c.IsExponent ((M - C - ng) - (M - C - COm - ng)) ∧
    (γd = 0 → c.IsPositiveExponent (M - C - COm - ng)) ∧
    (c.IsPositiveExponent γd → c.IsPositiveExponent ((M - C - COm - ng) - γd) ∧ c.IsPositiveExponent (M - C - COm - ng) ∧ c.IsExponent γd) := by
  refine ⟨mem_exponentLattice_of_isExponent_abs hng, hCOm.of_eq (by ring), fun h0 => ?_, fun hg => ?_⟩
  · subst h0; exact IsPositiveExponent.mk (L1.of_eq (by ring)) (by linarith)
  · have h1 : c.IsPositiveExponent ((M - C - COm - ng) - γd) := IsPositiveExponent.mk (L1.of_eq (by ring)) (by linarith)
    exact ⟨h1, (h1.add_isExponent hg.isExponent).of_eq (by ring), hg.isExponent⟩

theorem exponents_errorForm_doubledWeights (M C COm ng : ℝ) (hMc : M - C - COm > 0) (hMR : c.IsExponent M) (hng : c.IsExponent |ng|)
    (L1 : c.IsExponent (M - C - COm)) :
    (∀ Mi, (Mi = M ∨ Mi = 2 * M) → c.IsExponent ((Mi - C - COm) - (M - C - COm))) ∧
    c.IsPositiveExponent (M - C - COm) ∧ (0 ≤ ng → c.IsExponent ng) ∧
    (ng < 0 → c.IsPositiveExponent (-ng) ∧ ∀ N, c.IsPositiveExponent N → c.IsPositiveExponent (N + -ng)) := by
  refine ⟨fun Mi h => ?_, IsPositiveExponent.mk L1 hMc, fun h => hng.of_abs h, fun h => ⟨IsPositiveExponent.of_abs_neg hng h,
    fun N hN => hN.add_isExponent (IsPositiveExponent.of_abs_neg hng h).isExponent⟩⟩
  rcases h with rfl | rfl
  · exact IsExponent.zero.of_eq (by ring)
  · exact hMR.of_eq (by ring)

theorem exponents_errorForm_shiftedCoordinate {Q : Type*} (vgz : Q → ℝ) (nz : Q → Prop) (Mz CC M' C COm ng : ℝ)
    (hMz : Mz > CC + 1) (hgz : ∀ q, nz q → vgz q > Mz) (hM' : M' > Mz + C + COm) (hng : c.IsExponent |ng|)
    (L2 : c.IsExponent (Mz - CC)) (L3 : ∀ q, nz q → c.IsExponent (vgz q - Mz)) (L4 : c.IsExponent (M' - Mz - C - COm)) :
    (∀ q, nz q → c.IsPositiveExponent (vgz q - Mz)) ∧ c.IsPositiveExponent (Mz - CC) ∧ c.IsPositiveExponent (M' - Mz - C - COm) ∧
    (∀ q, nz q → c.IsPositiveExponent ((vgz q - CC) - (Mz - CC))) ∧
    (0 ≤ ng → c.IsExponent ng) ∧
    (ng < 0 → c.IsPositiveExponent (-ng) ∧ (∀ q, nz q → c.IsPositiveExponent ((vgz q - CC) + -ng)) ∧ ∀ N, c.IsPositiveExponent N → c.IsPositiveExponent (N + -ng)) := by
  have h3 : ∀ q, nz q → c.IsPositiveExponent (vgz q - Mz) := fun q hq => IsPositiveExponent.mk (L3 q hq) (by linarith [hgz q hq])
  have h2 : c.IsPositiveExponent (Mz - CC) := IsPositiveExponent.mk L2 (by linarith)
  refine ⟨h3, h2, IsPositiveExponent.mk L4 (by linarith), fun q hq => (h3 q hq).of_eq (by ring), fun h => hng.of_abs h,
    fun h => ⟨IsPositiveExponent.of_abs_neg hng h, fun q hq => ?_, fun N hN => hN.add_isExponent (IsPositiveExponent.of_abs_neg hng h).isExponent⟩⟩
  exact (((h3 q hq).add_isExponent h2.isExponent).add_isExponent (IsPositiveExponent.of_abs_neg hng h).isExponent).of_eq (by ring)

theorem exponents_errorForm_monomialPower (M C COm ng vb : ℝ) (k : ℕ) (hk : 1 ≤ k) (hM : M > C + COm + ng) (hMR : c.IsExponent M)
    (hCOm : c.IsExponent COm) (hng : c.IsExponent |ng|) (hb : c.IsExponent |vb|) (L1 : c.IsExponent (M - C - COm - ng)) :
    ng ∈ c.exponentLattice ∧ vb ∈ c.exponentLattice ∧ c.IsPositiveExponent (M - C - COm - ng) ∧
    c.IsPositiveExponent (M - C - ng) ∧ c.IsPositiveExponent (2 * k * M - C - ng) ∧ c.IsPositiveExponent (2 * M - C - COm - ng) ∧
    c.IsPositiveExponent (-M + 2 * k * M - C - COm - ng) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have base : c.IsPositiveExponent (M - C - COm - ng) := IsPositiveExponent.mk L1 (by linarith)
  refine ⟨mem_exponentLattice_of_isExponent_abs hng, mem_exponentLattice_of_isExponent_abs hb, base, (base.add_isExponent hCOm).of_eq (by ring), ?_,
    (base.add_isExponent hMR).of_eq (by ring), ((base.add_isExponent (hMR.nsmul (2 * k'))).of_eq (by push_cast; ring))⟩
  exact ((base.add_isExponent (hMR.nsmul (2 * k' + 1))).add_isExponent hCOm).of_eq (by push_cast; ring)

theorem exponents_errorForm_dividedByLeadingCoeff (M Ms C COm vht vb : ℝ) (k : ℕ) (hk : 1 ≤ k) (hMR : c.IsExponent M) (hMsR : c.IsExponent Ms)
    (hCOm : c.IsExponent COm) (hht : c.IsExponent |vht|) (hb : c.IsExponent |vb|)
    (E1 : c.IsPositiveExponent (Ms - C - COm)) (E2 : c.IsPositiveExponent (M - Ms - C - COm)) (E3 : c.IsPositiveExponent (M - Ms - C - COm - vht))
    (E4 : c.IsPositiveExponent (2 * k * M + vb - Ms - vht)) :
    (vht + Ms) ∈ c.exponentLattice ∧ vb ∈ c.exponentLattice ∧
    c.IsPositiveExponent (Ms - C - COm) ∧ c.IsPositiveExponent (M - C - COm) ∧ c.IsPositiveExponent (2 * M - C - COm) ∧
    c.IsPositiveExponent (M - Ms - C - COm) ∧ c.IsPositiveExponent (2 * M - Ms - C - COm) ∧
    c.IsPositiveExponent (M - C - COm - vht - Ms) ∧ c.IsPositiveExponent (2 * M - C - COm - vht - Ms) ∧
    c.IsPositiveExponent (M - C - vht - Ms) ∧ c.IsPositiveExponent (2 * k * M + vb - Ms - vht) ∧
    c.IsPositiveExponent (2 * k * M + M - C - COm - (M + Ms) - vht) ∧ c.IsPositiveExponent (2 * k * M + 2 * M - C - COm - (M + Ms) - vht) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  refine ⟨Submodule.add_mem _ (mem_exponentLattice_of_isExponent_abs hht) hMsR.mem_exponentLattice, mem_exponentLattice_of_isExponent_abs hb, E1, (E2.add_isExponent hMsR).of_eq (by ring),
    ((E2.add_isExponent hMsR).add_isExponent hMR).of_eq (by ring), E2, (E2.add_isExponent hMR).of_eq (by ring), E3.of_eq (by ring),
    (E3.add_isExponent hMR).of_eq (by ring), (E3.add_isExponent hCOm).of_eq (by ring), E4,
    (E3.add_isExponent (hMR.nsmul (2 * k' + 1))).of_eq (by push_cast; ring),
    (E3.add_isExponent (hMR.nsmul (2 * k' + 2))).of_eq (by push_cast; ring)⟩

theorem exponents_jacobian_contains_unit_monomial (M C COm nugt vb : ℝ) (k : ℕ) (hMR : c.IsExponent M) (hCOm : c.IsExponent COm)
    (F1 : c.IsPositiveExponent (M - C - nugt)) (F2 : c.IsPositiveExponent (M - 2 * C - COm - nugt - vb)) (F3 : c.IsPositiveExponent (2 * k * M + vb - nugt)) :
    c.IsPositiveExponent (M - C - nugt) ∧
    c.IsExponent ((2 * M - C - COm) - (M - C - COm)) ∧ c.IsExponent ((M - C) - (M - C - COm)) ∧
    c.IsExponent (M - C - nugt) ∧ c.IsPositiveExponent ((-C + (M - C - COm) - nugt) - vb) ∧ c.IsExponent (2 * k * M + vb - nugt) :=
  ⟨F1, hMR.of_eq (by ring), hCOm.of_eq (by ring), F1.isExponent, F2.of_eq (by ring), F3.isExponent⟩

theorem isPositiveExponent_dualFrameTerms_monomialPower (M C COm ng : ℝ) (hMR : c.IsExponent M) (D3 : c.IsPositiveExponent (M - C - COm - ng)) :
    c.IsPositiveExponent ((M - C - COm) - ng) ∧ c.IsPositiveExponent ((2 * M - C - COm) - ng) :=
  ⟨D3.of_eq (by ring), (D3.add_isExponent hMR).of_eq (by ring)⟩

theorem isPositiveExponent_dualFrameTerms_dividedByLeadingCoeff (M Ms C COm vht : ℝ) (hMR : c.IsExponent M) (hMsR : c.IsExponent Ms) (hCOm : c.IsExponent COm)
    (E3 : c.IsPositiveExponent (M - Ms - C - COm - vht)) :
    c.IsPositiveExponent ((M + Ms - C) - (vht + Ms)) ∧ c.IsPositiveExponent ((2 * M + Ms - C) - (vht + Ms)) ∧ c.IsPositiveExponent (M - C - (vht + Ms)) :=
  ⟨((E3.add_isExponent hMsR).add_isExponent hCOm).of_eq (by ring), (((E3.add_isExponent hMsR).add_isExponent hCOm).add_isExponent hMR).of_eq (by ring),
    (E3.add_isExponent hCOm).of_eq (by ring)⟩

end SCases

example : ∃ M Ms C COm vht vb : ℝ, unitValueChart.IsExponent M ∧ unitValueChart.IsExponent Ms ∧ unitValueChart.IsExponent COm ∧ unitValueChart.IsExponent |vht| ∧ unitValueChart.IsExponent |vb| ∧
    unitValueChart.IsPositiveExponent (Ms - C - COm) ∧ unitValueChart.IsPositiveExponent (M - Ms - C - COm) ∧ unitValueChart.IsPositiveExponent (M - Ms - C - COm - vht) ∧
    unitValueChart.IsPositiveExponent (2 * (1 : ℕ) * M + vb - Ms - vht) ∧
    unitValueChart.IsPositiveExponent (M - C - (vht + Ms)) ∧ unitValueChart.IsPositiveExponent (M - 2 * C - COm - (vht + Ms) - vb) ∧
    unitValueChart.IsPositiveExponent (2 * (1 : ℕ) * M + vb - (vht + Ms)) := by
  refine ⟨10, 3, 1, 1, 0, 0, (unitValueChart_isExponent_natCast 10).of_eq (by norm_num), (unitValueChart_isExponent_natCast 3).of_eq (by norm_num),
    (unitValueChart_isExponent_natCast 1).of_eq (by norm_num), (unitValueChart_isExponent_natCast 0).of_eq (by norm_num), (unitValueChart_isExponent_natCast 0).of_eq (by norm_num),
    IsPositiveExponent.mk ((unitValueChart_isExponent_natCast 1).of_eq (by norm_num)) (by norm_num), IsPositiveExponent.mk ((unitValueChart_isExponent_natCast 5).of_eq (by norm_num)) (by norm_num),
    IsPositiveExponent.mk ((unitValueChart_isExponent_natCast 5).of_eq (by norm_num)) (by norm_num), IsPositiveExponent.mk ((unitValueChart_isExponent_natCast 17).of_eq (by norm_num)) (by norm_num),
    IsPositiveExponent.mk ((unitValueChart_isExponent_natCast 6).of_eq (by norm_num)) (by norm_num), IsPositiveExponent.mk ((unitValueChart_isExponent_natCast 4).of_eq (by norm_num)) (by norm_num),
    IsPositiveExponent.mk ((unitValueChart_isExponent_natCast 17).of_eq (by norm_num)) (by norm_num)⟩

example : ∃ ga : ℝ, unitValueChart.IsExponent (ga - ∑ j : Fin 1, |(fun _ => (1 : ℝ)) j| / ((1 : ℕ) : ℝ)) :=
  ⟨3, (unitValueChart_isExponent_natCast 2).of_eq (by norm_num)⟩

end Foliation.CodimOne.ExponentLists
