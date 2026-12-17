import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.ChainToZeroPotential
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.StableDiscs
import Desingularization.LogResolution.AbhyankarInequality.ClosureField
open scoped NNReal
open Polynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace StrassmannPreparation

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

def TendsToZero (x : ℕ → Ω) : Prop := ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ M, N ≤ M → w (x M) < ε

noncomputable def hassePartialSum (a : ℕ → Ω) (y : Ω) (t M : ℕ) : Ω :=
  ∑ j ∈ Finset.range M, (j.choose t : Ω) * a j * y ^ j

def IsStrassmannIndex (a : ℕ → Ω) (r : ℝ≥0) (N : ℕ) : Prop :=
  a N ≠ 0 ∧ (∀ j, w (a j) * r ^ j ≤ w (a N) * r ^ N) ∧ (∀ j, N < j → w (a j) * r ^ j < w (a N) * r ^ N) ∧
    ∀ ε : ℝ≥0, 0 < ε → ∃ J, ∀ j, J ≤ j → w (a j) * r ^ j < ε

variable {w}

private lemma valuation_sub_lt {x y : Ω} {ε : ℝ≥0} (hx : w x < ε) (hy : w y < ε) : w (x - y) < ε := by
  rw [sub_eq_add_neg]; exact w.map_add_lt hx (by rwa [Valuation.map_neg])

private lemma valuation_natCast_le_one (n : ℕ) : w (n : Ω) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact le_trans (w.map_add _ _) (max_le ih (by simp))

lemma tendsToZero_add {x y : ℕ → Ω} (hx : TendsToZero w x) (hy : TendsToZero w y) : TendsToZero w (fun M => x M + y M) := by
  intro ε hε
  obtain ⟨N₁, h₁⟩ := hx ε hε
  obtain ⟨N₂, h₂⟩ := hy ε hε
  exact ⟨max N₁ N₂, fun M hM => w.map_add_lt (h₁ M (le_of_max_le_left hM)) (h₂ M (le_of_max_le_right hM))⟩

lemma tendsToZero_sub {x y : ℕ → Ω} (hx : TendsToZero w x) (hy : TendsToZero w y) : TendsToZero w (fun M => x M - y M) := by
  intro ε hε
  obtain ⟨N₁, h₁⟩ := hx ε hε
  obtain ⟨N₂, h₂⟩ := hy ε hε
  exact ⟨max N₁ N₂, fun M hM => valuation_sub_lt (h₁ M (le_of_max_le_left hM)) (h₂ M (le_of_max_le_right hM))⟩

lemma tendsToZero_const_mul {x : ℕ → Ω} (c : Ω) (hx : TendsToZero w x) : TendsToZero w (fun M => c * x M) := by
  intro ε hε
  by_cases hc : c = 0
  · exact ⟨0, fun M _ => by simp [hc, hε]⟩
  have hwc : 0 < w c := (Valuation.pos_iff w).2 hc
  obtain ⟨N, hN⟩ := hx (ε / w c) (div_pos hε hwc)
  refine ⟨N, fun M hM => ?_⟩
  rw [map_mul]
  have := hN M hM
  rw [lt_div_iff₀ hwc] at this
  rwa [mul_comm]

lemma tendsToZero_of_le {x y : ℕ → Ω} (hy : TendsToZero w y) (hle : ∀ M, w (x M) ≤ w (y M)) : TendsToZero w x := by
  intro ε hε
  obtain ⟨N, hN⟩ := hy ε hε
  exact ⟨N, fun M hM => lt_of_le_of_lt (hle M) (hN M hM)⟩

lemma tendsToZero_comp_succ {x : ℕ → Ω} (hx : TendsToZero w x) : TendsToZero w (fun M => x (M + 1)) := by
  intro ε hε
  obtain ⟨N, hN⟩ := hx ε hε
  exact ⟨N, fun M hM => hN (M + 1) (by omega)⟩

lemma isZeroOfOrderAtLeast_iff {a : ℕ → Ω} {y : Ω} (hy : y ≠ 0) (m : ℕ) :
    IsZeroOfOrderAtLeast w a y m ↔ ∀ t < m, TendsToZero w (hassePartialSum a y t) := by
  have key : ∀ t M, (∑ j ∈ Finset.range M, (j.choose t : Ω) * a j * y ^ (j - t)) * y ^ t = hassePartialSum a y t M := by
    intro t M
    rw [hassePartialSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hjt : j < t
    · simp [Nat.choose_eq_zero_of_lt hjt]
    · push Not at hjt
      rw [mul_assoc, pow_sub_mul_pow y hjt]
  have hwy : 0 < w y := (Valuation.pos_iff w).2 hy
  constructor
  · intro h t ht ε hε
    obtain ⟨N, hN⟩ := h t ht (ε / w y ^ t) (div_pos hε (pow_pos hwy t))
    refine ⟨N, fun M hM => ?_⟩
    have := hN M hM
    rw [zero_sub, Valuation.map_neg, lt_div_iff₀ (pow_pos hwy t)] at this
    rw [← key, map_mul, map_pow]; exact this
  · intro h t ht ε hε
    obtain ⟨N, hN⟩ := h t ht (ε * w y ^ t) (mul_pos hε (pow_pos hwy t))
    refine ⟨N, fun M hM => ?_⟩
    have := hN M hM
    rw [← key, map_mul, map_pow] at this
    rw [zero_sub, Valuation.map_neg]
    exact lt_of_mul_lt_mul_right this (zero_le)

lemma hassePartialSum_succ (a : ℕ → Ω) (y : Ω) (t M : ℕ) : hassePartialSum a y t (M + 1) = hassePartialSum a y t M + (M.choose t : Ω) * a M * y ^ M := by
  simp [hassePartialSum, Finset.sum_range_succ]

section
variable {a b : ℕ → Ω} {z y : Ω}

lemma hassePartialSum_zero_succ_eq_of_factor (h0 : a 0 = -(z * b 0)) (hs : ∀ j, a (j + 1) = b j - z * b (j + 1)) (M : ℕ) :
    hassePartialSum a y 0 (M + 1) = (y - z) * hassePartialSum b y 0 M - z * ((M.choose 0 : Ω) * (b M * y ^ M)) := by
  induction M with
  | zero => simp [hassePartialSum, h0]
  | succ M ih =>
    rw [hassePartialSum_succ a, ih, hassePartialSum_succ b, hs]
    simp only [Nat.choose_zero_right, Nat.cast_one]
    ring

lemma hassePartialSum_succ_succ_eq_of_factor (h0 : a 0 = -(z * b 0)) (hs : ∀ j, a (j + 1) = b j - z * b (j + 1)) (s M : ℕ) :
    hassePartialSum a y (s + 1) (M + 1) = (y - z) * hassePartialSum b y (s + 1) M + y * hassePartialSum b y s M
      - z * ((M.choose (s + 1) : Ω) * (b M * y ^ M)) := by
  induction M with
  | zero => simp [hassePartialSum]
  | succ M ih =>
    rw [hassePartialSum_succ a, ih, hassePartialSum_succ b, hassePartialSum_succ b, hs, Nat.choose_succ_succ']
    push_cast
    ring

end

section
variable {a b : ℕ → Ω} {z y : Ω}

lemma tendsToZero_mul_choose_mul (hbd : TendsToZero w (fun M => b M * y ^ M)) (t : ℕ) :
    TendsToZero w (fun M => z * ((M.choose t : Ω) * (b M * y ^ M))) :=
  tendsToZero_const_mul z (tendsToZero_of_le hbd (fun M => by
    rw [map_mul]; exact mul_le_of_le_one_left (zero_le) (valuation_natCast_le_one _)))

lemma tendsToZero_hassePartialSum_of_factor (h0 : a 0 = -(z * b 0)) (hs : ∀ j, a (j + 1) = b j - z * b (j + 1)) (hyz : y - z ≠ 0)
    (hbd : TendsToZero w (fun M => b M * y ^ M)) (m : ℕ) (ha : ∀ t < m, TendsToZero w (hassePartialSum a y t)) :
    ∀ t < m, TendsToZero w (hassePartialSum b y t) := by
  intro t
  induction t with
  | zero =>
    intro ht
    have heq : hassePartialSum b y 0 = fun M => (y - z)⁻¹ * (hassePartialSum a y 0 (M + 1) + z * ((M.choose 0 : Ω) * (b M * y ^ M))) := by
      funext M; rw [hassePartialSum_zero_succ_eq_of_factor h0 hs M, sub_add_cancel, inv_mul_cancel_left₀ hyz]
    rw [heq]
    exact tendsToZero_const_mul _ (tendsToZero_add (tendsToZero_comp_succ (ha 0 ht)) (tendsToZero_mul_choose_mul hbd 0))
  | succ s ih =>
    intro ht
    have heq : hassePartialSum b y (s + 1) = fun M => (y - z)⁻¹ * (hassePartialSum a y (s + 1) (M + 1) - y * hassePartialSum b y s M
        + z * ((M.choose (s + 1) : Ω) * (b M * y ^ M))) := by
      funext M
      rw [hassePartialSum_succ_succ_eq_of_factor h0 hs s M]
      have : (y - z) * hassePartialSum b y (s + 1) M + y * hassePartialSum b y s M - z * ((M.choose (s + 1) : Ω) * (b M * y ^ M))
          - y * hassePartialSum b y s M + z * ((M.choose (s + 1) : Ω) * (b M * y ^ M)) = (y - z) * hassePartialSum b y (s + 1) M := by ring
      rw [this, inv_mul_cancel_left₀ hyz]
    rw [heq]
    exact tendsToZero_const_mul _ (tendsToZero_add (tendsToZero_sub (tendsToZero_comp_succ (ha (s + 1) ht)) (tendsToZero_const_mul y (ih (by omega)))) (tendsToZero_mul_choose_mul hbd (s + 1)))

lemma tendsToZero_hassePartialSum_of_factor_at_root (h0 : a 0 = -(z * b 0)) (hs : ∀ j, a (j + 1) = b j - z * b (j + 1)) (hz : z ≠ 0)
    (hbd : TendsToZero w (fun M => b M * z ^ M)) (m : ℕ) (ha : ∀ t < m, TendsToZero w (hassePartialSum a z t)) :
    ∀ t < m - 1, TendsToZero w (hassePartialSum b z t) := by
  intro t ht
  have heq : hassePartialSum b z t = fun M => z⁻¹ * (hassePartialSum a z (t + 1) (M + 1) + z * ((M.choose (t + 1) : Ω) * (b M * z ^ M))) := by
    funext M
    rw [hassePartialSum_succ_succ_eq_of_factor h0 hs t M, sub_self, zero_mul, zero_add, sub_add_cancel, inv_mul_cancel_left₀ hz]
  rw [heq]
  exact tendsToZero_const_mul _ (tendsToZero_add (tendsToZero_comp_succ (ha (t + 1) (by omega))) (tendsToZero_mul_choose_mul hbd (t + 1)))

end

lemma exists_factor_of_isStrassmannIndex {a : ℕ → Ω} {r : ℝ≥0} {N : ℕ} {z : Ω} (hr : 0 < r) (hz : w z = r) (hI : IsStrassmannIndex w a r N)
    (hf : TendsToZero w (hassePartialSum a z 0)) :
    1 ≤ N ∧ ∃ b : ℕ → Ω, IsStrassmannIndex w b r (N - 1) ∧ a 0 = -(z * b 0) ∧ ∀ j, a (j + 1) = b j - z * b (j + 1) := by
  obtain ⟨haN, hle, hlt, htend⟩ := hI
  set S : ℕ → Ω := hassePartialSum a z 0 with hSdef
  have hSs : ∀ j, S (j + 1) = S j + a j * z ^ j := by
    intro j; rw [hSdef, hassePartialSum_succ]; simp
  have hS0 : S 0 = 0 := by simp [hSdef, hassePartialSum]
  have hz0 : z ≠ 0 := by
    intro h; rw [h, map_zero] at hz; exact (ne_of_lt hr) hz
  set A := w (a N) * r ^ N with hAdef
  have hA : 0 < A := mul_pos ((Valuation.pos_iff w).2 haN) (pow_pos hr N)
  have hterm : ∀ j, w (a j * z ^ j) = w (a j) * r ^ j := by
    intro j; rw [map_mul, map_pow, hz]
  have hS_le : ∀ j, w (S j) ≤ A := by
    intro j
    induction j with
    | zero => rw [hS0, map_zero]; exact zero_le
    | succ j ih => rw [hSs]; exact le_trans (w.map_add _ _) (max_le ih (by rw [hterm]; exact hle j))
  have hS_lt : ∀ j, N < j → w (S j) < A := by
    obtain ⟨M₀, hM₀⟩ := hf A hA
    have key : ∀ k j, N < j → w (S (j + k)) < A → w (S j) < A := by
      intro k
      induction k with
      | zero => intro j _ h; simpa using h
      | succ k ih =>
        intro j hj h
        apply ih j hj
        have e : S (j + k) = S (j + (k + 1)) - a (j + k) * z ^ (j + k) := by
          rw [show j + (k + 1) = (j + k) + 1 by omega, hSs]; ring
        rw [e]
        exact valuation_sub_lt h (by rw [hterm]; exact hlt _ (by omega))
    intro j hj
    exact key M₀ j hj (hM₀ (j + M₀) (by omega))
  have hSN : w (S N) = A := by
    apply le_antisymm (hS_le N)
    by_contra h
    push Not at h
    have e : a N * z ^ N = S (N + 1) - S N := by rw [hSs]; ring
    have := valuation_sub_lt (hS_lt (N + 1) (by omega)) h
    rw [← e, hterm] at this
    exact lt_irrefl _ this
  have hN1 : 1 ≤ N := by
    by_contra h
    have h0 : N = 0 := by omega
    rw [h0, hS0, map_zero] at hSN
    rw [← hSN] at hA
    exact lt_irrefl _ hA
  refine ⟨hN1, ?_⟩
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  set b : ℕ → Ω := fun j => -(S (j + 1)) * (z ^ (j + 1))⁻¹ with hbdef
  have hb : ∀ j, w (b j) * r ^ j * r = w (S (j + 1)) := by
    intro j
    rw [hbdef]
    simp only [map_mul, Valuation.map_neg, map_inv₀, map_pow, hz]
    rw [mul_assoc, ← pow_succ, inv_mul_cancel_right₀ (pow_ne_zero _ (ne_of_gt hr))]
  refine ⟨b, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro h
    have := hb N'
    rw [h, map_zero, zero_mul, zero_mul, hSN] at this
    exact (ne_of_gt hA) this.symm
  · intro j
    refine le_of_mul_le_mul_right ?_ hr
    rw [hb, hb, hSN]; exact hS_le _
  · intro j hj
    refine lt_of_mul_lt_mul_right ?_ hr.le
    rw [hb, hb, hSN]; exact hS_lt _ (by omega)
  · intro ε hε
    obtain ⟨J, hJ⟩ := hf (ε * r) (mul_pos hε hr)
    refine ⟨J, fun j hj => ?_⟩
    refine lt_of_mul_lt_mul_right ?_ hr.le
    rw [hb]; exact hJ (j + 1) (by omega)
  · have hS1 : S 1 = a 0 := by rw [hSs, hS0]; simp
    rw [hbdef]; simp only
    rw [hS1, zero_add, pow_one]
    field_simp
  · intro j
    rw [hbdef]; simp only
    rw [hSs (j + 1)]
    field_simp
    ring

theorem sum_zeroOrder_le_of_isStrassmannIndex {r : ℝ≥0} (hr : 0 < r) : ∀ (N : ℕ) (a : ℕ → Ω), IsStrassmannIndex w a r N → ∀ (Z : Finset Ω) (m : Ω → ℕ),
    (∀ z ∈ Z, w z = r ∧ ∀ t < m z, TendsToZero w (hassePartialSum a z t)) → ∑ z ∈ Z, m z ≤ N := by
  classical
  intro N
  induction N with
  | zero =>
    intro a hI Z m hZ
    by_contra h
    obtain ⟨z, hz, hmz⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ z ∈ Z, m z ≠ 0)
    have := (exists_factor_of_isStrassmannIndex hr (hZ z hz).1 hI ((hZ z hz).2 0 (by omega))).1
    omega
  | succ N ih =>
    intro a hI Z m hZ
    by_cases h0 : ∑ z ∈ Z, m z = 0
    · omega
    obtain ⟨z₀, hz₀, hmz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
    have hr₀ := (hZ z₀ hz₀).1
    obtain ⟨-, b, hIb, hb0, hbs⟩ := exists_factor_of_isStrassmannIndex hr hr₀ hI ((hZ z₀ hz₀).2 0 (by omega))
    simp only [Nat.add_sub_cancel] at hIb
    have hbd : ∀ y : Ω, w y = r → TendsToZero w (fun M => b M * y ^ M) := by
      intro y hy ε hε
      obtain ⟨J, hJ⟩ := hIb.2.2.2 ε hε
      exact ⟨J, fun M hM => by rw [map_mul, map_pow, hy]; exact hJ M hM⟩
    have hne : ∀ y : Ω, w y = r → y ≠ 0 := by
      intro y hy h; rw [h, map_zero] at hy; exact (ne_of_lt hr) hy
    have key := ih b hIb Z (Function.update m z₀ (m z₀ - 1)) (by
      intro z hz
      refine ⟨(hZ z hz).1, ?_⟩
      by_cases hzz : z = z₀
      · subst hzz
        rw [Function.update_self]
        exact tendsToZero_hassePartialSum_of_factor_at_root hb0 hbs (hne z hr₀) (hbd z hr₀) (m z) (hZ z hz).2
      · rw [Function.update_of_ne hzz]
        exact tendsToZero_hassePartialSum_of_factor hb0 hbs (sub_ne_zero.2 hzz) (hbd z (hZ z hz).1) (m z) (hZ z hz).2)
    rw [Finset.sum_update_of_mem hz₀, Finset.sdiff_singleton_eq_erase] at key
    rw [← Finset.add_sum_erase Z m hz₀]
    omega

end StrassmannPreparation

namespace StrassmannPreparation

theorem exists_mem_sub_lt_of_mem_closureSubfield {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {κ : Subfield Ω}
    (l : IntermediateField κ Ω) {a : Ω} (ha : a ∈ closureSubfield w (l : Set Ω)) :
    ∀ ε : ℝ≥0, 0 < ε → ∃ g ∈ l, w (a - g) < ε := by
  have hle : closureSubfield w (l : Set Ω) ≤ (Desingularization.LogResolution.Henselization.SeparableClosureField.closureField w l).toSubfield := by
    unfold closureSubfield
    rw [Subfield.closure_le]
    intro x hx
    exact hx
  exact hle ha

theorem infDist_closureSubfield {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {κ : Subfield Ω}
    (l : IntermediateField κ Ω) (U : Ω) :
    infDist w U (closureSubfield w (l : Set Ω) : Set Ω) = infDist w U (l : Set Ω) := by
  apply le_antisymm
  · apply le_ciInf
    intro c
    have hc : (c : Ω) ∈ closureSubfield w (l : Set Ω) := by
      apply Subfield.subset_closure
      intro ε hε
      exact ⟨c, c.2, by rw [sub_self, map_zero]; exact hε⟩
    exact RootProximity.infDist_le_valuation_sub w U _ c hc
  · apply le_ciInf
    intro c
    by_contra hlt
    push Not at hlt
    have hpos : 0 < infDist w U (l : Set Ω) := lt_of_le_of_lt (zero_le) hlt
    obtain ⟨g, hg, hcg⟩ := exists_mem_sub_lt_of_mem_closureSubfield w l c.2 _ hpos
    have h1 : w (U - g) < infDist w U (l : Set Ω) := by
      have : U - g = (U - c) + (c - g) := by ring
      rw [this]; exact w.map_add_lt hlt hcg
    have h2 : infDist w U (l : Set Ω) ≤ w (U - g) :=
      ciInf_le' (fun c : (l : Set Ω) => w (U - c)) ⟨g, hg⟩
    exact absurd h2 (not_le.mpr h1)

end StrassmannPreparation

namespace StrassmannPreparation

variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

lemma exists_isStrassmannIndex (a : ℕ → Ω) {r : ℝ≥0} (hr : 0 < r) (hne : ∃ j, a j ≠ 0)
    (ht : ∀ ε : ℝ≥0, 0 < ε → ∃ J, ∀ j, J ≤ j → w (a j) * r ^ j < ε) : ∃ N, IsStrassmannIndex w a r N := by
  classical
  obtain ⟨j₀, hj₀⟩ := hne
  set f : ℕ → ℝ≥0 := fun j => w (a j) * r ^ j with hfdef
  have hc₀ : 0 < f j₀ := mul_pos ((Valuation.pos_iff w).2 hj₀) (pow_pos hr j₀)
  obtain ⟨J, hJ⟩ := ht (f j₀) hc₀
  have hj₀J : j₀ < J := by
    by_contra h; push Not at h; exact lt_irrefl _ (hJ j₀ h)
  have hT : (Finset.range J).Nonempty := ⟨j₀, Finset.mem_range.2 hj₀J⟩
  set A := (Finset.range J).sup' hT f with hAdef
  have hfA : ∀ j, f j ≤ A := by
    intro j
    by_cases hj : j < J
    · exact Finset.le_sup' f (Finset.mem_range.2 hj)
    · push Not at hj
      exact le_trans (le_of_lt (hJ j hj)) (Finset.le_sup' f (Finset.mem_range.2 hj₀J))
  have hc₀A : f j₀ ≤ A := hfA j₀
  obtain ⟨i, hi, hiA⟩ := Finset.exists_mem_eq_sup' hT f
  set F := (Finset.range J).filter (fun j => f j = A) with hFdef
  have hF : F.Nonempty := ⟨i, Finset.mem_filter.2 ⟨hi, hiA.symm⟩⟩
  set N := F.max' hF
  have hNF : N ∈ F := F.max'_mem hF
  have hNA : f N = A := (Finset.mem_filter.1 hNF).2
  refine ⟨N, ?_, ?_, ?_, ?_⟩
  · intro h
    have : f N = 0 := by simp [hfdef, h]
    rw [hNA] at this
    rw [this] at hc₀A
    exact (ne_of_gt hc₀) (le_antisymm hc₀A zero_le)
  · intro j; show f j ≤ f N; rw [hNA]; exact hfA j
  · intro j hj
    show f j < f N
    rw [hNA]
    by_cases hjJ : j < J
    · refine lt_of_le_of_ne (hfA j) (fun h => ?_)
      have hjF : j ∈ F := Finset.mem_filter.2 ⟨Finset.mem_range.2 hjJ, h⟩
      have := F.le_max' j hjF
      omega
    · push Not at hjJ
      exact lt_of_lt_of_le (hJ j hjJ) hc₀A
  · exact ht

lemma valuation_eq_of_inPotentialRegion {l : Set Ω} (h0 : (0 : Ω) ∈ l) {U z : Ω} (hz : InPotentialRegion w l U z) : w z = w U := by
  have h1 : w (U - z) < w U := by simpa using hz.2 0 h0
  apply le_antisymm
  · have : z = U - (U - z) := by ring
    rw [this]
    exact le_trans (w.map_sub _ _) (max_le le_rfl h1.le)
  · have : U = z + (U - z) := by ring
    have h2 : w U ≤ max (w z) (w (U - z)) := by
      conv_lhs => rw [this]
      exact w.map_add _ _
    rcases le_max_iff.1 h2 with h | h
    · exact h
    · exact absurd h (not_le.2 h1)

lemma exists_bound_sum_zeroOrder_inPotentialRegion {l : Set Ω} (h0 : (0 : Ω) ∈ l) {U ψ : Ω} (hψ : ψ ≠ 0) (Ψ : ℕ → Ω)
    (hsum : ValuationHasSum w (fun j => Ψ j * U ^ j) ψ) :
    ∃ N : ℕ, ∀ (Z : Finset Ω) (m : Ω → ℕ), (∀ z ∈ Z, InPotentialRegion w l U z ∧ IsZeroOfOrderAtLeast w Ψ z (m z)) →
      ∑ z ∈ Z, m z ≤ N := by
  by_cases hU : w U = 0
  · refine ⟨0, fun Z m hZ => ?_⟩
    rw [Finset.sum_eq_zero]
    intro z hz
    have := (hZ z hz).1.2 0 h0
    rw [sub_zero, hU] at this
    exact absurd this (not_lt.2 zero_le)
  have hr : 0 < w U := lt_of_le_of_ne zero_le (Ne.symm hU)
  have hne : ∃ j, Ψ j ≠ 0 := by
    by_contra h
    push Not at h
    have hwψ : 0 < w ψ := (Valuation.pos_iff w).2 hψ
    obtain ⟨N, hN⟩ := hsum (w ψ) hwψ
    have := hN N le_rfl
    simp [h] at this
  have ht : ∀ ε : ℝ≥0, 0 < ε → ∃ J, ∀ j, J ≤ j → w (Ψ j) * w U ^ j < ε := by
    intro ε hε
    obtain ⟨J, hJ⟩ := hsum ε hε
    refine ⟨J, fun j hj => ?_⟩
    have e : Ψ j * U ^ j = (ψ - ∑ i ∈ Finset.range j, Ψ i * U ^ i) - (ψ - ∑ i ∈ Finset.range (j + 1), Ψ i * U ^ i) := by
      rw [Finset.sum_range_succ]; ring
    have := valuation_sub_lt (hJ j hj) (hJ (j + 1) (by omega))
    rw [← e, map_mul, map_pow] at this
    exact this
  obtain ⟨N, hN⟩ := exists_isStrassmannIndex Ψ hr hne ht
  refine ⟨N, fun Z m hZ => sum_zeroOrder_le_of_isStrassmannIndex hr N Ψ hN Z m (fun z hz => ?_)⟩
  have hwz := valuation_eq_of_inPotentialRegion h0 (hZ z hz).1
  have hz0 : z ≠ 0 := by
    intro h; rw [h, map_zero] at hwz; exact hU hwz.symm
  exact ⟨hwz, (isZeroOfOrderAtLeast_iff hz0 (m z)).1 (hZ z hz).2⟩

end StrassmannPreparation

variable (p : ℕ) [Fact p.Prime]

theorem existsPrepared_of_discsStable : ExistsPreparedOfDiscsStable.{u} p := by
  intro Ω _ _ _ w hw κ₀ K₀ n r₀ d₀ ψ hψ hE σ hpos hDS
  classical
  have heq := StrassmannPreparation.infDist_closureSubfield w σ.l σ.U
  obtain ⟨s₀, hs₀, hst⟩ := id hDS
  obtain ⟨⟨τ, hτi, hτ⟩, hstab⟩ := hst s₀ le_rfl hs₀
  have hρpos : 0 < infDist w σ.U (σ.l : Set Ω) := lt_of_le_of_lt (zero_le) hs₀
  have hex : ∃ j, 1 ≤ j ∧ ∃ a ∈ σ.l, w (σ.U ^ p ^ j - a) < infDist w σ.U (σ.l : Set Ω) ^ p ^ j := by
    obtain ⟨j, hj1, -, a, ha, hlt⟩ := existsFrobeniusApproxOfStableDisc p Ω w (closureSubfield w (σ.l : Set Ω)) σ.U s₀
      (by rw [heq]; exact hρpos) (by rw [heq]; exact hs₀) hstab τ hτi hτ
    rw [heq] at hlt
    have hq : 0 < infDist w σ.U (σ.l : Set Ω) ^ p ^ j := pow_pos hρpos _
    obtain ⟨g, hg, hag⟩ := StrassmannPreparation.exists_mem_sub_lt_of_mem_closureSubfield w σ.l ha _ hq
    refine ⟨j, hj1, g, hg, ?_⟩
    have : σ.U ^ p ^ j - g = (σ.U ^ p ^ j - a) + (a - g) := by ring
    rw [this]; exact w.map_add_lt hlt hag
  obtain ⟨a, ha, hlt⟩ := (Nat.find_spec hex).2
  refine ⟨Nat.find hex, a, (Nat.find_spec hex).1, ha, hlt, ?_, hDS⟩
  intro j' hj' hj1 b hb
  by_contra hc
  push Not at hc
  exact Nat.find_min hex hj' ⟨hj1, b, hb, hc⟩

theorem potentialAndDegree_finite : PotentialAndDegreeFinite.{u} p := by
  intro Ω _ _ _ w hw κ₀ K₀ n r₀ d₀ ψ hψ hE σ
  classical
  obtain ⟨N, hN⟩ := StrassmannPreparation.exists_bound_sum_zeroOrder_inPotentialRegion (w := w) (l := (σ.l : Set Ω)) σ.l.zero_mem hψ σ.Ψ σ.hψ
  constructor
  · have hle : σ.potential ≤ (N : ℕ∞) := by
      unfold UniformizationState.potential potential
      refine iSup_le fun Z => iSup_le fun m => iSup_le fun hZ => ?_
      exact_mod_cast hN Z m hZ
    exact lt_of_le_of_lt hle (ENat.coe_lt_top N)
  · have hfin : {z : Ω | InPotentialRegion w (σ.l : Set Ω) σ.U z ∧ IsZeroOfOrderAtLeast w σ.Ψ z 1}.Finite := by
      by_contra hinf
      obtain ⟨Z, hZsub, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (N + 1)
      have := hN Z (fun _ => 1) (fun z hz => hZsub hz)
      simp [hcard] at this
    have hle : σ.degree ≤ ((∑ z ∈ hfin.toFinset, (minpoly (closureSubfield w (σ.l : Set Ω)) z).natDegree : ℕ) : ℕ∞) := by
      unfold UniformizationState.degree zeroDegreeSum
      refine iSup_le fun Z => iSup_le fun hZ => ?_
      exact_mod_cast Finset.sum_le_sum_of_subset (fun z hz => (Set.Finite.mem_toFinset hfin).2 (hZ z hz))
    exact lt_of_le_of_lt hle (ENat.coe_lt_top _)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
