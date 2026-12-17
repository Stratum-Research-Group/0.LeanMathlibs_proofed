import LargeCharacteristic.RealValuation
import LargeCharacteristic.WeightedCentre
import LargeCharacteristic.Foundations.CentreIdeals
import LargeCharacteristic.LimitLemma.CentreValuation

noncomputable section

namespace LargeCharacteristic

open Polynomial
open scoped ENNReal NNReal

def gaussValue {L : Type*} [CommRing L] (v : RealValuation L) (t : ℝ) (W : L[X]) : WithTop ℝ :=
  (Finset.range (W.natDegree + 1)).inf fun i => v (W.coeff i) + (((i : ℝ) * t : ℝ) : WithTop ℝ)

section Extension

variable {L E : Type*} [Field L] [Field E] [Algebra L E]

private theorem valExt_centre_iff {σ k : Type*} [Fintype σ] [Field k] (C : Centre σ k)
    (g : MvPowerSeries σ k) (a : ℝ) :
    (a : WithTop ℝ) ≤ centreValuation C g ↔ g ∈ C.ideal a := by
  rw [centreValuation_apply]
  by_cases ha : a ≤ 0
  · rw [C.ideal_of_nonpos ha]
    refine ⟨fun _ => Submodule.mem_top, fun _ => ?_⟩
    refine le_trans ?_ (centreValuation_toWithTop_monotone (show (0 : ℝ≥0∞) ≤ C.value g from zero_le))
    rw [centreValuation_toWithTop_zero]
    exact_mod_cast ha
  rw [not_le] at ha
  constructor
  · intro h
    rw [C.ideal_eq_iInf_lt a]
    refine Submodule.mem_iInf _ |>.2 fun a' => Submodule.mem_iInf _ |>.2 fun ha' => ?_
    by_cases ha'0 : a' ≤ 0
    · rw [C.ideal_of_nonpos ha'0]
      exact Submodule.mem_top
    rw [not_le] at ha'0
    set a'' : ℝ≥0 := ⟨a', ha'0.le⟩ with ha''
    have hlt : (a'' : ℝ≥0∞) < C.value g := by
      induction hx : C.value g using ENNReal.recTopCoe with
      | top => exact ENNReal.coe_lt_top
      | coe y =>
        rw [hx, centreValuation_toWithTop_coe, WithTop.coe_le_coe] at h
        rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
        exact lt_of_lt_of_le ha' h
    obtain ⟨b, hb, hab⟩ : ∃ b : ℝ≥0, g ∈ C.ideal b ∧ (a'' : ℝ≥0∞) < b := by
      simpa [Centre.value, lt_iSup_iff] using hlt
    refine C.ideal_antitone ?_ hb
    have := ENNReal.coe_lt_coe.1 hab
    exact (NNReal.coe_lt_coe.2 this).le
  · intro h
    have := C.le_value (a := ⟨a, ha.le⟩) h
    exact centreValuation_toWithTop_monotone this

theorem Centre.exists_realValuation_fractionRing {σ k : Type*} [Fintype σ] [Field k]
    (C : Centre σ k) :
    ∃ v : RealValuation (FractionRing (MvPowerSeries σ k)), ∀ (g : MvPowerSeries σ k) (a : ℝ),
      ((a : WithTop ℝ) ≤ v (algebraMap (MvPowerSeries σ k) (FractionRing (MvPowerSeries σ k)) g)
        ↔ g ∈ C.ideal a) := by
  have hmem : ∀ s : MvPowerSeries σ k, s ∈ Valuation.supp (R := MvPowerSeries σ k)
      (Γ₀ := Multiplicative (WithTop ℝ)ᵒᵈ) (centreValuation C) ↔ s = 0 := by
    intro s
    refine ⟨fun hsupp0 => ?_, fun hs => hs ▸ Ideal.zero_mem _⟩
    have hsupp : centreValuation C s = ⊤ := (AddValuation.mem_supp_iff _ _).1 hsupp0
    rw [centreValuation_apply] at hsupp
    by_contra hs0
    apply C.value_ne_top hs0
    induction hx : C.value s using ENNReal.recTopCoe with
    | top => rfl
    | coe y =>
      rw [hx, centreValuation_toWithTop_coe] at hsupp
      exact absurd hsupp WithTop.coe_ne_top
  have hbot : Valuation.supp (R := MvPowerSeries σ k) (Γ₀ := Multiplicative (WithTop ℝ)ᵒᵈ)
      (centreValuation C) = ⊥ := by
    ext s
    rw [hmem, Ideal.mem_bot]
  have : (Valuation.supp (R := MvPowerSeries σ k) (Γ₀ := Multiplicative (WithTop ℝ)ᵒᵈ)
      (centreValuation C)).IsPrime := hbot ▸ Ideal.isPrime_bot
  have hS : nonZeroDivisors (MvPowerSeries σ k) ≤
      (Valuation.supp (R := MvPowerSeries σ k) (Γ₀ := Multiplicative (WithTop ℝ)ᵒᵈ)
        (centreValuation C)).primeCompl := by
    intro s hs hsupp0
    exact nonZeroDivisors.ne_zero hs ((hmem s).1 hsupp0)
  refine ⟨Valuation.extendToLocalization (v := (centreValuation C :
    Valuation (MvPowerSeries σ k) (Multiplicative (WithTop ℝ)ᵒᵈ))) hS
    (FractionRing (MvPowerSeries σ k)), fun g a => ?_⟩
  have e : (Valuation.extendToLocalization (v := (centreValuation C :
      Valuation (MvPowerSeries σ k) (Multiplicative (WithTop ℝ)ᵒᵈ))) hS
      (FractionRing (MvPowerSeries σ k)) :
      RealValuation (FractionRing (MvPowerSeries σ k)))
        (algebraMap (MvPowerSeries σ k) (FractionRing (MvPowerSeries σ k)) g) =
        centreValuation C g :=
    Valuation.extendToLocalization_apply_map_apply _ _ _ g
  exact ⟨fun h => (valExt_centre_iff C g a).1 (le_of_le_of_eq h e),
    fun h => le_of_le_of_eq ((valExt_centre_iff C g a).2 h) e.symm⟩

private def valExt_subring (v : RealValuation L) : ValuationSubring L :=
  ValuationSubring.ofSubring
    { carrier := {y | 0 ≤ v y}
      mul_mem' := fun {a b} ha hb => by
        show 0 ≤ v (a * b)
        rw [AddValuation.map_mul]
        exact add_nonneg ha hb
      one_mem' := by
        show 0 ≤ v 1
        rw [AddValuation.map_one]
      add_mem' := fun {a b} ha hb => le_trans (le_min ha hb) (v.map_add a b)
      zero_mem' := by
        show 0 ≤ v 0
        rw [AddValuation.map_zero]
        exact le_top
      neg_mem' := fun {a} ha => by
        show 0 ≤ v (-a)
        rw [AddValuation.map_neg]
        exact ha }
    (fun x => by
      by_cases hx : x = 0
      · left
        show 0 ≤ v x
        rw [hx, AddValuation.map_zero]
        exact le_top
      · by_contra h
        push Not at h
        obtain ⟨h1, h2⟩ := h
        have h1 : v x < 0 := not_le.1 h1
        have h2 : v x⁻¹ < 0 := not_le.1 h2
        have hsum : v x + v x⁻¹ = 0 := by
          rw [← AddValuation.map_mul, mul_inv_cancel₀ hx, AddValuation.map_one]
        obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt h1)
        obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt h2)
        rw [← hr, ← hs, ← WithTop.coe_add] at hsum
        rw [← hr] at h1
        rw [← hs] at h2
        have e : r + s = 0 := by exact_mod_cast hsum
        have h1' : r < 0 := by exact_mod_cast h1
        have h2' : s < 0 := by exact_mod_cast h2
        linarith)

private theorem valExt_mem_subring (v : RealValuation L) (y : L) :
    y ∈ valExt_subring v ↔ 0 ≤ v y :=
  ValuationSubring.mem_ofSubring _ _ _

private theorem valExt_exists_subring (v : RealValuation L) :
    ∃ B : ValuationSubring E, ∀ y : L, algebraMap L E y ∈ B ↔ 0 ≤ v y := by
  set O := valExt_subring v
  obtain ⟨B, hsub, hloc⟩ :=
    (LocalSubring.map (algebraMap L E) O.toLocalSubring).exists_le_valuationSubring
  refine ⟨B, fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · by_contra hneg
    have hy0 : y ≠ 0 := by
      rintro rfl
      exact hneg (by rw [AddValuation.map_zero]; exact le_top)
    have hinv : y⁻¹ ∈ O := by
      rcases O.mem_or_inv_mem y with h | h
      · exact absurd ((valExt_mem_subring v y).1 h) hneg
      · exact h
    have hmem : algebraMap L E y⁻¹ ∈
        (LocalSubring.map (algebraMap L E) O.toLocalSubring).toSubring := by
      rw [LocalSubring.map_toSubring]
      exact Subring.mem_map.2 ⟨y⁻¹, hinv, rfl⟩
    have hyE : algebraMap L E y ≠ 0 := (_root_.map_ne_zero _).2 hy0
    have hunitB : IsUnit (Subring.inclusion hsub ⟨_, hmem⟩) := by
      refine isUnit_iff_exists_inv.mpr ⟨⟨algebraMap L E y, hy⟩, Subtype.ext ?_⟩
      show algebraMap L E y⁻¹ * algebraMap L E y = 1
      rw [map_inv₀, inv_mul_cancel₀ hyE]
    obtain ⟨b, hb⟩ := (hloc.map_nonunit _ hunitB).exists_right_inv
    have hbE : (b : E) = algebraMap L E y := by
      have h1 := congrArg Subtype.val hb
      change algebraMap L E y⁻¹ * (b : E) = 1 at h1
      rw [map_inv₀] at h1
      field_simp at h1
      exact h1
    have hb2 : (b : E) ∈ O.toLocalSubring.toSubring.map (algebraMap L E) := b.2
    obtain ⟨z, hz, hzy⟩ := Subring.mem_map.1 hb2
    rw [hbE] at hzy
    rw [(algebraMap L E).injective hzy] at hz
    exact hneg ((valExt_mem_subring v y).1 hz)
  · exact hsub (by
      rw [LocalSubring.map_toSubring]
      exact Subring.mem_map.2 ⟨y, (valExt_mem_subring v y).2 hy, rfl⟩)

private theorem valExt_two_max {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (val : Valuation E Γ) (s : Finset ℕ) (f : ℕ → E) (hsum : ∑ i ∈ s, f i = 0) {i0 : ℕ}
    (hi0 : i0 ∈ s) (hmax : ∀ j ∈ s, val (f j) ≤ val (f i0)) (hne : f i0 ≠ 0) :
    ∃ j ∈ s, j ≠ i0 ∧ val (f j) = val (f i0) := by
  by_contra h
  push Not at h
  have hlt : val (∑ j ∈ s.erase i0, f j) < val (f i0) :=
    Valuation.map_sum_lt val (val.ne_zero_iff.2 hne) fun j hj =>
      lt_of_le_of_ne (hmax j (Finset.mem_of_mem_erase hj))
        (h j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))
  rw [← Finset.add_sum_erase s f hi0] at hsum
  have h2 := Valuation.map_add_eq_of_lt_left val hlt
  rw [hsum, map_zero] at h2
  exact hne (val.zero_iff.1 h2.symm)

private theorem valExt_torsion_aux {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (val : Valuation E Γ) {x : E} (hx0 : x ≠ 0) (p : L[X]) {i j : ℕ} (hji : j < i)
    (hval : val (algebraMap L E (p.coeff j) * x ^ j) = val (algebraMap L E (p.coeff i) * x ^ i))
    (hne : algebraMap L E (p.coeff i) * x ^ i ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ ∃ y : L, val (x ^ n) = val (algebraMap L E y) := by
  have hpi : p.coeff i ≠ 0 := by
    intro h
    rw [h, map_zero, zero_mul] at hne
    exact hne rfl
  refine ⟨i - j, Nat.sub_pos_of_lt hji, p.coeff j / p.coeff i, ?_⟩
  have hA : val (algebraMap L E (p.coeff i)) ≠ 0 :=
    val.ne_zero_iff.2 ((_root_.map_ne_zero _).2 hpi)
  have hx : val x ≠ 0 := val.ne_zero_iff.2 hx0
  rw [map_div₀, Valuation.map_div, Valuation.map_pow, eq_div_iff hA]
  rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow] at hval
  have hi : val x ^ i = val x ^ (i - j) * val x ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hji.le]
  rw [hi, ← mul_assoc] at hval
  have := mul_right_cancel₀ (pow_ne_zero j hx) hval
  rw [this, mul_comm]

private theorem valExt_torsion {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (val : Valuation E Γ) (x : E) (hx : IsAlgebraic L x) :
    ∃ n : ℕ, 0 < n ∧ ∃ y : L, val (x ^ n) = val (algebraMap L E y) := by
  by_cases hx0 : x = 0
  · exact ⟨1, one_pos, 0, by rw [hx0, map_zero, pow_one]⟩
  obtain ⟨p, hp, hpx⟩ := hx
  set f : ℕ → E := fun i => algebraMap L E (p.coeff i) * x ^ i with hf
  have hsum : ∑ i ∈ Finset.range (p.natDegree + 1), f i = 0 := by
    rw [← hpx, aeval_eq_sum_range]
    simp only [hf, Algebra.smul_def]
  obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image (Finset.range (p.natDegree + 1))
    (fun i => val (f i)) ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩
  have hne : f i0 ≠ 0 := by
    intro h
    have hlead : f p.natDegree ≠ 0 :=
      mul_ne_zero ((_root_.map_ne_zero _).2 (leadingCoeff_ne_zero.2 hp)) (pow_ne_zero _ hx0)
    have h1 := hmax p.natDegree (Finset.mem_range.2 (Nat.lt_succ_self _))
    rw [h, map_zero] at h1
    exact hlead (val.zero_iff.1 (le_antisymm h1 zero_le))
  obtain ⟨j, -, hji, hval⟩ := valExt_two_max val _ f hsum hi0 hmax hne
  rcases lt_or_gt_of_ne hji with h | h
  · exact valExt_torsion_aux val hx0 p h hval hne
  · refine valExt_torsion_aux val hx0 p h hval.symm ?_
    intro h0
    have h0' : f j = 0 := h0
    rw [h0', map_zero] at hval
    exact hne (val.zero_iff.1 hval.symm)

private theorem valExt_of_link {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    [Algebra.IsAlgebraic L E] (v : RealValuation L) (val : Valuation E Γ)
    (hlink : ∀ y : L, val (algebraMap L E y) ≤ 1 ↔ 0 ≤ v y) :
    ∃ w : RealValuation E, ∀ x : L, w (algebraMap L E x) = v x := by
  classical
  set ι := algebraMap L E with hι

  set vr : L → ℝ := fun y => WithTop.untopD 0 (v y) with hvr_def
  have hvr : ∀ y : L, y ≠ 0 → ((vr y : ℝ) : WithTop ℝ) = v y := by
    intro y hy
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 ((v.ne_top_iff).2 hy)
    rw [hvr_def]
    simp only
    rw [← hr, WithTop.untopD_coe]
  have hvr_mul : ∀ a b : L, a ≠ 0 → b ≠ 0 → vr (a * b) = vr a + vr b := by
    intro a b ha hb
    have h := congrArg id (AddValuation.map_mul v a b)
    rw [← hvr _ (mul_ne_zero ha hb), ← hvr _ ha, ← hvr _ hb, ← WithTop.coe_add] at h
    exact WithTop.coe_injective h
  have hvr_pow : ∀ (a : L) (n : ℕ), a ≠ 0 → vr (a ^ n) = n * vr a := by
    intro a n ha
    induction n with
    | zero => simp [hvr_def]
    | succ n ih =>
      rw [pow_succ, hvr_mul _ _ (pow_ne_zero _ ha) ha, ih]
      push_cast
      ring
  have hvr_div : ∀ a b : L, a ≠ 0 → b ≠ 0 → vr (a / b) = vr a - vr b := by
    intro a b ha hb
    have h := hvr_mul (a / b) b (div_ne_zero ha hb) hb
    rw [div_mul_cancel₀ a hb] at h
    linarith
  have hval_ne : ∀ y : L, y ≠ 0 → val (ι y) ≠ 0 := fun y hy =>
    val.ne_zero_iff.2 ((_root_.map_ne_zero _).2 hy)
  have link2 : ∀ a b : L, a ≠ 0 → b ≠ 0 → (val (ι a) ≤ val (ι b) ↔ vr b ≤ vr a) := by
    intro a b ha hb
    rw [← div_le_one₀ (zero_lt_iff.2 (hval_ne b hb)), ← Valuation.map_div, ← map_div₀, hlink,
      ← hvr _ (div_ne_zero ha hb), hvr_div a b ha hb]
    constructor
    · intro h
      have : (0 : ℝ) ≤ vr a - vr b := by exact_mod_cast h
      linarith
    · intro h
      have : (0 : ℝ) ≤ vr a - vr b := by linarith
      exact_mod_cast this

  have htors : ∀ x : E, ∃ n : ℕ, 0 < n ∧ ∃ y : L, val (x ^ n) = val (ι y) := fun x =>
    valExt_torsion val x (Algebra.IsAlgebraic.isAlgebraic x)
  choose N hN Y hY using htors
  have hYne : ∀ x : E, x ≠ 0 → Y x ≠ 0 := by
    intro x hx h
    have := hY x
    rw [h, map_zero, map_zero] at this
    exact pow_ne_zero _ hx (val.zero_iff.1 this)

  have K1 : ∀ x : E, x ≠ 0 → ∀ n : ℕ, ∀ y : L, y ≠ 0 → val (x ^ n) ≤ val (ι y) →
      vr y * N x ≤ n * vr (Y x) := by
    intro x hx n y hy h
    have h1 : val (ι (Y x ^ n)) ≤ val (ι (y ^ N x)) := by
      have e1 : val (ι (Y x ^ n)) = val x ^ (N x * n) := by
        rw [map_pow, Valuation.map_pow, ← hY x, Valuation.map_pow, ← pow_mul]
      have e2 : val (ι (y ^ N x)) = val (ι y) ^ N x := by
        rw [map_pow, Valuation.map_pow]
      rw [e1, e2, mul_comm (N x) n, pow_mul, ← Valuation.map_pow val x n]
      exact pow_le_pow_left₀ zero_le h _
    rw [link2 _ _ (pow_ne_zero _ (hYne x hx)) (pow_ne_zero _ hy), hvr_pow _ _ hy,
      hvr_pow _ _ (hYne x hx)] at h1
    linarith
  have K2 : ∀ x : E, x ≠ 0 → ∀ n : ℕ, ∀ y : L, y ≠ 0 → val (ι y) ≤ val (x ^ n) →
      n * vr (Y x) ≤ vr y * N x := by
    intro x hx n y hy h
    have h1 : val (ι (y ^ N x)) ≤ val (ι (Y x ^ n)) := by
      have e1 : val (ι (Y x ^ n)) = val x ^ (N x * n) := by
        rw [map_pow, Valuation.map_pow, ← hY x, Valuation.map_pow, ← pow_mul]
      have e2 : val (ι (y ^ N x)) = val (ι y) ^ N x := by
        rw [map_pow, Valuation.map_pow]
      rw [e1, e2, mul_comm (N x) n, pow_mul, ← Valuation.map_pow val x n]
      exact pow_le_pow_left₀ zero_le h _
    rw [link2 _ _ (pow_ne_zero _ hy) (pow_ne_zero _ (hYne x hx)), hvr_pow _ _ hy,
      hvr_pow _ _ (hYne x hx)] at h1
    linarith
  set wr : E → ℝ := fun x => vr (Y x) / N x with hwr
  have hNpos : ∀ x : E, (0 : ℝ) < N x := fun x => by exact_mod_cast hN x
  have weq : ∀ x : E, x ≠ 0 → ∀ n : ℕ, ∀ y : L, val (x ^ n) = val (ι y) → n * wr x = vr y := by
    intro x hx n y h
    have hy : y ≠ 0 := by
      rintro rfl
      rw [map_zero, map_zero] at h
      exact pow_ne_zero _ hx (val.zero_iff.1 h)
    have e1 := K1 x hx n y hy h.le
    have e2 := K2 x hx n y hy h.ge
    show (n : ℝ) * (vr (Y x) / N x) = vr y
    rw [mul_div_assoc', div_eq_iff (hNpos x).ne']
    linarith
  have wanti : ∀ a b : E, a ≠ 0 → b ≠ 0 → val a ≤ val b → wr b ≤ wr a := by
    intro a b ha hb h
    have h1 : val (a ^ N b) ≤ val (ι (Y b)) := by
      rw [← hY b, Valuation.map_pow, Valuation.map_pow]
      exact pow_le_pow_left₀ zero_le h _
    have e := K1 a ha (N b) (Y b) (hYne b hb) h1
    show vr (Y b) / N b ≤ vr (Y a) / N a
    rw [div_le_div_iff₀ (hNpos b) (hNpos a)]
    linarith
  have wmul : ∀ a b : E, a ≠ 0 → b ≠ 0 → wr (a * b) = wr a + wr b := by
    intro a b ha hb
    have h1 : val ((a * b) ^ (N a * N b)) = val (ι (Y a ^ N b * Y b ^ N a)) := by
      have ea : val (ι (Y a ^ N b)) = val a ^ (N a * N b) := by
        rw [map_pow, Valuation.map_pow, ← hY a, Valuation.map_pow, ← pow_mul]
      have eb : val (ι (Y b ^ N a)) = val b ^ (N a * N b) := by
        rw [map_pow, Valuation.map_pow, ← hY b, Valuation.map_pow, ← pow_mul,
          mul_comm (N b) (N a)]
      rw [map_mul, Valuation.map_mul, ea, eb, mul_pow, Valuation.map_mul,
        Valuation.map_pow val a, Valuation.map_pow val b]
    have e := weq (a * b) (mul_ne_zero ha hb) _ _ h1
    rw [hvr_mul _ _ (pow_ne_zero _ (hYne a ha)) (pow_ne_zero _ (hYne b hb)),
      hvr_pow _ _ (hYne a ha), hvr_pow _ _ (hYne b hb)] at e
    push_cast at e
    have hab : wr (a * b) = ((N b : ℝ) * vr (Y a) + (N a : ℝ) * vr (Y b)) / ((N a : ℝ) * N b) := by
      rw [← e]
      field_simp [(hNpos a).ne', (hNpos b).ne']
    rw [hab]
    show _ = vr (Y a) / N a + vr (Y b) / N b
    field_simp [(hNpos a).ne', (hNpos b).ne']

  set W : E → WithTop ℝ := fun x => if x = 0 then ⊤ else ((wr x : ℝ) : WithTop ℝ) with hW
  have hWne : ∀ x : E, x ≠ 0 → W x = ((wr x : ℝ) : WithTop ℝ) := fun x hx => by
    rw [hW]
    simp only [hx, if_false]
  have hext : ∀ y : L, W (ι y) = v y := by
    intro y
    by_cases hy : y = 0
    · rw [hy, map_zero, hW]
      simp
    · have hyE : ι y ≠ 0 := (_root_.map_ne_zero _).2 hy
      rw [hWne _ hyE, ← hvr _ hy]
      have := weq (ι y) hyE 1 y (by rw [pow_one])
      rw [Nat.cast_one, one_mul] at this
      rw [this]
  have h0 : W 0 = ⊤ := by
    rw [hW]
    simp
  have h1 : W 1 = 0 := by
    have := hext 1
    rwa [map_one, AddValuation.map_one] at this
  have hmul : ∀ a b : E, W (a * b) = W a + W b := by
    intro a b
    by_cases ha : a = 0
    · rw [ha, zero_mul, h0, WithTop.top_add]
    by_cases hb : b = 0
    · rw [hb, mul_zero, h0, WithTop.add_top]
    rw [hWne _ (mul_ne_zero ha hb), hWne _ ha, hWne _ hb, wmul a b ha hb, WithTop.coe_add]
  have hadd : ∀ a b : E, min (W a) (W b) ≤ W (a + b) := by
    intro a b
    by_cases hab : a + b = 0
    · rw [hab, h0]
      exact le_top
    by_cases ha : a = 0
    · rw [ha, zero_add, h0]
      exact min_le_right _ _
    by_cases hb : b = 0
    · rw [hb, add_zero, h0]
      exact min_le_left _ _
    rw [hWne _ hab, hWne _ ha, hWne _ hb]
    rcases le_total (val a) (val b) with h | h
    · have h2 : val (a + b) ≤ val b := (val.map_add a b).trans (max_eq_right h).le
      exact (min_le_right _ _).trans (WithTop.coe_le_coe.2 (wanti _ _ hab hb h2))
    · have h2 : val (a + b) ≤ val a := (val.map_add a b).trans (max_eq_left h).le
      exact (min_le_left _ _).trans (WithTop.coe_le_coe.2 (wanti _ _ hab ha h2))
  exact ⟨AddValuation.of W h0 h1 hadd hmul, fun x => hext x⟩

theorem RealValuation.exists_extension [Algebra.IsAlgebraic L E] (v : RealValuation L) :
    ∃ w : RealValuation E, ∀ x : L, w (algebraMap L E x) = v x := by
  obtain ⟨B, hB⟩ := valExt_exists_subring (E := E) v
  exact valExt_of_link v B.valuation fun y => (B.valuation_le_one_iff _).trans (hB y)

private theorem gaussValue_le_coeff (v : RealValuation L) (t : ℝ) (W : L[X]) (i : ℕ) :
    gaussValue v t W ≤ v (W.coeff i) + (((i : ℝ) * t : ℝ) : WithTop ℝ) := by
  by_cases hi : i ≤ W.natDegree
  · exact Finset.inf_le (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  · rw [W.coeff_eq_zero_of_natDegree_lt (not_le.1 hi), AddValuation.map_zero, WithTop.top_add]
    exact le_top

private theorem le_gaussValue_iff (v : RealValuation L) (t : ℝ) (W : L[X]) (a : WithTop ℝ) :
    a ≤ gaussValue v t W ↔ ∀ i : ℕ, a ≤ v (W.coeff i) + (((i : ℝ) * t : ℝ) : WithTop ℝ) :=
  ⟨fun h i => h.trans (gaussValue_le_coeff v t W i), fun h => Finset.le_inf fun i _ => h i⟩

private theorem gaussValue_exists_eq (v : RealValuation L) (t : ℝ) (W : L[X]) :
    ∃ i : ℕ, gaussValue v t W = v (W.coeff i) + (((i : ℝ) * t : ℝ) : WithTop ℝ) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf (Finset.range (W.natDegree + 1))
    ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩
    (fun i : ℕ => v (W.coeff i) + (((i : ℝ) * t : ℝ) : WithTop ℝ))
  exact ⟨i, hi⟩

private theorem gaussValue_ne_top (v : RealValuation L) (t : ℝ) {W : L[X]} (hW : W ≠ 0) :
    gaussValue v t W ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (gaussValue_le_coeff v t W W.natDegree)
  rw [Ne, WithTop.add_eq_top, not_or]
  exact ⟨(v.ne_top_iff).2 (leadingCoeff_ne_zero.2 hW), WithTop.coe_ne_top⟩

private theorem gaussAux_lt {a b : WithTop ℝ} {r s p q : ℝ}
    (ha : (r : WithTop ℝ) < a + (p : WithTop ℝ)) (hb : (s : WithTop ℝ) ≤ b + (q : WithTop ℝ)) :
    ((r + s - (p + q) : ℝ) : WithTop ℝ) < a + b := by
  induction a using WithTop.recTopCoe with
  | top => rw [WithTop.top_add]; exact WithTop.coe_lt_top _
  | coe a =>
    induction b using WithTop.recTopCoe with
    | top => rw [WithTop.add_top]; exact WithTop.coe_lt_top _
    | coe b =>
      rw [← WithTop.coe_add] at ha hb ⊢
      rw [WithTop.coe_lt_coe] at ha ⊢
      rw [WithTop.coe_le_coe] at hb
      linarith

private theorem gaussAux_le {a b : WithTop ℝ} {r s p q : ℝ}
    (ha : (r : WithTop ℝ) ≤ a + (p : WithTop ℝ)) (hb : (s : WithTop ℝ) ≤ b + (q : WithTop ℝ)) :
    ((r + s - (p + q) : ℝ) : WithTop ℝ) ≤ a + b := by
  induction a using WithTop.recTopCoe with
  | top => rw [WithTop.top_add]; exact le_top
  | coe a =>
    induction b using WithTop.recTopCoe with
    | top => rw [WithTop.add_top]; exact le_top
    | coe b =>
      rw [← WithTop.coe_add] at ha hb ⊢
      rw [WithTop.coe_le_coe] at ha hb ⊢
      linarith

private theorem gaussAux_shift {a : WithTop ℝ} {c d : ℝ} (h : (c : WithTop ℝ) ≤ a) :
    ((c + d : ℝ) : WithTop ℝ) ≤ a + (d : WithTop ℝ) := by
  induction a using WithTop.recTopCoe with
  | top => rw [WithTop.top_add]; exact le_top
  | coe a =>
    rw [← WithTop.coe_add]
    rw [WithTop.coe_le_coe] at h ⊢
    linarith

private theorem gaussValue_mul (v : RealValuation L) (t : ℝ) (x y : L[X]) :
    gaussValue v t (x * y) = gaussValue v t x + gaussValue v t y := by
  classical
  by_cases hx : x = 0
  · simp [hx, gaussValue]
  by_cases hy : y = 0
  · simp [hy, gaussValue]
  obtain ⟨rx, hrx⟩ := WithTop.ne_top_iff_exists.1 (gaussValue_ne_top v t hx)
  obtain ⟨ry, hry⟩ := WithTop.ne_top_iff_exists.1 (gaussValue_ne_top v t hy)
  replace hrx := hrx.symm
  replace hry := hry.symm
  refine le_antisymm ?_ ?_
  · have hex := gaussValue_exists_eq v t x
    have hey := gaussValue_exists_eq v t y
    set i0 := Nat.find hex with hi0
    set j0 := Nat.find hey with hj0
    have hi0s : gaussValue v t x = v (x.coeff i0) + (((i0 : ℝ) * t : ℝ) : WithTop ℝ) :=
      Nat.find_spec hex
    have hj0s : gaussValue v t y = v (y.coeff j0) + (((j0 : ℝ) * t : ℝ) : WithTop ℝ) :=
      Nat.find_spec hey
    have hlt_i : ∀ i < i0, gaussValue v t x < v (x.coeff i) + (((i : ℝ) * t : ℝ) : WithTop ℝ) :=
      fun i hi => lt_of_le_of_ne (gaussValue_le_coeff v t x i) (Nat.find_min hex hi)
    have hlt_j : ∀ j < j0, gaussValue v t y < v (y.coeff j) + (((j : ℝ) * t : ℝ) : WithTop ℝ) :=
      fun j hj => lt_of_le_of_ne (gaussValue_le_coeff v t y j) (Nat.find_min hey hj)
    have hne_a : v (x.coeff i0) ≠ ⊤ := by
      intro h
      rw [h, WithTop.top_add, hrx] at hi0s
      exact WithTop.coe_ne_top hi0s
    have hne_b : v (y.coeff j0) ≠ ⊤ := by
      intro h
      rw [h, WithTop.top_add, hry] at hj0s
      exact WithTop.coe_ne_top hj0s
    obtain ⟨a0, ha0⟩ := WithTop.ne_top_iff_exists.1 hne_a
    obtain ⟨b0, hb0⟩ := WithTop.ne_top_iff_exists.1 hne_b
    replace ha0 := ha0.symm
    replace hb0 := hb0.symm
    have hra : rx = a0 + i0 * t := by
      rw [hrx, ha0, ← WithTop.coe_add] at hi0s
      exact WithTop.coe_injective hi0s
    have hrb : ry = b0 + j0 * t := by
      rw [hry, hb0, ← WithTop.coe_add] at hj0s
      exact WithTop.coe_injective hj0s
    set k := i0 + j0 with hk
    have hmem : (i0, j0) ∈ Finset.HasAntidiagonal.antidiagonal k :=
      Finset.HasAntidiagonal.mem_antidiagonal.2 rfl
    have hcoeff : (x * y).coeff k = x.coeff i0 * y.coeff j0 +
        ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal k).erase (i0, j0),
          x.coeff p.1 * y.coeff p.2 := by
      rw [coeff_mul, ← Finset.add_sum_erase _ _ hmem]
    have hrest : ((a0 + b0 : ℝ) : WithTop ℝ) <
        v (∑ p ∈ (Finset.HasAntidiagonal.antidiagonal k).erase (i0, j0),
          x.coeff p.1 * y.coeff p.2) := by
      refine AddValuation.map_lt_sum _ WithTop.coe_ne_top fun p hp => ?_
      obtain ⟨hne, hpk⟩ := Finset.mem_erase.1 hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpk
      rw [AddValuation.map_mul]
      have hpk' : (p.1 : ℝ) + p.2 = i0 + j0 := by exact_mod_cast hpk
      have key : p.1 < i0 ∨ p.2 < j0 := by
        by_contra h
        push Not at h
        exact hne (Prod.ext (by omega) (by omega))
      rcases key with h1 | h2
      · have e1 := hlt_i p.1 h1
        have e2 := gaussValue_le_coeff v t y p.2
        rw [hrx] at e1
        rw [hry] at e2
        have := gaussAux_lt e1 e2
        have hsum : rx + ry - ((p.1 : ℝ) * t + (p.2 : ℝ) * t) = a0 + b0 := by
          rw [hra, hrb]; linear_combination (-t) * hpk'
        rwa [hsum] at this
      · have e1 := gaussValue_le_coeff v t x p.1
        have e2 := hlt_j p.2 h2
        rw [hrx] at e1
        rw [hry] at e2
        have := gaussAux_lt e2 e1
        have hsum : ry + rx - ((p.2 : ℝ) * t + (p.1 : ℝ) * t) = a0 + b0 := by
          rw [hra, hrb]; linear_combination (-t) * hpk'
        rwa [add_comm (v (y.coeff p.2)), hsum] at this
    have hlead : v (x.coeff i0 * y.coeff j0) = ((a0 + b0 : ℝ) : WithTop ℝ) := by
      rw [AddValuation.map_mul, ha0, hb0, WithTop.coe_add]
    have hval : v ((x * y).coeff k) = ((a0 + b0 : ℝ) : WithTop ℝ) := by
      rw [hcoeff, AddValuation.map_add_eq_of_lt_left _ (hlead ▸ hrest), hlead]
    calc gaussValue v t (x * y) ≤ v ((x * y).coeff k) + (((k : ℝ) * t : ℝ) : WithTop ℝ) :=
          gaussValue_le_coeff v t _ k
      _ = gaussValue v t x + gaussValue v t y := by
          rw [hval, hrx, hry, ← WithTop.coe_add, ← WithTop.coe_add, hra, hrb]
          congr 1
          rw [hk, Nat.cast_add]
          ring
  · rw [le_gaussValue_iff]
    intro n
    rw [coeff_mul, hrx, hry, ← WithTop.coe_add]
    have hsum : ((rx + ry - (n : ℝ) * t : ℝ) : WithTop ℝ) ≤
        v (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, x.coeff p.1 * y.coeff p.2) := by
      refine AddValuation.map_le_sum _ fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have hp' : (p.1 : ℝ) + p.2 = n := by exact_mod_cast hp
      have e1 := gaussValue_le_coeff v t x p.1
      have e2 := gaussValue_le_coeff v t y p.2
      rw [hrx] at e1
      rw [hry] at e2
      rw [AddValuation.map_mul]
      have := gaussAux_le e1 e2
      have h' : rx + ry - ((p.1 : ℝ) * t + (p.2 : ℝ) * t) = rx + ry - (n : ℝ) * t := by
        linear_combination (-t) * hp'
      rwa [h'] at this
    have := gaussAux_shift (d := (n : ℝ) * t) hsum
    rwa [sub_add_cancel] at this

private def gaussValuation (v : RealValuation L) (t : ℝ) : RealValuation L[X] :=
  AddValuation.of (gaussValue v t) (by simp [gaussValue]) (by simp [gaussValue])
    (fun x y => by
      rw [le_gaussValue_iff]
      intro i
      rw [coeff_add]
      refine (min_le_min (gaussValue_le_coeff v t x i) (gaussValue_le_coeff v t y i)).trans ?_
      rw [min_add_add_right]
      exact add_le_add (v.map_add _ _) le_rfl)
    (gaussValue_mul v t)

theorem RealValuation.exists_gauss (v : RealValuation L) (t : ℝ) :
    ∃ vt : RealValuation L[X], ∀ W : L[X], vt W = gaussValue v t W := by
  exact ⟨gaussValuation v t, fun W => rfl⟩

private theorem wn_gaussValue_map (v : RealValuation L) (w : RealValuation E)
    (hw : ∀ x : L, w (algebraMap L E x) = v x) (t : ℝ) (g : L[X]) :
    gaussValue w t (g.map (algebraMap L E)) = gaussValue v t g := by
  simp only [gaussValue, natDegree_map, coeff_map, hw]

private theorem wn_gaussValue_X_sub_C (w : RealValuation E) (t : ℝ) (θ : E) :
    gaussValue w t (X - C θ) = min ((t : ℝ) : WithTop ℝ) (w θ) := by
  rw [gaussValue, natDegree_X_sub_C, show Finset.range (1 + 1) = insert 0 {1} by decide,
    Finset.inf_insert, Finset.inf_singleton]
  simp [coeff_X, coeff_C, AddValuation.map_neg]
  exact inf_comm _ _

private theorem wn_gaussValue_C (v : RealValuation L) (t : ℝ) (x : L) :
    gaussValue v t (C x) = v x := by
  simp [gaussValue]

private theorem wn_gaussValue_multiset_prod (w : RealValuation E) (t : ℝ) (s : Multiset E[X]) :
    gaussValue w t s.prod = (s.map (gaussValue w t)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [gaussValue]
  | cons a s ih => rw [Multiset.prod_cons, gaussValue_mul, ih, Multiset.map_cons, Multiset.sum_cons]

theorem weakNewton_gaussValue_eq (v : RealValuation L) (w : RealValuation E)
    (hw : ∀ x : L, w (algebraMap L E x) = v x) {g : L[X]} (hg : g.Monic)
    (hs : (g.map (algebraMap L E)).Splits) (t : ℝ) :
    gaussValue v t g =
      ((g.map (algebraMap L E)).roots.map fun θ => min ((t : ℝ) : WithTop ℝ) (w θ)).sum := by
  rw [← wn_gaussValue_map v w hw t g]
  conv_lhs => rw [hs.eq_prod_roots_of_monic (hg.map _)]
  rw [wn_gaussValue_multiset_prod, Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun θ _ => wn_gaussValue_X_sub_C w t θ

private theorem wn_le_of_le_add {b : WithTop ℝ} {p q : ℝ} (h : (p : WithTop ℝ) ≤ b + (q : WithTop ℝ)) :
    ((p - q : ℝ) : WithTop ℝ) ≤ b := by
  induction b using WithTop.recTopCoe with
  | top => exact le_top
  | coe b =>
    rw [← WithTop.coe_add, WithTop.coe_le_coe] at h
    rw [WithTop.coe_le_coe]
    linarith

private theorem wn_add_lt {a b : WithTop ℝ} {p q : ℝ} (ha : (p : WithTop ℝ) < a)
    (hb : (q : WithTop ℝ) ≤ b) : ((p + q : ℝ) : WithTop ℝ) < a + b := by
  induction a using WithTop.recTopCoe with
  | top => rw [WithTop.top_add]; exact WithTop.coe_lt_top _
  | coe a =>
    induction b using WithTop.recTopCoe with
    | top => rw [WithTop.add_top]; exact WithTop.coe_lt_top _
    | coe b =>
      rw [← WithTop.coe_add, WithTop.coe_lt_coe]
      rw [WithTop.coe_lt_coe] at ha
      rw [WithTop.coe_le_coe] at hb
      linarith

theorem weakNewton_roots_ge_iff (v : RealValuation L) (w : RealValuation E)
    (hw : ∀ x : L, w (algebraMap L E x) = v x) {g : L[X]} (hg : g.Monic)
    (hs : (g.map (algebraMap L E)).Splits) (a : ℝ) :
    (∀ θ ∈ (g.map (algebraMap L E)).roots, ((a : ℝ) : WithTop ℝ) ≤ w θ) ↔
      ∀ l ≤ g.natDegree, (((l : ℝ) * a : ℝ) : WithTop ℝ) ≤ v (g.coeff (g.natDegree - l)) := by
  have heq := weakNewton_gaussValue_eq v w hw hg hs a
  have hcard : Multiset.card (g.map (algebraMap L E)).roots = g.natDegree := by
    rw [← hs.natDegree_eq_card_roots, natDegree_map]
  constructor
  · intro h l hl
    have hsum : ((g.map (algebraMap L E)).roots.map
        fun θ => min ((a : ℝ) : WithTop ℝ) (w θ)).sum =
        (((g.natDegree : ℝ) * a : ℝ) : WithTop ℝ) := by
      rw [Multiset.map_congr rfl (fun θ hθ => min_eq_left (h θ hθ)), Multiset.map_const',
        Multiset.sum_replicate, hcard, ← WithTop.coe_nsmul, nsmul_eq_mul]
    have hle := gaussValue_le_coeff v a g (g.natDegree - l)
    rw [heq, hsum, Nat.cast_sub hl] at hle
    have := wn_le_of_le_add hle
    rwa [show (g.natDegree : ℝ) * a - ((g.natDegree : ℝ) - l) * a = l * a by ring] at this
  · intro h θ hθ
    by_contra hlt
    rw [not_le] at hlt
    have hge : (((g.natDegree : ℝ) * a : ℝ) : WithTop ℝ) ≤ gaussValue v a g := by
      rw [le_gaussValue_iff]
      intro i
      by_cases hi : i ≤ g.natDegree
      · have h1 := h (g.natDegree - i) (Nat.sub_le _ _)
        rw [Nat.sub_sub_self hi, Nat.cast_sub hi] at h1
        have h2 := gaussAux_shift (d := (i : ℝ) * a) h1
        rwa [show ((g.natDegree : ℝ) - i) * a + i * a = g.natDegree * a by ring] at h2
      · rw [g.coeff_eq_zero_of_natDegree_lt (not_le.1 hi), AddValuation.map_zero,
          WithTop.top_add]
        exact le_top
    rw [heq] at hge
    obtain ⟨T, hT⟩ := Multiset.exists_cons_of_mem hθ
    have hcardT : Multiset.card T + 1 = g.natDegree := by
      rw [← hcard, hT, Multiset.card_cons]
    rw [hT, Multiset.map_cons, Multiset.sum_cons] at hge
    have hrest : (T.map fun θ => min ((a : ℝ) : WithTop ℝ) (w θ)).sum ≤
        (((Multiset.card T : ℝ) * a : ℝ) : WithTop ℝ) := by
      have := Multiset.sum_le_card_nsmul (T.map fun θ => min ((a : ℝ) : WithTop ℝ) (w θ))
        ((a : ℝ) : WithTop ℝ) (by
          intro x hx
          obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hx
          exact min_le_left _ _)
      rwa [Multiset.card_map, ← WithTop.coe_nsmul, nsmul_eq_mul] at this
    obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hlt)
    rw [min_eq_right hlt.le, ← hb] at hge
    have hba : b < a := by
      rw [← hb] at hlt
      exact_mod_cast hlt
    have h3 := hge.trans (add_le_add le_rfl hrest)
    rw [← WithTop.coe_add, WithTop.coe_le_coe, ← hcardT] at h3
    push_cast at h3
    linarith

private theorem wn_map_multiset_prod {K : Type*} [Field K] (w : RealValuation K)
    (s : Multiset K) : w s.prod = (s.map w).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => rw [Multiset.prod_cons, AddValuation.map_mul, ih, Multiset.map_cons,
      Multiset.sum_cons]

private theorem wn_eq_of_sum_eq {K : Type*} (S : Multiset K) (f g : K → WithTop ℝ) (c : ℝ)
    (hg : ∀ x ∈ S, g x ≤ (c : WithTop ℝ)) (hle : ∀ x ∈ S, g x ≤ f x)
    (hsum : (S.map f).sum = (S.map g).sum) {x : K} (hx : x ∈ S) : f x = g x := by
  obtain ⟨T, rfl⟩ := Multiset.exists_cons_of_mem hx
  rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons] at hsum
  refine le_antisymm (not_lt.1 fun hlt => ?_) (hle x (Multiset.mem_cons_self _ _))
  have hGF : (T.map g).sum ≤ (T.map f).sum :=
    Multiset.sum_map_le_sum_map _ _ fun y hy => hle y (Multiset.mem_cons_of_mem hy)
  have hGc : (T.map g).sum ≤ (((Multiset.card T : ℝ) * c : ℝ) : WithTop ℝ) := by
    have := Multiset.sum_le_card_nsmul (T.map g) (c : WithTop ℝ) (by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
      exact hg y (Multiset.mem_cons_of_mem hy))
    rwa [Multiset.card_map, ← WithTop.coe_nsmul, nsmul_eq_mul] at this
  obtain ⟨p, hp⟩ := WithTop.ne_top_iff_exists.1
    (ne_top_of_le_ne_top WithTop.coe_ne_top (hg x (Multiset.mem_cons_self _ _)))
  obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top hGc)
  rw [← hp] at hlt
  have := wn_add_lt hlt (hq ▸ hGF)
  rw [hsum, ← hp, ← hq, ← WithTop.coe_add] at this
  exact lt_irrefl _ this

private theorem wn_algebraMap_ratFunc_eq_aeval [Algebra (RatFunc L) E]
    [IsScalarTower L (RatFunc L) E] (W : L[X]) :
    algebraMap (RatFunc L) E (algebraMap L[X] (RatFunc L) W) =
      aeval (algebraMap (RatFunc L) E RatFunc.X) W := by
  rw [aeval_algebraMap_apply, ← RatFunc.algebraMap_X, aeval_algebraMap_apply, aeval_X_left_apply]

theorem gauss_extension_apply_X_sub [Algebra (RatFunc L) E] [IsScalarTower L (RatFunc L) E]
    (v : RealValuation L) (t : ℝ) (w : RealValuation E)
    (hw : ∀ W : L[X], w (algebraMap (RatFunc L) E (algebraMap L[X] (RatFunc L) W)) =
      gaussValue v t W)
    {θ : E} (hθ : IsAlgebraic L θ) :
    w (algebraMap (RatFunc L) E RatFunc.X - θ) = min ((t : ℝ) : WithTop ℝ) (w θ) := by
  set ξ := algebraMap (RatFunc L) E RatFunc.X with hξ
  have hw' : ∀ W : L[X], w (aeval ξ W) = gaussValue v t W := fun W => by
    rw [hξ, ← wn_algebraMap_ratFunc_eq_aeval, hw]
  have hwL : ∀ x : L, w (algebraMap L E x) = v x := fun x => by
    have := hw' (C x)
    rwa [aeval_C, wn_gaussValue_C] at this
  have hξt : w ξ = ((t : ℝ) : WithTop ℝ) := by
    have := hw' X
    rw [aeval_X] at this
    rw [this, gaussValue, natDegree_X, show Finset.range (1 + 1) = insert 0 {1} by decide,
      Finset.inf_insert, Finset.inf_singleton]
    simp [coeff_X]
  obtain ⟨w', hw'E⟩ := RealValuation.exists_extension (L := E) (E := AlgebraicClosure E) w
  have hw'L : ∀ x : L, w' (algebraMap L (AlgebraicClosure E) x) = v x := fun x => by
    rw [IsScalarTower.algebraMap_apply L E (AlgebraicClosure E), hw'E, hwL]
  have hgm : (minpoly L θ).Monic := minpoly.monic hθ.isIntegral
  have hs : ((minpoly L θ).map (algebraMap L (AlgebraicClosure E))).Splits :=
    IsAlgClosed.splits _
  have hN := weakNewton_gaussValue_eq v w' hw'L hgm hs t
  have hprod : algebraMap E (AlgebraicClosure E) (aeval ξ (minpoly L θ)) =
      (((minpoly L θ).map (algebraMap L (AlgebraicClosure E))).roots.map
        fun ρ => algebraMap E (AlgebraicClosure E) ξ - ρ).prod := by
    rw [← aeval_algebraMap_apply, aeval_def, ← eval_map, hs.eval_eq_prod_roots,
      (hgm.map _).leadingCoeff, one_mul]
  have hsum := hw' (minpoly L θ)
  rw [← hw'E, hprod, wn_map_multiset_prod, Multiset.map_map, hN] at hsum
  have hroot : algebraMap E (AlgebraicClosure E) θ ∈
      ((minpoly L θ).map (algebraMap L (AlgebraicClosure E))).roots := by
    rw [mem_roots (hgm.map _).ne_zero, IsRoot, eval_map, ← aeval_def,
      aeval_algebraMap_apply, minpoly.aeval, map_zero]
  have key := wn_eq_of_sum_eq _ (w' ∘ fun ρ => algebraMap E (AlgebraicClosure E) ξ - ρ)
    (fun ρ => min ((t : ℝ) : WithTop ℝ) (w' ρ)) t (fun _ _ => min_le_left _ _)
    (fun ρ _ => by
      have := AddValuation.map_sub w' (algebraMap E (AlgebraicClosure E) ξ) ρ
      rwa [hw'E, hξt] at this)
    hsum hroot
  simp only [Function.comp_apply] at key
  rw [← hw'E, map_sub, key, hw'E]

theorem RealValuation.nonneg_of_isIntegral {A : Type*} [CommRing A] [Algebra A E]
    (w : RealValuation E) (hA : ∀ a : A, 0 ≤ w (algebraMap A E a)) {x : E}
    (hx : IsIntegral A x) : 0 ≤ w x := by
  by_contra hneg
  rw [not_le] at hneg
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hneg)
  have hr0 : r < 0 := by
    rw [← hr] at hneg
    exact_mod_cast hneg
  obtain ⟨p, hp, hpx⟩ := hx
  have hpow : ∀ i : ℕ, w (x ^ i) = (((i : ℝ) * r : ℝ) : WithTop ℝ) := by
    intro i
    rw [AddValuation.map_pow, ← hr, ← WithTop.coe_nsmul, nsmul_eq_mul]
  have hsum : (((p.natDegree : ℝ) * r : ℝ) : WithTop ℝ) <
      w (∑ i ∈ Finset.range p.natDegree, algebraMap A E (p.coeff i) * x ^ i) := by
    refine AddValuation.map_lt_sum _ WithTop.coe_ne_top fun i hi => ?_
    rw [AddValuation.map_mul, hpow]
    have hi' : (i : ℝ) < p.natDegree := by exact_mod_cast Finset.mem_range.1 hi
    calc (((p.natDegree : ℝ) * r : ℝ) : WithTop ℝ) < (((i : ℝ) * r : ℝ) : WithTop ℝ) :=
          WithTop.coe_lt_coe.2 (by nlinarith)
      _ = 0 + (((i : ℝ) * r : ℝ) : WithTop ℝ) := (zero_add _).symm
      _ ≤ _ := add_le_add (hA _) le_rfl
  have heq : x ^ p.natDegree +
      ∑ i ∈ Finset.range p.natDegree, algebraMap A E (p.coeff i) * x ^ i = 0 := by
    rw [← hpx]
    conv_rhs => rw [hp.as_sum]
    simp only [eval₂_add, eval₂_X_pow, eval₂_finsetSum, eval₂_mul, eval₂_C]
  have h1 := AddValuation.map_add_eq_of_lt_left w ((hpow _).symm ▸ hsum)
  rw [heq, AddValuation.map_zero, hpow] at h1
  exact WithTop.coe_ne_top h1.symm

end Extension

end LargeCharacteristic

end
