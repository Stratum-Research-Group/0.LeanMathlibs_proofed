import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.CountableValueGroup
open scoped NNReal
open PowerSeries Filter Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NewtonIteration

section
variable {K : Type u} [Field K] (v : Valuation K ℝ≥0)

noncomputable def weight (ρ : ℝ≥0) (f : PowerSeries K) (m : ℕ) : ℝ≥0 := v (coeff m f) * ρ ^ m

def IsStrict (ρ : ℝ≥0) (f : PowerSeries K) : Prop :=
  coeff 0 f ≠ 0 ∧ ∀ m, 0 < m → weight v ρ f m < weight v ρ f 0

def IsNull (ρ : ℝ≥0) (f : PowerSeries K) : Prop :=
  ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ m, N ≤ m → weight v ρ f m < ε

variable {v}

theorem weight_zero (ρ : ℝ≥0) (f : PowerSeries K) : weight v ρ f 0 = v (coeff 0 f) := by
  simp [weight]

theorem sum_lt {ι : Type*} (s : Finset ι) (a : ι → K) (r B : ℝ≥0) (hB : 0 < B)
    (h : ∀ i ∈ s, v (a i) * r < B) : v (∑ i ∈ s, a i) * r < B := by
  by_cases hr : r = 0
  · simp [hr, hB]
  have hr' : 0 < r := pos_iff_ne_zero.2 hr
  have : v (∑ i ∈ s, a i) < B / r :=
    v.map_sum_lt (div_pos hB hr').ne' (fun i hi => (lt_div_iff₀ hr').2 (h i hi))
  exact (lt_div_iff₀ hr').1 this

theorem sum_le {ι : Type*} (s : Finset ι) (a : ι → K) (r B : ℝ≥0)
    (h : ∀ i ∈ s, v (a i) * r ≤ B) : v (∑ i ∈ s, a i) * r ≤ B := by
  by_cases hr : r = 0
  · simp [hr]
  have hr' : 0 < r := pos_iff_ne_zero.2 hr
  have : v (∑ i ∈ s, a i) ≤ B / r :=
    v.map_sum_le (fun i hi => (le_div_iff₀ hr').2 (h i hi))
  exact (le_div_iff₀ hr').1 this

theorem weight_mul_monomial (ρ : ℝ≥0) (f g : PowerSeries K) {m : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ Finset.HasAntidiagonal.antidiagonal m) :
    v (coeff p.1 f * coeff p.2 g) * ρ ^ m = weight v ρ f p.1 * weight v ρ g p.2 := by
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [← hp, pow_add, map_mul, weight, weight]; ring

theorem weight_mul_le (ρ : ℝ≥0) (f g : PowerSeries K) (m : ℕ) (B : ℝ≥0)
    (h : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal m, weight v ρ f p.1 * weight v ρ g p.2 ≤ B) : weight v ρ (f * g) m ≤ B := by
  rw [weight, coeff_mul]
  exact sum_le _ _ _ _ (fun p hp => (weight_mul_monomial ρ f g hp).le.trans (h p hp))

theorem weight_add_le (ρ : ℝ≥0) (f g : PowerSeries K) (m : ℕ) :
    weight v ρ (f + g) m ≤ max (weight v ρ f m) (weight v ρ g m) := by
  simp only [weight, map_add]
  calc v (coeff m f + coeff m g) * ρ ^ m ≤ max (v (coeff m f)) (v (coeff m g)) * ρ ^ m :=
        mul_le_mul_of_nonneg_right (v.map_add _ _) (by positivity)
    _ = _ := max_mul_of_nonneg _ _ (by positivity)

theorem isStrict_mul {ρ : ℝ≥0} {f g : PowerSeries K} (hf : IsStrict v ρ f) (hg : IsStrict v ρ g) :
    IsStrict v ρ (f * g) := by
  have h0 : coeff 0 (f * g) = coeff 0 f * coeff 0 g := by simp [coeff_mul]
  refine ⟨by rw [h0]; exact mul_ne_zero hf.1 hg.1, fun m hm => ?_⟩
  have hF : 0 < weight v ρ f 0 := by rw [weight_zero]; exact pos_iff_ne_zero.2 ((v.ne_zero_iff).2 hf.1)
  have hG : 0 < weight v ρ g 0 := by rw [weight_zero]; exact pos_iff_ne_zero.2 ((v.ne_zero_iff).2 hg.1)
  have hw0 : weight v ρ (f * g) 0 = weight v ρ f 0 * weight v ρ g 0 := by simp [weight_zero, h0]
  rw [hw0, weight, coeff_mul]
  refine sum_lt _ _ _ _ (mul_pos hF hG) (fun p hp => ?_)
  rw [weight_mul_monomial ρ f g hp]
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  rcases Nat.eq_zero_or_pos p.1 with h1 | h1
  · have h2 : 0 < p.2 := by omega
    rw [h1]; exact mul_lt_mul_of_pos_left (hg.2 _ h2) hF
  · have hle : weight v ρ g p.2 ≤ weight v ρ g 0 := by
      rcases Nat.eq_zero_or_pos p.2 with h2 | h2
      · rw [h2]
      · exact (hg.2 _ h2).le
    calc weight v ρ f p.1 * weight v ρ g p.2 ≤ weight v ρ f p.1 * weight v ρ g 0 := mul_le_mul_of_nonneg_left hle (by positivity)
      _ < weight v ρ f 0 * weight v ρ g 0 := mul_lt_mul_of_pos_right (hf.2 _ h1) hG

end

section
variable {K : Type u} [Field K] {v : Valuation K ℝ≥0}

theorem weight_mul_lt (ρ : ℝ≥0) (f g : PowerSeries K) (m : ℕ) (B : ℝ≥0) (hB : 0 < B)
    (h : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal m, weight v ρ f p.1 * weight v ρ g p.2 < B) :
    weight v ρ (f * g) m < B := by
  rw [weight, coeff_mul]
  exact sum_lt _ _ _ _ hB (fun p hp => (weight_mul_monomial ρ f g hp).le.trans_lt (h p hp))

theorem coeff_zero_ne_zero (f : PowerSeries K) : coeff 0 f = constantCoeff f := by simp

theorem weight_inv_le (ρ : ℝ≥0) (f : PowerSeries K) {m : ℕ} (hm : m ≠ 0) (B : ℝ≥0)
    (h : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal m, p.2 < m →
      weight v ρ f p.1 * weight v ρ f⁻¹ p.2 ≤ B) :
    weight v ρ f⁻¹ m ≤ (v (coeff 0 f))⁻¹ * B := by
  rw [weight, coeff_inv, if_neg hm, map_mul, v.map_neg, map_inv₀, mul_assoc, ← coeff_zero_ne_zero]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine sum_le _ _ _ _ (fun p hp => ?_)
  split_ifs with h2
  · rw [weight_mul_monomial ρ f f⁻¹ hp]; exact h p hp h2
  · simp

theorem weight_inv_lt (ρ : ℝ≥0) (f : PowerSeries K) {m : ℕ} (hm : m ≠ 0) (B : ℝ≥0) (hB : 0 < B)
    (h : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal m, p.2 < m →
      weight v ρ f p.1 * weight v ρ f⁻¹ p.2 < B) (hf : coeff 0 f ≠ 0) :
    weight v ρ f⁻¹ m < (v (coeff 0 f))⁻¹ * B := by
  rw [weight, coeff_inv, if_neg hm, map_mul, v.map_neg, map_inv₀, mul_assoc, ← coeff_zero_ne_zero]
  have hF : 0 < (v (coeff 0 f))⁻¹ := by
    have := (v.ne_zero_iff).2 hf; positivity
  refine mul_lt_mul_of_pos_left ?_ hF
  refine sum_lt _ _ _ _ hB (fun p hp => ?_)
  split_ifs with h2
  · rw [weight_mul_monomial ρ f f⁻¹ hp]; exact h p hp h2
  · simp [hB]

theorem weight_inv_zero (ρ : ℝ≥0) (f : PowerSeries K) : weight v ρ f⁻¹ 0 = (v (coeff 0 f))⁻¹ := by
  rw [weight_zero, coeff_zero_ne_zero, constantCoeff_inv, map_inv₀, coeff_zero_ne_zero]

theorem isStrict_inv {ρ : ℝ≥0} {f : PowerSeries K} (hf : IsStrict v ρ f) : IsStrict v ρ f⁻¹ := by
  have hF : 0 < v (coeff 0 f) := pos_iff_ne_zero.2 ((v.ne_zero_iff).2 hf.1)
  refine ⟨by rw [coeff_zero_ne_zero, constantCoeff_inv, ← coeff_zero_ne_zero]; exact inv_ne_zero hf.1,
    fun m hm => ?_⟩
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  rw [weight_inv_zero]
  have := weight_inv_lt (v := v) ρ f hm.ne' 1 one_pos (fun p hp h2 => ?_) hf.1
  · simpa using this
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  have h1 : 0 < p.1 := by omega
  have hle : weight v ρ f⁻¹ p.2 ≤ (v (coeff 0 f))⁻¹ := by
    rcases Nat.eq_zero_or_pos p.2 with h0 | h0
    · rw [h0, weight_inv_zero]
    · have := ih p.2 h2 h0; rw [weight_inv_zero] at this; exact this.le
  calc weight v ρ f p.1 * weight v ρ f⁻¹ p.2 ≤ weight v ρ f p.1 * (v (coeff 0 f))⁻¹ :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ < v (coeff 0 f) * (v (coeff 0 f))⁻¹ := by
        have := hf.2 _ h1; rw [weight_zero] at this
        exact mul_lt_mul_of_pos_right this (by positivity)
    _ = 1 := mul_inv_cancel₀ hF.ne'

end

section
variable {K : Type u} [Field K] {v : Valuation K ℝ≥0}

theorem isNull_isBounded {ρ : ℝ≥0} {f : PowerSeries K} (hf : IsNull v ρ f) :
    ∃ B : ℝ≥0, 0 < B ∧ ∀ m, weight v ρ f m ≤ B := by
  obtain ⟨N, hN⟩ := hf 1 one_pos
  refine ⟨1 + ∑ m ∈ Finset.range N, weight v ρ f m, by positivity, fun m => ?_⟩
  by_cases hm : m < N
  · exact (Finset.single_le_sum (fun i _ => zero_le) (Finset.mem_range.2 hm)).trans
      (le_add_of_nonneg_left zero_le)
  · exact (hN m (not_lt.1 hm)).le.trans (le_add_of_nonneg_right zero_le)

theorem isNull_add {ρ : ℝ≥0} {f g : PowerSeries K} (hf : IsNull v ρ f) (hg : IsNull v ρ g) :
    IsNull v ρ (f + g) := by
  intro ε hε
  obtain ⟨N1, h1⟩ := hf ε hε
  obtain ⟨N2, h2⟩ := hg ε hε
  exact ⟨max N1 N2, fun m hm => (weight_add_le ρ f g m).trans_lt
    (max_lt (h1 m (le_of_max_le_left hm)) (h2 m (le_of_max_le_right hm)))⟩

theorem isNull_mul {ρ : ℝ≥0} {f g : PowerSeries K} (hf : IsNull v ρ f) (hg : IsNull v ρ g) :
    IsNull v ρ (f * g) := by
  intro ε hε
  obtain ⟨Bf, hBf, hf'⟩ := isNull_isBounded hf
  obtain ⟨Bg, hBg, hg'⟩ := isNull_isBounded hg
  obtain ⟨N1, h1⟩ := hf (ε / Bg) (div_pos hε hBg)
  obtain ⟨N2, h2⟩ := hg (ε / Bf) (div_pos hε hBf)
  refine ⟨N1 + N2, fun m hm => weight_mul_lt ρ f g m ε hε (fun p hp => ?_)⟩
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  by_cases hp1 : N1 ≤ p.1
  · calc weight v ρ f p.1 * weight v ρ g p.2 ≤ weight v ρ f p.1 * Bg := mul_le_mul_of_nonneg_left (hg' _) zero_le
      _ < ε / Bg * Bg := mul_lt_mul_of_pos_right (h1 _ hp1) hBg
      _ = ε := div_mul_cancel₀ _ hBg.ne'
  · have hp2 : N2 ≤ p.2 := by omega
    calc weight v ρ f p.1 * weight v ρ g p.2 ≤ Bf * weight v ρ g p.2 := mul_le_mul_of_nonneg_right (hf' _) zero_le
      _ < Bf * (ε / Bf) := mul_lt_mul_of_pos_left (h2 _ hp2) hBf
      _ = ε := mul_div_cancel₀ _ hBf.ne'

theorem isStrict_uniform {ρ : ℝ≥0} {f : PowerSeries K} (hs : IsStrict v ρ f) (hf : IsNull v ρ f) :
    ∃ s : ℝ≥0, s < 1 ∧ ∀ m, 0 < m → weight v ρ f m ≤ s * v (coeff 0 f) := by
  have hF : 0 < v (coeff 0 f) := pos_iff_ne_zero.2 ((v.ne_zero_iff).2 hs.1)
  obtain ⟨N, hN⟩ := hf (v (coeff 0 f) / 2) (by positivity)
  let s : ℝ≥0 := max (1 / 2) ((Finset.range N).sup (fun m =>
    if m = 0 then 0 else weight v ρ f m / v (coeff 0 f)))
  refine ⟨s, max_lt (by norm_num) ?_, fun m hm => ?_⟩
  · refine (Finset.sup_lt_iff one_pos).2 (fun m _ => ?_)
    split_ifs with h0
    · exact one_pos
    · have := hs.2 m (Nat.pos_of_ne_zero h0); rw [weight_zero] at this
      exact (div_lt_one hF).2 this
  · by_cases hmN : m < N
    · have h1 : weight v ρ f m / v (coeff 0 f) ≤ s := by
        refine le_trans ?_ (le_max_right _ _)
        have := Finset.le_sup (f := fun m => if m = 0 then (0 : ℝ≥0) else weight v ρ f m / v (coeff 0 f))
          (Finset.mem_range.2 hmN)
        simpa [hm.ne'] using this
      exact (div_le_iff₀ hF).1 h1
    · calc weight v ρ f m ≤ v (coeff 0 f) / 2 := (hN m (not_lt.1 hmN)).le
        _ = 1 / 2 * v (coeff 0 f) := by ring
        _ ≤ s * v (coeff 0 f) := mul_le_mul_of_nonneg_right (le_max_left _ _) zero_le

end

section
variable {K : Type u} [Field K] {v : Valuation K ℝ≥0}

theorem weight_mono {ρ ρ' : ℝ≥0} (h : ρ ≤ ρ') (f : PowerSeries K) (m : ℕ) :
    weight v ρ f m ≤ weight v ρ' f m :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le h m) zero_le

theorem weight_smul (Λ r : ℝ≥0) (f : PowerSeries K) (m : ℕ) :
    weight v (Λ * r) f m = weight v Λ f m * r ^ m := by
  simp only [weight, mul_pow]; ring

theorem isNull_inv {ρ : ℝ≥0} {f : PowerSeries K} (hs : IsStrict v ρ f) (hf : IsNull v ρ f) :
    IsNull v ρ f⁻¹ := by
  have hF : 0 < v (coeff 0 f) := pos_iff_ne_zero.2 ((v.ne_zero_iff).2 hs.1)
  set F0 := v (coeff 0 f)
  obtain ⟨s, hs1, hsf⟩ := isStrict_uniform hs hf
  have hsi := isStrict_inv hs
  have hg0 : ∀ m, weight v ρ f⁻¹ m ≤ F0⁻¹ := by
    intro m
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, weight_inv_zero]
    · have := hsi.2 m h0; rw [weight_inv_zero] at this; exact this.le
  intro ε hε
  set δ := ε * F0 / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨N', hN'⟩ := hf (δ * F0) (by positivity)
  set N := N' + 1
  obtain ⟨q, hq⟩ := exists_pow_lt_of_lt_one (mul_pos hε hF) hs1
  have claim : ∀ j : ℕ, ∀ m, j * N ≤ m → weight v ρ f⁻¹ m ≤ F0⁻¹ * max δ (s ^ j) := by
    intro j
    induction j with
    | zero =>
      intro m _
      exact (hg0 m).trans (le_mul_of_one_le_right zero_le (by simp))
    | succ j ih =>
      intro m hm
      have hm0 : m ≠ 0 := by
        have : N ≤ m := le_trans (by nlinarith) hm
        omega
      refine weight_inv_le ρ f hm0 _ (fun p hp h2 => ?_)
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      by_cases hp1 : N' ≤ p.1
      · calc weight v ρ f p.1 * weight v ρ f⁻¹ p.2 ≤ (δ * F0) * F0⁻¹ :=
              mul_le_mul (hN' _ hp1).le (hg0 _) zero_le zero_le
          _ = δ := by field_simp
          _ ≤ _ := le_max_left _ _
      · have hp2 : j * N ≤ p.2 := by
          have : (j + 1) * N = j * N + N := by ring
          omega
        have hp1' : 0 < p.1 := by omega
        calc weight v ρ f p.1 * weight v ρ f⁻¹ p.2 ≤ (s * F0) * (F0⁻¹ * max δ (s ^ j)) :=
              mul_le_mul (hsf _ hp1') (ih _ hp2) zero_le zero_le
          _ = s * max δ (s ^ j) := by field_simp
          _ = max (s * δ) (s ^ (j + 1)) := by rw [mul_max_of_nonneg _ _ zero_le, pow_succ']
          _ ≤ max δ (s ^ (j + 1)) :=
              max_le_max (mul_le_of_le_one_left zero_le hs1.le) le_rfl
  refine ⟨q * N, fun m hm => (claim q m hm).trans_lt ?_⟩
  rcases le_total δ (s ^ q) with h | h
  · rw [max_eq_right h]
    calc F0⁻¹ * s ^ q < F0⁻¹ * (ε * F0) := mul_lt_mul_of_pos_left hq (by positivity)
      _ = ε := by field_simp
  · rw [max_eq_left h, hδ]
    calc F0⁻¹ * (ε * F0 / 2) = ε / 2 := by field_simp
      _ < ε := half_lt_self hε

theorem isNull_of_isBounded {ρ Λ' C : ℝ≥0} {f : PowerSeries K} (hρ : ρ < Λ')
    (h : ∀ m, weight v Λ' f m ≤ C) : IsNull v ρ f := by
  have hΛ : 0 < Λ' := lt_of_le_of_lt zero_le hρ
  set r := ρ / Λ'
  have hr : r < 1 := (div_lt_one hΛ).2 hρ
  have hρr : ρ = Λ' * r := by simp only [r]; field_simp
  intro ε hε
  obtain ⟨q, hq⟩ := exists_pow_lt_of_lt_one (div_pos hε (by positivity : (0 : ℝ≥0) < C + 1)) hr
  refine ⟨q, fun m hm => ?_⟩
  rw [hρr, weight_smul]
  calc weight v Λ' f m * r ^ m ≤ (C + 1) * r ^ q :=
        mul_le_mul ((h m).trans (le_add_of_nonneg_right zero_le))
          (pow_le_pow_of_le_one zero_le hr.le hm) zero_le zero_le
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hq (by positivity)
    _ = ε := by field_simp

theorem isStrict_eventually {Λ Λ' C : ℝ≥0} {f : PowerSeries K} (hΛ : Λ < Λ')
    (hs : IsStrict v Λ f) (h : ∀ m, weight v Λ' f m ≤ C) : ∀ᶠ ρ in 𝓝 Λ, IsStrict v ρ f := by
  obtain ⟨Λm, h1, h2⟩ := exists_between hΛ
  have hΛ' : 0 < Λ' := lt_of_le_of_lt zero_le hΛ
  have hF : 0 < v (coeff 0 f) := pos_iff_ne_zero.2 ((v.ne_zero_iff).2 hs.1)
  set r := Λm / Λ'
  have hr : r < 1 := (div_lt_one hΛ').2 h2
  have hmr : Λm = Λ' * r := by simp only [r]; field_simp
  obtain ⟨q, hq⟩ := exists_pow_lt_of_lt_one
    (div_pos hF (by positivity : (0 : ℝ≥0) < C + 1)) hr
  have e1 : ∀ᶠ ρ in 𝓝 Λ, ρ < Λm := Iio_mem_nhds h1
  have e2 : ∀ᶠ ρ in 𝓝 Λ, ∀ m ∈ Finset.range q, 0 < m → weight v ρ f m < v (coeff 0 f) := by
    refine (Filter.eventually_all_finset _).2 (fun m _ => ?_)
    by_cases hm : 0 < m
    · have ht : Filter.Tendsto (fun ρ : ℝ≥0 => weight v ρ f m) (𝓝 Λ) (𝓝 (weight v Λ f m)) :=
        ((continuous_const.mul (continuous_pow m)).tendsto Λ)
      have hlt : weight v Λ f m < v (coeff 0 f) := by have := hs.2 m hm; rwa [weight_zero] at this
      filter_upwards [ht.eventually_lt_const hlt] with ρ hρ _ using hρ
    · exact Filter.Eventually.of_forall (fun ρ h => absurd h hm)
  filter_upwards [e1, e2] with ρ hρ1 hρ2
  refine ⟨hs.1, fun m hm => ?_⟩
  rw [weight_zero]
  by_cases hmq : m < q
  · exact hρ2 m (Finset.mem_range.2 hmq) hm
  · calc weight v ρ f m ≤ weight v Λm f m := weight_mono hρ1.le f m
      _ = weight v Λ' f m * r ^ m := by rw [hmr, weight_smul]
      _ ≤ (C + 1) * r ^ q := mul_le_mul ((h m).trans (le_add_of_nonneg_right zero_le))
          (pow_le_pow_of_le_one zero_le hr.le (not_lt.1 hmq)) zero_le zero_le
      _ < (C + 1) * (v (coeff 0 f) / (C + 1)) := mul_lt_mul_of_pos_left hq (by positivity)
      _ = v (coeff 0 f) := by field_simp

end
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NewtonIteration
