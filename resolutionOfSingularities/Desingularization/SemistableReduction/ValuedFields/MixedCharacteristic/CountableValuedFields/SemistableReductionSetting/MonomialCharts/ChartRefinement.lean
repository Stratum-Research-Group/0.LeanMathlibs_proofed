import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LocalUniformizationReduction.AdmissibleMonomial
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LocalUniformizationReduction.ValuationRefinement
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CountableValuedFields.SemistableReductionSetting.MonomialCharts.Monomialization
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CountableValuedFields.SemistableReductionSetting.SemistableReductionSetting
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase.LocalReduction.ChartRefinement
open Desingularization.SemistableReduction.RegularModels Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.LocalUniformizationReduction
open Desingularization.SemistableReduction.RegularModels
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase
open Desingularization.SemistableReduction.RegularModels.LocalUniformization
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm hiding linkOfVertex

section
variable {p : ℕ} {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {C : Subfield Ω}

theorem exists_pos_valuation_lt (hS : SemistableReductionSetting p w C) : ∃ t : C, 0 < w (algebraMap C Ω t) ∧ w (algebraMap C Ω t) < 1 := by
  obtain ⟨t, ht0, ht1⟩ := hS.2.2.2.2.1
  have ht0' : w (algebraMap C Ω t) ≠ 0 := ht0
  have ht1' : w (algebraMap C Ω t) ≠ 1 := ht1
  have hp : 0 < w (algebraMap C Ω t) := pos_iff_ne_zero.2 ht0'
  rcases lt_or_gt_of_ne ht1' with h | h
  · exact ⟨t, hp, h⟩
  · refine ⟨t⁻¹, ?_, ?_⟩
    · rw [map_inv₀, map_inv₀]; exact inv_pos.2 hp
    · rw [map_inv₀, map_inv₀]; exact inv_lt_one_of_one_lt₀ h

theorem valueGroup_dense (hS : SemistableReductionSetting p w C) {α β : ℝ≥0} (hα : 0 < α) (hαβ : α < β) :
    ∃ c : C, α < w (algebraMap C Ω c) ∧ w (algebraMap C Ω c) < β := by
  classical
  have : IsAlgClosed C := hS.2.2.2.1
  obtain ⟨t, hq0, hq1⟩ := exists_pos_valuation_lt hS
  have hβ : 0 < β := hα.trans hαβ
  have hρ : α / β < 1 := (div_lt_one₀ hβ).2 hαβ
  obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one hq0 hρ
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, pow_zero] at hn; exact absurd (hn.trans hq1) (lt_irrefl 1)
    · exact h
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq t hn0
  have hln : w (algebraMap C Ω z) ^ n = w (algebraMap C Ω t) := by rw [← map_pow, ← map_pow, hz]
  have hl1 : w (algebraMap C Ω z) < 1 := by
    by_contra h
    rw [not_lt] at h
    have := one_le_pow₀ h (n := n)
    rw [hln] at this
    exact absurd (this.trans_lt hq1) (lt_irrefl 1)
  have hlρ : α / β < w (algebraMap C Ω z) := by
    by_contra h
    rw [not_lt] at h
    have := pow_le_pow_left₀ zero_le h n
    rw [hln] at this
    exact absurd (this.trans_lt hn) (lt_irrefl _)
  have hl0 : 0 < w (algebraMap C Ω z) := lt_of_le_of_lt zero_le hlρ
  obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one hα hq1
  have hbpos : 0 < w (algebraMap C Ω t) ^ N := pow_pos hq0 N
  have hlinv : 1 < (w (algebraMap C Ω z))⁻¹ := (one_lt_inv₀ hl0).2 hl1
  have hex : ∃ j : ℕ, α < w (algebraMap C Ω t) ^ N * (w (algebraMap C Ω z))⁻¹ ^ j := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (α / w (algebraMap C Ω t) ^ N) hlinv
    exact ⟨j, (div_lt_iff₀' hbpos).1 hj⟩
  have hj := Nat.find_spec hex
  have hj0 : Nat.find hex ≠ 0 := fun h => by
    rw [h, pow_zero, mul_one] at hj; exact absurd (hj.trans hN) (lt_irrefl α)
  obtain ⟨j1, hj1⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  have hmin : ¬ α < w (algebraMap C Ω t) ^ N * (w (algebraMap C Ω z))⁻¹ ^ j1 :=
    Nat.find_min hex (by omega)
  rw [not_lt] at hmin
  have hval : w (algebraMap C Ω (t ^ N * z⁻¹ ^ Nat.find hex)) =
      w (algebraMap C Ω t) ^ N * (w (algebraMap C Ω z))⁻¹ ^ Nat.find hex := by
    simp only [map_mul, map_pow, map_inv₀]
  refine ⟨t ^ N * z⁻¹ ^ Nat.find hex, by rw [hval]; exact hj, ?_⟩
  rw [hval, hj1, pow_succ, ← mul_assoc]
  calc w (algebraMap C Ω t) ^ N * (w (algebraMap C Ω z))⁻¹ ^ j1 * (w (algebraMap C Ω z))⁻¹
      ≤ α * (w (algebraMap C Ω z))⁻¹ := mul_le_mul_of_nonneg_right hmin zero_le
    _ < β := by
      rw [← div_eq_mul_inv, div_lt_iff₀ hl0]
      have := (div_lt_iff₀ hβ).1 hlρ
      rwa [mul_comm] at this

end

theorem chart_refinement (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : ChartRefinement p w C := by
  classical
  intro _ hS r s x W θ hsh _ M hM
  have : IsAlgClosed C := hS.2.2.2.1
  have hx : ∀ i, x i ≠ 0 := hsh.1.1
  have hxpos : ∀ i, 0 < w (x i) := fun i => pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 (hx i))
  choose! γ hγ a e he heU using hM
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Ω → Ω, ∀ m, ℓ m = algebraMap C Ω (γ m) * ∏ i, x i ^ a m i := ⟨_, fun _ => rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : Ω → ℕ, ∀ m, k m = ∑ i, (a m i).natAbs := ⟨_, fun _ => rfl⟩
  obtain ⟨nn, hnn⟩ : ∃ nn : Ω → Fin r → ℕ, ∀ m i, nn m i = (a m i + k m).toNat := ⟨_, fun _ _ => rfl⟩
  have hak : ∀ m i, 0 ≤ a m i + (k m : ℤ) := fun m i => by
    have h1 : (a m i).natAbs ≤ k m := by
      rw [hk]; exact Finset.single_le_sum (f := fun j => (a m j).natAbs) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have h2 := Int.le_natAbs (a := -a m i)
    rw [Int.natAbs_neg] at h2
    have h3 : ((a m i).natAbs : ℤ) ≤ k m := by exact_mod_cast h1
    linarith
  set μ := M.sup fun m => if w (ℓ m) < 1 then w (ℓ m) else 0 with hμdef
  have hμ : μ < 1 := (Finset.sup_lt_iff (by rw [bot_eq_zero]; exact zero_lt_one)).2 fun m _ => by
    split_ifs with h
    exacts [h, zero_lt_one]
  set Kmax := M.sup fun m => k m + ∑ i, nn m i with hKdef
  obtain ⟨c0, hc0a, hc0b⟩ := valueGroup_dense hS (α := max μ (1 / 2)) (β := 1)
    (lt_of_lt_of_le (by norm_num) (le_max_right _ _)) (max_lt hμ (by norm_num))
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq c0 (Nat.succ_pos Kmax)
  set η := w (algebraMap C Ω z) with hηdef
  have hηK : η ^ (Kmax + 1) = w (algebraMap C Ω c0) := by rw [hηdef, ← map_pow, ← map_pow, hz]
  have hη1 : η < 1 := by
    by_contra h
    rw [not_lt] at h
    have := one_le_pow₀ h (n := Kmax + 1)
    rw [hηK] at this
    exact absurd (this.trans_lt hc0b) (lt_irrefl 1)
  have hc0pos : 0 < w (algebraMap C Ω c0) := lt_of_le_of_lt zero_le hc0a
  have hη0 : 0 < η := by
    rcases (zero_le : 0 ≤ η).lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, zero_pow (Nat.succ_ne_zero _)] at hηK
      rw [← hηK] at hc0pos
      exact lt_irrefl 0 hc0pos
  have hηm : ∀ m ∈ M, w (ℓ m) < 1 → w (ℓ m) < η ^ (k m + ∑ i, nn m i) := fun m hm h => by
    have h1 : w (ℓ m) ≤ μ := by
      have := Finset.le_sup (f := fun m => if w (ℓ m) < 1 then w (ℓ m) else 0) hm
      simpa [h] using this
    have h2 : η ^ (Kmax + 1) ≤ η ^ (k m + ∑ i, nn m i) :=
      pow_le_pow_of_le_one zero_le hη1.le
        (le_trans (Finset.le_sup (f := fun m => k m + ∑ i, nn m i) hm) (Nat.le_succ _))
    rw [hηK] at h2
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hc0a) h2)
  have hxlt : ∀ i, w (x i) < w (x i) / η := fun i => by
    rw [lt_div_iff₀ hη0]; exact mul_lt_of_lt_one_right (hxpos i) hη1
  choose cf hcf1 hcf2 using fun i => valueGroup_dense hS (hxpos i) (hxlt i)
  have hcf0 : ∀ i, cf i ≠ 0 := fun i h => by
    have := hcf1 i; rw [h, map_zero, map_zero] at this; exact absurd this (not_lt.2 zero_le)
  have hcfpos : ∀ i, 0 < w (algebraMap C Ω (cf i)) := fun i => (hxpos i).trans (hcf1 i)
  obtain ⟨x', hx'⟩ : ∃ x' : Fin r → Ω, ∀ i, x' i = x i / algebraMap C Ω (cf i) := ⟨_, fun _ => rfl⟩
  have hwx' : ∀ i, w (x' i) = w (x i) / w (algebraMap C Ω (cf i)) := fun i => by rw [hx', map_div₀]
  have hx'1 : ∀ i, w (x' i) < 1 := fun i => by rw [hwx', div_lt_one₀ (hcfpos i)]; exact hcf1 i
  have hx'η : ∀ i, η < w (x' i) := fun i => by
    rw [hwx', lt_div_iff₀ (hcfpos i)]
    have := hcf2 i
    rw [lt_div_iff₀ hη0, mul_comm] at this
    exact this
  have hx'0 : ∀ i, x' i ≠ 0 := fun i => by
    intro h; have := hx'η i; rw [h, map_zero] at this; exact absurd hη0 (not_lt.2 this.le)
  have hPpos : 0 < ∏ i, w (x' i) := Finset.prod_pos fun i _ => hη0.trans (hx'η i)
  obtain ⟨π, hπ1, hπ2⟩ := valueGroup_dense hS (mul_pos hη0 hPpos) (mul_lt_of_lt_one_left hPpos hη1)
  have hπpos : 0 < w (algebraMap C Ω π) := (mul_pos hη0 hPpos).trans hπ1
  have hπ0 : π ≠ 0 := fun h => by rw [h, map_zero, map_zero] at hπpos; exact lt_irrefl 0 hπpos
  have hadm : IsAdmissible w C x π x' := ⟨⟨cf, hcf0, hx'⟩, hx'1, hπ0, by rw [map_prod]; exact hπ2⟩
  have hwxz : w (chartCoordinate π x') = w (algebraMap C Ω π) / ∏ i, w (x' i) := by rw [chartCoordinate, map_div₀, map_prod]
  have hxzη : η ≤ w (chartCoordinate π x') := by
    rw [hwxz, le_div_iff₀ hPpos]; exact hπ1.le
  have hxzB : chartCoordinate π x' ∈ BlowupChartRing w C π x' W θ := Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl rfl)))
  have hx'B : ∀ i, x' i ∈ BlowupChartRing w C π x' W θ := fun i => Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
  have hocB : ∀ c : C, w (algebraMap C Ω c) ≤ 1 → algebraMap C Ω c ∈ BlowupChartRing w C π x' W θ := fun c hc =>
    (BlowupChartRing w C π x' W θ).algebraMap_mem (⟨c, (Valuation.mem_integer_iff _ _).2 hc⟩ : valuationRing C w)
  have hfull : ∀ m ∈ M, w (ℓ m) < 1 → LocalUniformizationGeneral w C (LocalizedCoordinateRing w C π x' W θ) (ℓ m) := by
    intro m hm hlt
    have hxi : ∀ i, x i = algebraMap C Ω (cf i) * x' i := fun i => by
      have := (map_ne_zero (algebraMap C Ω)).2 (hcf0 i)
      rw [hx' i]; field_simp
    have hpow : ∀ i, x' i ^ nn m i = x' i ^ a m i * x' i ^ k m := fun i => by
      rw [hnn, ← zpow_natCast, Int.toNat_of_nonneg (hak m i), zpow_add₀ (hx'0 i), zpow_natCast]
    obtain ⟨g0, hg0⟩ : ∃ g0 : Ω, g0 = chartCoordinate π x' ^ k m * ∏ i, x' i ^ nn m i := ⟨_, rfl⟩
    obtain ⟨ϖ, hϖ⟩ : ∃ ϖ : C, ϖ = γ m * (∏ i, cf i ^ a m i) * (π ^ k m)⁻¹ := ⟨_, rfl⟩
    have hP0 : ∏ i, x' i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hx'0 i
    have hπΩ : algebraMap C Ω π ≠ 0 := (map_ne_zero _).2 hπ0
    have heq : ℓ m = algebraMap C Ω ϖ * g0 := by
      rw [hℓ, hg0, hϖ, Finset.prod_congr rfl fun i _ => hpow i, Finset.prod_mul_distrib, Finset.prod_pow]
      simp only [hxi, mul_zpow, Finset.prod_mul_distrib, map_mul, map_prod, map_zpow₀, map_inv₀, map_pow, chartCoordinate, div_pow]
      field_simp
    have hg0B : g0 ∈ BlowupChartRing w C π x' W θ := hg0 ▸
      (BlowupChartRing w C π x' W θ).mul_mem ((BlowupChartRing w C π x' W θ).pow_mem hxzB _)
        ((BlowupChartRing w C π x' W θ).prod_mem fun i _ => (BlowupChartRing w C π x' W θ).pow_mem (hx'B i) _)
    have hwg0 : η ^ (k m + ∑ i, nn m i) ≤ w g0 := by
      rw [hg0, map_mul, map_pow, map_prod, pow_add, ← Finset.prod_pow_eq_pow_sum]
      exact mul_le_mul (pow_le_pow_left₀ zero_le hxzη _)
        (Finset.prod_le_prod₀ (fun i _ => zero_le) fun i _ => by rw [map_pow]; exact pow_le_pow_left₀ zero_le (hx'η i).le _)
        zero_le zero_le
    refine ⟨ϖ, ?_, g0, mem_center_of_mem hg0B, heq⟩
    by_contra h
    rw [not_lt] at h
    have h1 : w g0 ≤ w (ℓ m) := by rw [heq, Valuation.map_mul w (algebraMap C Ω ϖ) g0]; exact le_mul_of_one_le_left zero_le h
    exact absurd (lt_of_lt_of_le (hηm m hm hlt) (hwg0.trans h1)) (lt_irrefl _)
  refine ⟨π, x', hadm, fun m hm => ?_⟩
  obtain ⟨heR, hew⟩ := heU m hm π x' hadm
  have hme : m = ℓ m * e m := by rw [hℓ]; exact he m hm
  have hwm : w m = w (ℓ m) := by
    have := congrArg w hme
    rw [this, map_mul, hew, mul_one]
  refine ⟨?_, fun h1 => ?_, fun h1 => ?_⟩
  · rw [hme, hℓ, mul_comm]
    exact (isMonomial_of_isAdmissible hadm (γ m) (hγ m hm) (a m)).unit_mul heR hew
  · rw [hwm] at h1
    rw [hme]
    refine center_mul ?_ heR
    rcases h1.lt_or_eq with h | h
    · obtain ⟨ϖ, hϖ, g, hg, hl⟩ := hfull m hm h
      rw [hl]; exact center_mul (mem_center_of_mem (hocB ϖ hϖ.le)) hg
    · have hγw : w (algebraMap C Ω (γ m)) ≠ 0 :=
        (Valuation.ne_zero_iff w).2 ((map_ne_zero _).2 (hγ m hm))
      have hprod : ∏ i, w (x i) ^ a m i = w ((((γ m)⁻¹ : C)) : Ω) := by
        rw [hℓ, map_mul, map_prod] at h
        simp only [map_zpow₀] at h
        push_cast
        rw [map_inv₀]
        exact eq_inv_of_mul_eq_one_right h
      have ha0 := hsh.1.2 (a m) (γ m)⁻¹ (inv_ne_zero (hγ m hm)) hprod
      have hl : ℓ m = algebraMap C Ω (γ m) := by rw [hℓ, ha0]; simp
      rw [hl]
      exact mem_center_of_mem (hocB _ (le_of_eq (by rw [← hl, h])))
  · rw [hwm] at h1
    obtain ⟨ϖ, hϖ, g, hg, hl⟩ := hfull m hm h1
    exact ⟨ϖ, hϖ, g * e m, center_mul hg heR, by rw [← mul_assoc, ← hl]; exact hme⟩

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase.LocalReduction.ChartRefinement
