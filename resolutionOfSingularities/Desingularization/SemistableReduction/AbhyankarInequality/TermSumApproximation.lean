import Desingularization.SemistableReduction.AbhyankarInequality.TermOfValue
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.ImmediateExtensions.FrobeniusImageTermSystem
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
variable {p : ℕ} [Fact p.Prime] [CharP Ω p]

theorem mem_henselization_of_hasLeadingTerms_of_val_le_one (hH : NewtonHenselPolynomial k Ω w) {F L : IntermediateField k Ω} {T : Set Ω}
    (hTSubHenselization : T ⊆ Desingularization.henselization w F) (hLead : HasLeadingTerms w T L) {y : Ω} (hy : y ∈ L)
    (ha : y ^ p - y ∈ Desingularization.henselization w F) (ha1 : w (y ^ p - y) ≤ 1) : y ∈ Desingularization.henselization w F := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  by_cases hy0 : y = 0
  · rw [hy0]; exact (HenselizationClosureDistance.henselization w F).zero_mem
  obtain ⟨t, ht, hyt⟩ := hLead y hy hy0
  have hwy : w y ≤ 1 := by
    by_contra hgt; push Not at hgt
    have hlt : w y < w (y ^ p) := by
      rw [map_pow]; exact lt_of_eq_of_lt (pow_one _).symm (pow_lt_pow_right₀ hgt hp1)
    have : w (y ^ p - y) = w (y ^ p) := by
      apply Valuation.map_eq_of_sub_lt
      rw [show y ^ p - y - y ^ p = -y by ring, Valuation.map_neg]; exact hlt
    rw [this, map_pow] at ha1
    exact absurd ha1 (not_le.2 (one_lt_pow₀ hgt hp0))
  have hwt : w t = w y := by
    apply Valuation.map_eq_of_sub_lt; rw [Valuation.map_sub_swap]; exact hyt
  exact mem_henselization_of_val_sub_lt_one hH (hTSubHenselization ht) (hwt ▸ hwy) (lt_of_lt_of_le hyt hwy) ha ha1

noncomputable def valueWeight (δ : ℝ≥0 → ℕ) (v : ℝ≥0) : ℕ := if 1 < v then δ v + 1 else 0

theorem mem_henselization_of_approx_by_termSums (hH : NewtonHenselPolynomial k Ω w) {κ F L : IntermediateField k Ω} {T : Set Ω}
    (hT : IsTermSystem w κ T) (hTSubHenselization : T ⊆ Desingularization.henselization w F) (hEL : Desingularization.henselization w F ⊆ L) (hLead : HasLeadingTerms w T L)
    (δ : ℝ≥0 → ℕ) (hδ : ∀ t ∈ T, w t ≠ 1 → δ (w t) < δ (w t ^ p)) (n : ℕ) :
    ∀ y ∈ L, y ^ p - y ∈ Desingularization.henselization w F → ∀ (s : Finset ℝ≥0) (f : ℝ≥0 → Ω),
      (∀ v ∈ s, IsZeroOrTermOfValue w T v (f v)) → w (y ^ p - y - ∑ v ∈ s, f v) < 1 →
      ∑ v ∈ s, valueWeight δ v ≤ n → y ∈ Desingularization.henselization w F := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro y hy ha s f hgood happ hμ
  classical
  by_cases hne : (s.filter (fun v => 1 < v ∧ f v ≠ 0)).Nonempty
  swap
  · have hall : ∀ v ∈ s, w (f v) ≤ 1 := by
      intro v hv
      rcases hgood v hv with h0 | ⟨hfT, hwv⟩
      · rw [h0, map_zero]; exact zero_le
      · rw [hwv]; by_contra hc; push Not at hc
        exact hne ⟨v, Finset.mem_filter.2 ⟨hv, hc, fun h => hT.2.1 (h ▸ hfT)⟩⟩
    have hs : w (∑ v ∈ s, f v) ≤ 1 := Valuation.map_sum_le w hall
    have h1 : w (y ^ p - y) ≤ 1 := by
      have e : y ^ p - y = (y ^ p - y - ∑ v ∈ s, f v) + ∑ v ∈ s, f v := by ring
      rw [e]; exact Valuation.map_add_le w happ.le hs
    exact mem_henselization_of_hasLeadingTerms_of_val_le_one hH hTSubHenselization hLead hy ha h1
  set s1 := s.filter (fun v => 1 < v ∧ f v ≠ 0) with hs1
  set m := s1.max' hne with hmdef
  have hm1 : m ∈ s1 := Finset.max'_mem _ _
  obtain ⟨hms, hm1', hfm0⟩ := Finset.mem_filter.1 hm1
  rcases hgood m hms with h | ⟨htT, hwt⟩
  · exact absurd h hfm0
  have hm0 : m ≠ 0 := ne_of_gt (lt_trans zero_lt_one hm1')
  have hrest : ∀ v ∈ s.erase m, w (f v) < m := by
    intro v hv
    obtain ⟨hvm, hvs⟩ := Finset.mem_erase.1 hv
    rcases hgood v hvs with h0 | ⟨hfT, hwv⟩
    · rw [h0, map_zero]; exact lt_trans zero_lt_one hm1'
    · rw [hwv]
      by_cases hv1 : 1 < v
      · have : v ∈ s1 := Finset.mem_filter.2 ⟨hvs, hv1, fun h => hT.2.1 (h ▸ hfT)⟩
        exact lt_of_le_of_ne (Finset.le_max' _ _ this) hvm
      · push Not at hv1; exact lt_of_le_of_lt hv1 hm1'
  have hsr : w (∑ v ∈ s.erase m, f v) < m := Valuation.map_sum_lt w hm0 hrest
  have hsum : ∑ v ∈ s, f v = f m + ∑ v ∈ s.erase m, f v := (Finset.add_sum_erase s f hms).symm
  have hpt1 : w (y ^ p - y - f m) < m := by
    have e : y ^ p - y - f m = (y ^ p - y - ∑ v ∈ s, f v) + ∑ v ∈ s.erase m, f v := by
      rw [hsum]; ring
    rw [e]; exact Valuation.map_add_lt w (happ.trans hm1') hsr
  have hpw : w (y ^ p - y) = m := by
    rw [← hwt]; exact Valuation.map_eq_of_sub_lt w (hwt.symm ▸ hpt1)
  have hy1 : 1 < w y := by
    by_contra hc; push Not at hc
    have : w (y ^ p - y) ≤ 1 :=
      Valuation.map_sub_le w (by rw [map_pow]; exact pow_le_one₀ zero_le hc) hc
    rw [hpw] at this; exact absurd hm1' (not_lt.2 this)
  have hyp : w y < w (y ^ p) := by
    rw [map_pow]; exact lt_of_eq_of_lt (pow_one _).symm (pow_lt_pow_right₀ hy1 hp1)
  have hwyp : w (y ^ p) = m := by
    rw [← hpw]; symm; apply Valuation.map_eq_of_sub_lt
    rw [show y ^ p - y - y ^ p = -y by ring, Valuation.map_neg]; exact hyp
  have hym : w y < m := hwyp ▸ hyp
  have hypt : w (y ^ p - f m) < m := by
    have e : y ^ p - f m = (y ^ p - y - f m) + y := by ring
    rw [e]; exact Valuation.map_add_lt w hpt1 hym
  have hy0 : y ≠ 0 := by
    intro h; rw [h, map_zero] at hy1; exact absurd hy1 (not_lt.2 zero_le)
  obtain ⟨t', ht'T, hyt'⟩ := hLead y hy hy0
  have hwt' : w t' = w y := by
    apply Valuation.map_eq_of_sub_lt; rw [Valuation.map_sub_swap]; exact hyt'
  have hpt : t' ^ p = f m := by
    apply eq_of_isTermSystem_of_val_sub_lt hT (pow_mem_of_isTermSystem hT ht'T p) htT
    rw [hwt]
    have e : t' ^ p - f m = (y ^ p - f m) - (y - t') ^ p := by rw [sub_pow_char]; ring
    rw [e]; refine Valuation.map_sub_lt w hypt ?_
    rw [← hwyp, map_pow, map_pow]; exact pow_lt_pow_left₀ hyt' zero_le hp0
  have hap : w t' ^ p = m := by rw [← hwt, ← hpt, map_pow]
  have ha1 : 1 < w t' := hwt' ▸ hy1
  have ham : w t' < m := hwt' ▸ hym
  have hδa : δ (w t') < δ m := by
    have := hδ t' ht'T (ne_of_gt ha1); rwa [hap] at this
  set a := w t' with hadef
  set S₀ := (s.erase m).erase a with hS₀
  set b := (if a ∈ s then f a else 0) + t' with hb
  set f' : ℝ≥0 → Ω := fun v => if v = a then b else f v with hf'
  have haS₀ : a ∉ S₀ := by simp [hS₀]
  have hsum' : ∑ v ∈ insert a S₀, f' v = b + ∑ v ∈ S₀, f v := by
    rw [Finset.sum_insert haS₀]
    congr 1
    · simp [hf']
    · apply Finset.sum_congr rfl; intro v hv
      have : v ≠ a := Finset.ne_of_mem_erase hv
      simp [hf', this]
  have hsumE : ∑ v ∈ s.erase m, f v = (if a ∈ s then f a else 0) + ∑ v ∈ S₀, f v := by
    split_ifs with has
    · exact (Finset.add_sum_erase _ f (Finset.mem_erase.2 ⟨ne_of_lt ham, has⟩)).symm
    · rw [zero_add, hS₀, Finset.erase_eq_of_notMem (fun h => has (Finset.mem_of_mem_erase h))]
  have hμE : ∑ v ∈ s, valueWeight δ v = valueWeight δ m + ∑ v ∈ s.erase m, valueWeight δ v :=
    (Finset.add_sum_erase s _ hms).symm
  have hμ' : ∑ v ∈ insert a S₀, valueWeight δ v ≤ valueWeight δ a + ∑ v ∈ s.erase m, valueWeight δ v := by
    rw [Finset.sum_insert haS₀]
    exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)) _
  have hga : valueWeight δ a < valueWeight δ m := by
    simp only [valueWeight, if_pos ha1, if_pos hm1']; omega
  have hlt : ∑ v ∈ insert a S₀, valueWeight δ v < n := by omega
  have ht'E : t' ∈ Desingularization.henselization w F := hTSubHenselization ht'T
  have hyL : y - t' ∈ L := sub_mem hy (hEL ht'E)
  have hp1e : (y - t') ^ p - (y - t') = (y ^ p - y) - f m + t' := by rw [sub_pow_char, hpt]; ring
  have ha' : (y - t') ^ p - (y - t') ∈ Desingularization.henselization w F := by
    rw [hp1e]
    exact (HenselizationClosureDistance.henselization w F).add_mem ((HenselizationClosureDistance.henselization w F).sub_mem ha (hTSubHenselization htT)) ht'E
  have hgood' : ∀ v ∈ insert a S₀, IsZeroOrTermOfValue w T v (f' v) := by
    intro v hv
    rcases Finset.mem_insert.1 hv with rfl | hv
    · simp only [hf', if_pos rfl]
      apply isZeroOrTermOfValue_add hT
      · split_ifs with has
        · exact hgood _ has
        · exact Or.inl rfl
      · exact Or.inr ⟨ht'T, rfl⟩
    · have hva : v ≠ a := Finset.ne_of_mem_erase hv
      simp only [hf', if_neg hva]
      exact hgood v (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv))
  have happ' : w ((y - t') ^ p - (y - t') - ∑ v ∈ insert a S₀, f' v) < 1 := by
    rw [hsum', hp1e]
    have : y ^ p - y - f m + t' - (b + ∑ v ∈ S₀, f v) = y ^ p - y - ∑ v ∈ s, f v := by
      rw [hsum, hsumE, hb]; ring
    rw [this]; exact happ
  have := ih _ hlt (y - t') hyL ha' (insert a S₀) f' hgood' happ' le_rfl
  have e : y = (y - t') + t' := by ring
  rw [e]; exact (HenselizationClosureDistance.henselization w F).add_mem this ht'E

end Desingularization.SemistableReduction.ImmediateExtensions.FrobeniusImageTermSystem
