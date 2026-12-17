import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.SeriesEvaluation
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace BoundedCoefficients
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

theorem normValuation_apply (x : Ω) : normValuation Ω x = ‖x‖₊ := rfl

theorem nnnorm_le_one_of_mem_centerLocalization {B : Subalgebra k Ω} (hB : ∀ f ∈ B, normValuation Ω f ≤ 1) {x : Ω} (hx : x ∈ centerLocalization (normValuation Ω) B) :
    ‖x‖₊ ≤ 1 := by
  obtain ⟨g, hg, h, _, hh, rfl⟩ := hx
  rw [normValuation_apply] at hh
  rw [nnnorm_div, hh, div_one]
  exact hB g hg

theorem mem_centerLocalization_of_mem {B : Subalgebra k Ω} {x : Ω} (hx : x ∈ B) : x ∈ centerLocalization (normValuation Ω) B :=
  ⟨x, hx, 1, one_mem _, by simp, by simp⟩

theorem nnnorm_le_one_of_mem_axisRing (A : PowerSeriesFlow L) {x : Ω} (hx : x ∈ A.Sg) : ‖x‖₊ ≤ 1 := by
  obtain ⟨κg, B, hB, hS⟩ := A.Sg_aff
  have hxc : x ∈ centerLocalization (normValuation Ω) B := by rw [← hS]; exact hx
  exact nnnorm_le_one_of_mem_centerLocalization hB.2.1 hxc

theorem coeffBounded_of_mem_axisRing (A : PowerSeriesFlow L) {f : L} (hf : (f : Ω) ∈ A.Sg) : CoeffBounded A 1 1 f := fun e => by
  rw [one_pow, mul_one]; exact nnnorm_le_one_of_mem_axisRing A (A.Sg_co f e hf)

theorem nnnorm_algebraMap_le_one (hk : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1) (c : k) :
    ‖algebraMap k Ω c‖₊ ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · have h1 := hk c hc
    rw [← NNReal.coe_le_coe]; simp [h1]

theorem coeffBounded_of_mul_eq_of_mem_axisRing (A : PowerSeriesFlow L) {g n d : L} (hn : (n : Ω) ∈ A.Sg) (hd : (d : Ω) ∈ A.Sg) (hd0 : (d : Ω) ≠ 0)
    (hgd : g * d = n) (hg1 : ‖(g : Ω)‖₊ ≤ 1) : CoeffBounded A (‖(d : Ω)‖₊ ^ 2) 1 g := by
  have hdpos : 0 < ‖(d : Ω)‖₊ := nnnorm_pos.mpr hd0
  have hdle : ‖(d : Ω)‖₊ ≤ 1 := nnnorm_le_one_of_mem_axisRing A hd
  have h1 : CoeffBounded A ‖(d : Ω)‖₊ (1 / ‖(d : Ω)‖₊) g := by
    refine coeffBounded_of_mul_eq_of_coeff_le A hgd hd0 (fun e he => ?_) (fun e => ?_)
    · calc ‖A.coeff e d‖₊ * ‖(d : Ω)‖₊ ^ e ≤ 1 * ‖(d : Ω)‖₊ ^ 1 :=
            mul_le_mul' (by simpa using coeffBounded_of_mem_axisRing A hd e) (pow_le_pow_of_le_one zero_le hdle he)
        _ = _ := by simp
    · rw [one_div, inv_mul_cancel₀ hdpos.ne']
      calc ‖A.coeff e n‖₊ * ‖(d : Ω)‖₊ ^ e ≤ 1 * 1 := by
            gcongr
            · simpa using coeffBounded_of_mem_axisRing A hn e
            · exact pow_le_one₀ zero_le hdle
        _ = 1 := one_mul 1
  have h2 := coeffBounded_one_mul_of_le_one A h1 hg1 hdle (by rw [one_div, inv_mul_cancel₀ hdpos.ne'])
  rwa [← pow_two] at h2

theorem coeff_apply_zero (A : PowerSeriesFlow L) (e : ℕ) : A.coeff e 0 = 0 := by simp [PowerSeriesFlow.coeff, expansionCoeff]

theorem coeffBounded_zero (A : PowerSeriesFlow L) (t : ℝ≥0) : CoeffBounded A t 1 0 := fun e => by simp [coeff_apply_zero]

theorem exists_common_radius (s : Finset Ω) (P : ℝ≥0 → Ω → Prop) (mono : ∀ t t' x, t' ≤ t → P t x → P t' x)
    (h : ∀ x ∈ s, ∃ t, 0 < t ∧ t ≤ 1 ∧ P t x) : ∃ t, 0 < t ∧ t ≤ 1 ∧ ∀ x ∈ s, P t x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, le_rfl, by simp⟩
  | insert a s ha ih =>
    obtain ⟨t₁, h1, h1', h1''⟩ := ih fun x hx => h x (Finset.mem_insert_of_mem hx)
    obtain ⟨t₂, h2, h2', h2''⟩ := h a (Finset.mem_insert_self a s)
    refine ⟨min t₁ t₂, lt_min h1 h2, min_le_of_left_le h1', fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact mono _ _ _ (min_le_right _ _) h2''
    · exact mono _ _ _ (min_le_left _ _) (h1'' x hx)

theorem exists_coeffBounded_of_mem_centerLocalization (A : PowerSeriesFlow L) (hk : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1) {κ : Subfield Ω} (hκ : ∀ c ∈ κ, c ∈ A.Sg) {B' : Subalgebra k Ω}
    (hB' : IsAffineModel κ (normValuation Ω) L B') : ∃ t : ℝ≥0, 0 < t ∧ t ≤ 1 ∧
      ∀ f : L, (f : Ω) ∈ centerLocalization (normValuation Ω) B' → CoeffBounded A t 1 f := by
  classical
  obtain ⟨κg, B, hB, hS⟩ := A.Sg_aff
  have hBS : ∀ x ∈ B, x ∈ A.Sg := fun x hx => by
    have hxc : x ∈ centerLocalization (normValuation Ω) B := mem_centerLocalization_of_mem hx
    rw [← hS] at hxc; exact hxc
  obtain ⟨s, hs⟩ := hB'.exists_finset_eq_adjoin_union
  replace hs := hs.symm
  have hsL : ∀ x ∈ B', x ∈ L := fun x hx => IsAffineModel.le_toSubalgebra hB' hx
  have step1 : ∀ x ∈ s, ∃ t, 0 < t ∧ t ≤ 1 ∧ ∀ hL : x ∈ L, CoeffBounded A t 1 ⟨x, hL⟩ := by
    intro x hx
    have hxB' : x ∈ B' := hs ▸ Algebra.subset_adjoin (Or.inr hx)
    have hxL := hsL x hxB'
    obtain ⟨g, hg, h, hh, hx'⟩ := (hB.2.2 x).1 hxL
    by_cases h0 : h = 0
    · have hx0 : x = 0 := by rw [hx', h0, div_zero]
      refine ⟨1, one_pos, le_rfl, fun hL => ?_⟩
      have e0 : (⟨x, hL⟩ : L) = 0 := by ext; simp [hx0]
      rw [e0]; exact coeffBounded_zero A 1
    · have hgL := IsAffineModel.le_toSubalgebra hB hg
      have hhL := IsAffineModel.le_toSubalgebra hB hh
      refine ⟨‖h‖₊ ^ 2, pow_pos (nnnorm_pos.mpr h0) 2, pow_le_one₀ zero_le (nnnorm_le_one_of_mem_axisRing A (hBS h hh)),
        fun hL => ?_⟩
      refine coeffBounded_of_mul_eq_of_mem_axisRing A (n := ⟨g, hgL⟩) (d := ⟨h, hhL⟩) (hBS g hg) (hBS h hh) h0 ?_ (hB'.2.1 x hxB')
      ext; simp [hx', h0]
  obtain ⟨t, ht0, ht1, ht⟩ := exists_common_radius s (fun t x => ∀ hL : x ∈ L, CoeffBounded A t 1 ⟨x, hL⟩)
    (fun t t' x h hP hL => coeffBounded_mono A (hP hL) h) step1
  have hk1 := nnnorm_algebraMap_le_one hk
  have step2 : ∀ x ∈ B', ∀ hL : x ∈ L, CoeffBounded A t 1 ⟨x, hL⟩ := by
    intro x hx
    rw [← hs] at hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · exact fun hL => coeffBounded_mono A (coeffBounded_of_mem_axisRing A (f := ⟨x, hL⟩) (hκ x hx)) ht1
      · exact ht x hx
    | algebraMap c =>
      intro hL
      have hc : (⟨algebraMap k Ω c, hL⟩ : L) = algebraMap k L c := by ext; simp
      rw [hc]; exact coeffBounded_algebraMap A t c (hk1 c)
    | add x y hx hy ihx ihy =>
      intro hL
      have hxL := hsL x (hs ▸ hx)
      have hyL := hsL y (hs ▸ hy)
      have hsum : (⟨x + y, hL⟩ : L) = ⟨x, hxL⟩ + ⟨y, hyL⟩ := by ext; simp
      rw [hsum]; exact coeffBounded_add A (ihx hxL) (ihy hyL)
    | mul x y hx hy ihx ihy =>
      intro hL
      have hxL := hsL x (hs ▸ hx)
      have hyL := hsL y (hs ▸ hy)
      have hprod : (⟨x * y, hL⟩ : L) = ⟨x, hxL⟩ * ⟨y, hyL⟩ := by ext; simp
      rw [hprod]; simpa using coeffBounded_mul A (ihx hxL) (ihy hyL)
  refine ⟨t, ht0, ht1, fun f hf => ?_⟩
  obtain ⟨g, hg, h, hh, hh1, hfe⟩ := hf
  rw [normValuation_apply] at hh1
  have hgL := hsL g hg
  have hhL := hsL h hh
  have hinv := coeffBounded_inv A (step2 h hh hhL) (by simpa using hh1) (hk1 1)
  have hfeq : f = ⟨g, hgL⟩ * (⟨h, hhL⟩ : L)⁻¹ := by ext; simp [hfe, div_eq_mul_inv]
  rw [hfeq]; simpa using coeffBounded_mul A (step2 g hg hgL) hinv

end BoundedCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
