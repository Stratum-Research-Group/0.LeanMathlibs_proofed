import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.KummerExtensions.MinimalPolynomial
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.KummerExtensions.Tame
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.KummerExtension
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.HenselizationClosure

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

theorem coeffs_integral_iff {K : IntermediateField k Ω} (f : K[X]) :
    HasIntegralCoeffs w f ↔ ∃ F : (IsAdmissibleExtension w K)[X], F.map (IsAdmissibleExtension w K).subtype = f := by
  constructor
  · intro h
    exact (mem_lifts f).1 ((lifts_iff_coeff_lifts f).2 fun i => ⟨⟨f.coeff i, h i⟩, rfl⟩)
  · rintro ⟨F, rfl⟩ i
    rw [coeff_map]
    exact (F.coeff i).2

theorem estimate_direct : directLimit (k := k) w := by
  intro n K b h c h' c' ⟨hh, hc, hc0, hle⟩ ⟨hh', hc', hc0', hle'⟩ hcc
  have hwc : 0 < w c := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hc0)
  have he : w ((h' - h) / c) ≤ 1 := by
    rw [map_div₀]
    refine div_le_one_of_le₀ ?_ zero_le
    have e : h' - h = (b - h) - (b - h') := by ring
    rw [e]
    exact (w.map_sub _ _).trans (max_le hle (hle'.trans hcc))
  have hd : w (c' / c) ≤ 1 := by
    rw [map_div₀]
    exact div_le_one_of_le₀ hcc zero_le
  have hz : (b - h) / c = (h' - h) / c + c' / c * ((b - h') / c') := by
    field_simp
    ring
  have heK : (h' - h) / c ∈ K := K.div_mem (K.sub_mem hh' hh) hc
  have hdK : c' / c ∈ K := K.div_mem hc' hc
  refine ⟨⟨_, heK, _, hdK, he, hd, hz⟩, ?_⟩
  rintro y ⟨f, hf, hdeg, rfl⟩
  obtain ⟨F, rfl⟩ := (coeffs_integral_iff w f).1 hf
  refine ⟨(F.map (IsAdmissibleExtension w K).subtype).comp (C (⟨c' / c, hdK⟩ : K) * X + C (⟨(h' - h) / c, heK⟩ : K)), ?_, ?_, ?_⟩
  · refine (coeffs_integral_iff w _).2 ⟨F.comp (C (⟨⟨c' / c, hdK⟩, hd⟩ : IsAdmissibleExtension w K) * X + C (⟨⟨(h' - h) / c, heK⟩, he⟩ : IsAdmissibleExtension w K)), ?_⟩
    rw [Polynomial.map_comp]
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C, map_X]
    rfl
  · refine lt_of_le_of_lt (natDegree_comp_le.trans ?_) hdeg
    exact (Nat.mul_le_mul_left _ natDegree_linear_le).trans (by rw [mul_one])
  · rw [aeval_comp]
    simp only [map_add, map_mul, aeval_C, aeval_X]
    change aeval (c' / c * ((b - h') / c') + (h' - h) / c) _ = _
    rw [hz, add_comm]

theorem mem_extension {K : IntermediateField k Ω} {b : Ω} (hb : IsIntegral K b) {y : Ω} (hy : y ∈ extension K b) :
    ∃ F : K[X], F.natDegree < (minpoly K b).natDegree ∧ aeval b F = y := by
  have h1 : y ∈ K⟮b⟯ := by
    have : y ∈ restrictScalars k (K⟮b⟯) := by
      rw [restrictScalars_adjoin_eq_sup]
      exact hy
    exact this
  have h2 : y ∈ K⟮b⟯.toSubalgebra := h1
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic hb.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at h2
  obtain ⟨F, rfl⟩ := h2
  refine ⟨F %ₘ minpoly K b, natDegree_modByMonic_lt F (minpoly.monic hb) (minpoly.ne_one K b), ?_⟩
  exact aeval_modByMonic_eq_self_of_root (minpoly.aeval K b)

end

variable {k : Type u} [Field k] [CharZero k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0)

theorem estimate_of_element {p : ℕ} (hp : p.Prime) (hG : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω))) (hp1 : w (p : Ω) < 1) : generator (k := k) w p := by
  have : IsAlgClosed k := hG.1
  intro n K b hb y hy hy1
  have hn := hb.prime
  have hbK : b ∉ K := not_mem_of_dist w hb.dist
  have hb0 : b ≠ 0 := fun h0 => hbK (h0 ▸ K.zero_mem)
  obtain ⟨F, hdeg, rfl⟩ := mem_extension (isIntegral_root K hn.pos hb.pow) hy
  rw [minpoly_root_eq K hn hbK hb.pow, natDegree_X_pow_sub_C] at hdeg
  obtain ⟨h, hh, G, hGdeg, hGy, hGle⟩ : ∃ h ∈ K, ∃ G : K[X], G.natDegree < n ∧ aeval (b - h) G = aeval b F ∧
      ∀ i, w (G.coeff i : Ω) * w (b - h) ^ i ≤ w (aeval b F) := by
    by_cases hnp : n = p
    · subst hnp
      exact wild_bound w hn hp1 K hb.pow hb.dist F hdeg
    · refine ⟨0, K.zero_mem, F, hdeg, by rw [sub_zero], fun i => ?_⟩
      rw [sub_zero]
      refine tame_bound w K hb0 (fun j hj0 hjn c hc hcj => ?_) F hdeg i
      obtain ⟨c', hc', hcb⟩ := exists_bezout w K hn hj0 hjn ((Valuation.ne_zero_iff w).2 hb0) hb.pow hc
        (map_pow w b n).symm hcj.symm
      exact hb.tame hnp c' hc' hcb
  have hr : 0 < w (b - h) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 fun h0 => hbK (by
    rw [sub_eq_zero.1 h0]
    exact hh))
  obtain ⟨c, hc, hc0, hrc, hcle⟩ := tail_bound w hG K hn hr (K.sub_mem (pow_mem hh n) hb.pow)
    (norm_eq w hn hb.pow hb.dist hh) G hGdeg fun i => (hGle i).trans hy1
  refine ⟨h, c, ⟨hh, hc, hc0, hrc⟩, ?_⟩
  rw [← hGy]
  exact mem_adjoin_of w K hc hc0 G hGdeg hcle

omit [CharZero k] [IsAlgClosed Ω] in
theorem estimate_of_finite {p : ℕ} (hEl : generator (k := k) w p) : degree (k := k) w p := by
  classical
  intro n K b hb s hs h₀ c₀ hP₀
  have key : ∃ h c, IsKummerPair w K b h c ∧ w c ≤ w c₀ ∧ ∀ y ∈ s, IsInAdjoinRoot w K n ((b - h) / c) y := by
    induction s using Finset.induction_on with
    | empty => exact ⟨h₀, c₀, hP₀, le_rfl, fun _ h => absurd h (Finset.notMem_empty _)⟩
    | insert a s _ ih =>
      obtain ⟨h1, c1, hP1, hc1, H1⟩ := ih fun y hy => hs y (Finset.mem_insert_of_mem hy)
      obtain ⟨ha1, ha2⟩ := hs a (Finset.mem_insert_self a s)
      obtain ⟨h2, c2, hP2, H2⟩ := hEl n K b hb a ha1 ha2
      rcases le_total (w c1) (w c2) with hle | hle
      · refine ⟨h1, c1, hP1, hc1, fun y hy => ?_⟩
        rcases Finset.mem_insert.1 hy with rfl | hy
        · exact (estimate_direct w n K b h2 c2 h1 c1 hP2 hP1 hle).2 _ H2
        · exact H1 y hy
      · refine ⟨h2, c2, hP2, hle.trans hc1, fun y hy => ?_⟩
        rcases Finset.mem_insert.1 hy with rfl | hy
        · exact H2
        · exact (estimate_direct w n K b h1 c1 h2 c2 hP1 hP2 hle).2 _ (H1 y hy)
  obtain ⟨h, c, hP, hc, H⟩ := key
  refine ⟨h, c, hP, hc, fun hb1 hc1 => ?_, H⟩
  have e : h = b - (b - h) := by ring
  rw [e]
  exact (w.map_sub _ _).trans (max_le hb1 (hP.2.2.2.trans (hc.trans hc1)))

omit [CharZero k] [IsAlgClosed Ω] in
theorem estimate_of_simple {p : ℕ} (hMin : minimalPolynomial (k := k) w p) (hFin : degree (k := k) w p) : simpleGenerator (k := k) w p := by
  intro n K b hb
  refine ⟨le_sup_left, fun s hs => ?_⟩
  obtain ⟨c₀, hc₀, hc₀0, hbc⟩ : ∃ c₀ ∈ K, c₀ ≠ 0 ∧ w b ≤ w c₀ := by
    rcases le_total (w b) 1 with h1 | h1
    · exact ⟨1, K.one_mem, one_ne_zero, by rw [map_one]; exact h1⟩
    · refine ⟨b ^ n, hb.pow, fun h0 => ?_, by rw [map_pow]; exact le_self_pow₀ h1 hb.prime.ne_zero⟩
      rw [eq_zero_of_pow_eq_zero h0, map_zero] at h1
      exact absurd h1 (not_le.2 zero_lt_one)
  obtain ⟨h, c, hP, -, -, H⟩ := hFin n K b hb s hs 0 c₀ ⟨K.zero_mem, hc₀, hc₀0, by rw [sub_zero]; exact hbc⟩
  obtain ⟨hmin, hint, hmon, -, -, -⟩ := hMin n K b hb h c hP
  have hbE : b ∈ extension K b := (le_sup_right : k⟮b⟯ ≤ extension K b) (mem_adjoin_simple_self k b)
  have hKE : K ≤ extension K b := le_sup_left
  refine ⟨(b - h) / c, (extension K b).div_mem ((extension K b).sub_mem hbE (hKE hP.1)) (hKE hP.2.1), ?_,
    by rw [hmin]; exact hint, fun x hx => ?_⟩
  · by_contra hni
    rw [minpoly.eq_zero hni] at hmin
    exact hmon.ne_zero hmin.symm
  · obtain ⟨f, hf, -, hfx⟩ := H x hx
    refine ⟨f, 1, hf, fun i => ?_, by simp, by simp [hfx]⟩
    rw [coeff_one]
    split_ifs <;> simp

theorem estimate_forall : allRoots.{u} := by
  intro p _ k _ _ Ω _ _ _ w hG hp1
  have : IsAlgClosed k := hG.1
  have hEl := estimate_of_element (k := k) w (Fact.out : p.Prime) hG hp1
  have hFin := estimate_of_finite w hEl
  exact ⟨estimate_of_minimal w p, estimate_direct w, hEl, hFin, estimate_of_simple w (estimate_of_minimal w p) hFin⟩

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.KummerExtension
