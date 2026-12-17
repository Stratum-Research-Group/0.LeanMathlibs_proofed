import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CommonRadius
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace BoundedCoefficients
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

theorem exists_coeffBounded_gt_radius (A : FormalFlow L) (f : L) (hth1 : A.radius < 1) (hnt : ¬ A.IsTightAt A.radius) :
    ∃ t₁, A.radius < t₁ ∧ CoeffBounded A t₁ ‖(f : Ω)‖₊ f := by
  obtain ⟨B, hB, hS⟩ := A.Sg_aff
  have hBS : ∀ x ∈ B, x ∈ A.Sg := fun x hx => by
    have : x ∈ localizationAtCenter (normValuation Ω) B := mem_localizationAtCenter_of_mem hx
    rw [← hS] at this; exact this
  obtain ⟨g, hg, d, hd, hfe⟩ := (hB.2.2 f).1 f.2
  have h0 : ∀ t, CoeffBounded A t ‖((0 : L) : Ω)‖₊ 0 := fun t e => by simp [coeff_apply_zero]
  by_cases hz : g = 0 ∨ d = 0
  · have : f = 0 := by ext; rcases hz with hz | hz <;> simp [hfe, hz]
    subst this
    exact ⟨1, hth1, h0 1⟩
  · push Not at hz
    have hgL := IsAffineModel.le_restrictScalars hB hg
    have hdL := IsAffineModel.le_restrictScalars hB hd
    obtain ⟨t₁, h1, hb1⟩ := exists_coeffBounded_gt_radius_of_mem_axisRing A (n := ⟨g, hgL⟩) (hBS g hg) hz.1 hth1 hnt
    obtain ⟨t₂, h2, hb2⟩ := exists_coeffBounded_gt_radius_of_mem_axisRing A (n := ⟨d, hdL⟩) (hBS d hd) hz.2 hth1 hnt
    refine ⟨min t₁ t₂, lt_min h1 h2, ?_⟩
    refine coeffBounded_quotient_of_coeffBounded A (d := ⟨d, hdL⟩) (n := ⟨g, hgL⟩) ?_ hz.2 (coeffBounded_mono A hb2 (min_le_right _ _))
      (coeffBounded_mono A hb1 (min_le_left _ _))
    ext; simp [hfe, hz.2]

variable [CompleteSpace Ω]

theorem isTightAt_radius_or_radius_eq_radiusBound [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω] (A : FormalFlow L) (hBig : IsLargeExtension k Ω) (hDiv : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial k Ω (normValuation Ω))
    (hE1 : ∀ B, IsAffineModel (normValuation Ω) L B → ∃ C : ValuationChart (normValuation Ω) L, C.HasMonomialDenominatorsOver B ∧ C.expNegEps = 1)
    (hE : HasMonomialLocalUniformization (normValuation Ω) L) : A.IsTightAt A.radius ∨ A.radius = A.cap := by
  classical
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hnt, hcap⟩ := hcon
  have hthc : A.radius < A.cap := lt_of_le_of_ne (radius_le_radiusBound A) hcap
  have hth1 : A.radius < 1 := hthc.trans A.cap_lt
  have hths : A.radius = sSup (invariantRadiusSet A) := by
    unfold FormalFlow.radius at hcap ⊢
    rcases min_choice A.cap (sSup (invariantRadiusSet A)) with h | h
    · exact absurd h hcap
    · exact h
  have hw : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.IsGround k Ω (normValuation Ω) := hBig.ground
  obtain ⟨B, hB, -⟩ := A.Sg_aff
  obtain ⟨C, hCB, heps⟩ := hE1 B hB
  have hBR : B ≤ C.R := hCB.1
  obtain ⟨B'', hB'', hR⟩ := C.aff
  have hK : C.R ≤ L.toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) := by
    intro x hx
    have : x ∈ localizationAtCenter (normValuation Ω) B'' := by rw [← hR]; exact hx
    obtain ⟨g, hg, h, hh, -, rfl⟩ := this
    exact (IntermediateField.div_mem L (IsAffineModel.le_restrictScalars hB'' hg : g ∈ L) (IsAffineModel.le_restrictScalars hB'' hh : h ∈ L) : g / h ∈ L)
  obtain ⟨s, hs⟩ := hB''.1
  have hxR : ∀ j, C.x j ∈ L := fun j => hK (C.x_mem j).1
  let G : Finset Ω := s ∪ Finset.univ.image C.x
  have hGL : ∀ x ∈ G, x ∈ L := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact IsAffineModel.le_restrictScalars hB'' (hs ▸ Algebra.subset_adjoin hx)
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx; exact hxR j
  obtain ⟨t₁, ht1, hG⟩ := exists_common_radius_gt_of_forall G (fun t x => ∀ hL : x ∈ L, CoeffBounded A t ‖x‖₊ ⟨x, hL⟩)
    (fun t t' x h hP hL => coeffBounded_mono A (hP hL) h) A.radius 1 hth1
    (fun x hx => by
      obtain ⟨t, h1, h2⟩ := exists_coeffBounded_gt_radius A ⟨x, hGL x hx⟩ hth1 hnt
      exact ⟨t, h1, fun hL => h2⟩)
  have hgen : ∀ x ∈ s, ∀ hL : x ∈ L, CoeffBounded A t₁ 1 ⟨x, hL⟩ := by
    intro x hx hL e
    have hx1 : ‖x‖₊ ≤ 1 := hB''.2.1 x (hs ▸ Algebra.subset_adjoin hx)
    exact (hG x (Finset.mem_union_left _ hx) hL e).trans hx1
  have hRB0 := coeffBounded_of_mem_localizationAtCenter_of_adjoin A hB'' s hs hgen
  have hRB : ∀ f : C.R, CoeffBounded A t₁ 1 ⟨f, hK f.2⟩ := fun f => hRB0 _ (by rw [← hR]; exact f.2)
  obtain ⟨t, htl, htr0⟩ := exists_between (lt_min ht1 hth1)
  have htr : t < t₁ := htr0.trans_le (min_le_left _ _)
  have hle1 : t ≤ 1 := (htr0.trans_le (min_le_right _ _)).le
  have ht1pos : 0 < t₁ := lt_of_le_of_lt zero_le ht1
  set r : ℝ≥0 := t / t₁ with hr_def
  have hr1 : r < 1 := (div_lt_one ht1pos).mpr htr
  have htr' : t₁ * r = t := by rw [hr_def, mul_div_cancel₀ _ ht1pos.ne']
  have htpos : 0 < t := lt_of_le_of_lt zero_le htl
  have := IsAffineModel.essFiniteType hB
  obtain ⟨b, hb⟩ := hBig.gauss L (trdeg_lt_aleph0 k L) 1 (fun _ => t) (fun _ => htpos)
  have hbn : ‖b 0‖₊ = t₁ * r := by rw [htr']; exact hb.1 0
  let Q := evalAlgHom A C.R hK t₁ r (b 0) hbn.le hr1 hRB
  have hQ : ∀ f : C.R, ‖Q f - (f : Ω)‖₊ ≤ r := fun f => by
    show ‖evalSeries A (b 0) ⟨f, hK f.2⟩ - (f : Ω)‖₊ ≤ r
    simpa using nnnorm_evalSeries_sub_le A (hRB f) hbn.le hr1
  have hNear : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.IsNear (normValuation Ω) C ((L.toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))).val.comp (Subalgebra.inclusion hK)) Q r := by
    refine ⟨fun f => ?_, fun i f n hf hn => ?_⟩
    · show ‖Q f - (f : Ω)‖₊ < 1
      exact (hQ f).trans_lt hr1
    · show ‖Q f - (f : Ω)‖₊ ≤ r * ‖(n : Ω)‖₊
      rcases i with j | j
      · have hfx : (f : Ω) = C.x j := hf
        have hnx : (n : Ω) = C.x j := hn
        have hbd := hG (C.x j) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))) (hxR j)
        have hfe : (⟨f, hK f.2⟩ : L) = ⟨C.x j, hxR j⟩ := Subtype.ext hfx
        show ‖evalSeries A (b 0) ⟨f, hK f.2⟩ - (f : Ω)‖₊ ≤ r * ‖(n : Ω)‖₊
        rw [hfe, hnx, hfx]
        have := nnnorm_evalSeries_sub_le A hbd hbn.le hr1
        simpa [mul_comm] using this
      · have hn1 : (n : Ω) = 1 := hn
        rw [hn1, nnnorm_one, mul_one]
        exact hQ f
  obtain ⟨Q', hQ'1, hQ'2⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.nearPointExtendsToField_of_isGround hw hDiv L hE C Ω (normValuation Ω) L.val
    ((L.toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))).val.comp (Subalgebra.inclusion hK)) Q r (fun f => rfl)
    (fun f g hfg => hfg) hNear
    (by rw [heps, one_pow]; exact hr1)
  have hfixB : ∀ n : L, (n : Ω) ∈ B → CoeffBounded A t ‖(n : Ω)‖₊ n := by
    intro n hn
    have hnR : (n : Ω) ∈ C.R := hBR hn
    have hbd : CoeffBounded A t₁ 1 n := by simpa using hRB ⟨n, hnR⟩
    have e1 : Q' n = evalSeries A (b 0) n := by
      have := hQ'1 ⟨n, hnR⟩ n rfl
      simpa [Q, evalAlgHom_apply] using this
    have h2 := hQ'2 n
    rw [e1, heps, mul_one] at h2
    change ‖evalSeries A (b 0) n - (n : Ω)‖₊ ≤ r * ‖(n : Ω)‖₊ at h2
    have h3 : ‖evalSeries A (b 0) n - (n : Ω)‖₊ ≤ ‖(n : Ω)‖₊ :=
      h2.trans (mul_le_of_le_one_left zero_le hr1.le)
    have h4 : ‖evalSeries A (b 0) n‖₊ ≤ ‖(n : Ω)‖₊ := by
      have := IsUltrametricDist.nnnorm_add_le_max (evalSeries A (b 0) n - (n : Ω)) (n : Ω)
      rw [sub_add_cancel] at this
      exact this.trans (max_le h3 le_rfl)
    exact fun e => (nnnorm_coeff_mul_pow_le_evalSeries_of_isGaussTuple A hr1 hb hbn.le hbd e).trans h4
  have hfix : A.IsContractiveOnDisc t := isContractiveOnDisc_of_isAffineModel A hB hfixB
  exact absurd (hths ▸ le_csSup (bddAbove_invariantRadiusSet A) ⟨hle1, hfix⟩) (not_le.mpr htl)

end BoundedCoefficients
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
