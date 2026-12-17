import Desingularization.SemistableReduction.EquivariantFamilies.TranslatedPointUniformBound
open Polynomial Filter Topology Set
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.EquivariantActions.TranslatedPoint
open Desingularization.SemistableReduction.LocalMonomialization

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} [IsAlgClosed Ω]

def ShiftMovesLessThanNormOnDisc (C : MonomialChart (FormalFlows.normValuation Ω) K) (hS : Charts.ExistsUniquePointOfCoordinates k Ω (FormalFlows.normValuation Ω)) (j : Fin C.c) (s : ℝ) : Prop :=
  ∀ b : Ω, ‖b‖ ≤ s → ∀ g : C.R, (g : Ω) ≠ 0 → ‖translatedPoint C hS j b g - g‖ < ‖(g : Ω)‖

variable {C : MonomialChart (FormalFlows.normValuation Ω) K} {j : Fin C.c} {θ : Ω} {G : Polynomial (MvPolynomial C.CoordinateIndex k)}

theorem ShiftMovesLessThanNormOnDisc.mono {hS : Charts.ExistsUniquePointOfCoordinates k Ω (FormalFlows.normValuation Ω)} {s s' : ℝ} (h : ShiftMovesLessThanNormOnDisc C hS j s') (hs : s ≤ s') :
    ShiftMovesLessThanNormOnDisc C hS j s := fun b hb => h b (hb.trans hs)

theorem shiftMovesLessThanNormOnDisc_infLogJacobianValuation_sq_div_two (hS : Charts.ExistsUniquePointOfCoordinates k Ω (FormalFlows.normValuation Ω)) (hCor : Charts.ExistsLiftOfNearPoint k Ω (FormalFlows.normValuation Ω))
    (hLocalMonomialization : HasLocalMonomialization (FormalFlows.normValuation Ω) K) (heps0 : 0 < (C.infLogJacobianValuation : ℝ)) (heps1 : (C.infLogJacobianValuation : ℝ) ≤ 1) :
    ShiftMovesLessThanNormOnDisc C hS j ((C.infLogJacobianValuation : ℝ) ^ 2 / 2) := by
  set s₀ : ℝ := (C.infLogJacobianValuation : ℝ) ^ 2 / 2 with hs₀
  have hs₀0 : 0 ≤ s₀ := by positivity
  have hs₀e : s₀ < C.infLogJacobianValuation := by nlinarith
  have hs₀1 : s₀ < 1 := lt_of_lt_of_le hs₀e heps1
  intro b hb g hg
  have hb1 : ‖b‖ < 1 := hb.trans_lt hs₀1
  have hK : C.R ≤ K.toSubalgebra := fun f hf => mem_of_mem_localRing C hf
  set δ : ℝ≥0 := ⟨s₀, hs₀0⟩
  have hNear : Charts.IsNear (FormalFlows.normValuation Ω) C (K.val.comp (Subalgebra.inclusion hK)) (translatedPoint C hS j b) δ := by
    refine ⟨fun f => normValuation_lt_one_iff.2 (norm_translatedPoint_sub_lt_one hb1 f), fun i f n hf hn => ?_⟩
    rw [← NNReal.coe_le_coe, NNReal.coe_mul]
    change ‖translatedPoint C hS j b f - (f : Ω)‖ ≤ s₀ * ‖(n : Ω)‖
    rw [(isTranslatedPoint_translatedPoint hb1).1 i f hf, hf, hn, translatedCoordinates, add_sub_cancel_left]
    split_ifs with hi
    · subst hi
      change ‖b‖ ≤ s₀ * ‖(1 : Ω)‖
      rw [norm_one, mul_one]; exact hb
    · rw [norm_zero]; exact mul_nonneg hs₀0 (norm_nonneg _)
  obtain ⟨Q', hQ'1, hQ'2⟩ := hCor K hLocalMonomialization C hK Ω (FormalFlows.normValuation Ω) K.val (translatedPoint C hS j b) δ (fun f => rfl) hNear
    (by rw [← NNReal.coe_lt_coe, NNReal.coe_pow]; change s₀ < _; nlinarith)
  have := NNReal.coe_le_coe.2 (hQ'2 ⟨g, hK g.2⟩)
  push_cast at this
  change ‖Q' ⟨g, hK g.2⟩ - g‖ * C.infLogJacobianValuation ≤ s₀ * ‖(g : Ω)‖ at this
  rw [hQ'1 g] at this
  have hgp : 0 < ‖(g : Ω)‖ := norm_pos_iff.2 hg
  by_contra h; push Not at h
  nlinarith

theorem lt_norm_parameters_of_shiftMovesLessThanNormOnDisc (hS : Charts.ExistsUniquePointOfCoordinates k Ω (FormalFlows.normValuation Ω)) (hy0 : C.y j ≠ 0) {s : ℝ}
    (h : ShiftMovesLessThanNormOnDisc C hS j s) : s < ‖C.y j‖ := by
  by_contra hle; push Not at hle
  have hy1 : ‖C.y j‖ < 1 := normValuation_lt_one_iff.1 (C.y_mem j).2
  have hb : ‖-C.y j‖ < 1 := by rwa [norm_neg]
  have := h (-C.y j) (by rw [norm_neg]; exact hle) ⟨C.y j, (C.y_mem j).1⟩ hy0
  have e := translatedPoint_coordinates (hS := hS) (j := j) hb (Sum.inr (Sum.inl j))
  have e2 : (⟨C.y j, (C.y_mem j).1⟩ : C.R) = ⟨C.coordinates (Sum.inr (Sum.inl j)), coordinates_mem_localRing C _⟩ := rfl
  rw [e2, e, translatedCoordinates, if_pos rfl] at this
  change ‖C.y j + -C.y j - C.y j‖ < ‖C.y j‖ at this
  rw [add_neg_cancel, zero_sub, norm_neg] at this
  exact lt_irrefl _ this

end

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} [IsAlgClosed Ω]
  {C : MonomialChart (FormalFlows.normValuation Ω) K} {j : Fin C.c} {θ : Ω} {G : Polynomial (MvPolynomial C.CoordinateIndex k)}

theorem exists_shiftMovesLessThanNormOnDisc_not_close_at_gaussPoint (hS : Charts.ExistsUniquePointOfCoordinates k Ω (FormalFlows.normValuation Ω)) (htriv : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1)
    (hstd : C.IsStandardEtale θ G) (hy0 : C.y j ≠ 0) (hEF : Charts.ExpNegEpsMonotoneTendstoOne k Ω (FormalFlows.normValuation Ω))
    (hCor : Charts.ExistsLiftOfNearPoint k Ω (FormalFlows.normValuation Ω)) (hSTD : Charts.ChartHasMonicStandardPresentation k Ω (FormalFlows.normValuation Ω))
    (hLocalMonomialization : HasLocalMonomialization (FormalFlows.normValuation Ω) K) (hFull : IsFullValuation (FormalFlows.normValuation Ω) K)
    (hgauss : ∀ s : ℝ, 0 < s → s < 1 → ∃ u, IsGaussPoint K u s)
    (hV : ∀ f : Ω, f ∈ K → f ≠ 0 → ∃ m : ℕ, 1 ≤ m ∧ ∃ a : Fin C.r → ℤ,
      ‖f ^ m * ∏ i, C.x i ^ a i‖ = 1)
    (hRs : ∀ e : Ω, e ∈ K → ‖e‖ = 1 → ∃ H : Polynomial (MvPolynomial (Fin C.s) k),
      1 ≤ H.natDegree ∧ ‖MvPolynomial.aeval C.W H.leadingCoeff‖ = 1 ∧
      ‖(H.map (MvPolynomial.aeval C.W).toRingHom).eval e‖ < 1) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ShiftMovesLessThanNormOnDisc C hS j r ∧ ∀ u, IsGaussPoint K u r → ∀ θ₀ : ℝ, θ₀ < 1 →
      ¬ ∀ n : C.R, ‖translatedPoint C hS j u n - n‖ ≤ θ₀ * ‖(n : Ω)‖ := by
  obtain ⟨heps1, -, heps0, -⟩ := hEF K hLocalMonomialization C
  have heps0' : 0 < (C.infLogJacobianValuation : ℝ) := by exact_mod_cast heps0 hFull
  have heps1' : (C.infLogJacobianValuation : ℝ) ≤ 1 := by exact_mod_cast heps1
  set s₀ : ℝ := (C.infLogJacobianValuation : ℝ) ^ 2 / 2
  have hs₀ : 0 < s₀ := by positivity
  have hg₀ : ShiftMovesLessThanNormOnDisc C hS j s₀ := shiftMovesLessThanNormOnDisc_infLogJacobianValuation_sq_div_two hS hCor hLocalMonomialization heps0' heps1'
  set S : Set ℝ := {s | 0 ≤ s ∧ ShiftMovesLessThanNormOnDisc C hS j s}
  have hbdd : BddAbove S := ⟨‖C.y j‖, fun s hs => (lt_norm_parameters_of_shiftMovesLessThanNormOnDisc hS hy0 hs.2).le⟩
  have hne : s₀ ∈ S := ⟨hs₀.le, hg₀⟩
  set r := sSup S with hrdef
  have hr0 : s₀ ≤ r := le_csSup hbdd hne
  have hrpos : 0 < r := lt_of_lt_of_le hs₀ hr0
  have hry : r ≤ ‖C.y j‖ := csSup_le ⟨s₀, hne⟩ fun s hs => (lt_norm_parameters_of_shiftMovesLessThanNormOnDisc hS hy0 hs.2).le
  have hr1 : r < 1 := lt_of_le_of_lt hry (normValuation_lt_one_iff.1 (C.y_mem j).2)
  have hbelow : ∀ s, 0 < s → s < r → ShiftMovesLessThanNormOnDisc C hS j s := fun s _ hs => by
    obtain ⟨s', hs', hss'⟩ := exists_lt_of_lt_csSup ⟨s₀, hne⟩ hs
    exact hs'.2.mono hss'.le
  have hgauss' : ∀ s, 0 < s → s < r → ∃ u, IsGaussPoint K u s := fun s hs hsr => hgauss s hs (hsr.trans hr1)
  obtain ⟨u, hu⟩ := hgauss r hrpos hr1
  have hle : ∀ g : C.R, ‖translatedPoint C hS j u g - g‖ ≤ ‖(g : Ω)‖ := fun g =>
    norm_translatedPoint_sub_le_of_forall_lt_radius hS htriv hstd hrpos hr1 hgauss' g (norm_nonneg _) (fun s hs0 hsr b hb => by
      by_cases hg : (g : Ω) = 0
      · have : g = 0 := Subtype.ext hg
        rw [this]; simp
      · exact (hbelow s hs0 hsr b hb g hg).le) hu.1.le
  have hgood : ShiftMovesLessThanNormOnDisc C hS j r := fun b hb g hg =>
    (norm_translatedPoint_sub_le_of_isGaussPoint hS htriv hstd hrpos.le hr1 hu g hb).trans_lt
      (norm_translatedPoint_sub_lt_of_norm_sub_le hS htriv hstd hV hRs hrpos hr1 hu hle g hg)
  refine ⟨r, hrpos, hr1, hgood, fun u' hu' θ₀ hθ₀ hnear => ?_⟩
  obtain ⟨s₁, hs₁, hs₁1, hg₁⟩ := exists_gt_forall_norm_translatedPoint_sub_lt hS htriv hstd hEF hCor hSTD hLocalMonomialization hFull hgauss
    hrpos.le hr1 hu' hθ₀ hnear
  have : s₁ ≤ r := le_csSup hbdd ⟨hrpos.le.trans hs₁.le, hg₁⟩
  linarith

end
end Desingularization.SemistableReduction.EquivariantActions.TranslatedPoint
