import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ComplementCoordinate
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open Polynomial Filter Topology Set
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedPoint
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} [IsAlgClosed Ω]
  {C : ValuationChart (ValuationAtlases.normValuation Ω) K} {j : Fin C.c} {θ : Ω} {G : Polynomial Ω}

theorem apply_eq_of_mem_adjoin_of_forall_mem (Q₁ Q₂ : K →ₐ[k] Ω) {T : Set Ω} (hT : ∀ x ∈ T, ∃ h : x ∈ K, Q₁ ⟨x, h⟩ = Q₂ ⟨x, h⟩) {c : Ω}
    (hc : c ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (ValuationAtlases.normValuation Ω)) T) : ∃ h : c ∈ K, Q₁ ⟨c, h⟩ = Q₂ ⟨c, h⟩ := by
  induction hc using Algebra.adjoin_induction with
  | mem x hx => exact hT x hx
  | algebraMap c =>
    refine ⟨K.algebraMap_mem (c : k), ?_⟩
    have e : (⟨algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (ValuationAtlases.normValuation Ω)) Ω c, K.algebraMap_mem (c : k)⟩ : K) = algebraMap k K c := rfl
    rw [e, AlgHom.commutes, AlgHom.commutes]
  | add x y _ _ ihx ihy =>
    obtain ⟨hx, px⟩ := ihx
    obtain ⟨hy, py⟩ := ihy
    refine ⟨add_mem hx hy, ?_⟩
    have e : (⟨x + y, add_mem hx hy⟩ : K) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [e, map_add, map_add, px, py]
  | mul x y _ _ ihx ihy =>
    obtain ⟨hx, px⟩ := ihx
    obtain ⟨hy, py⟩ := ihy
    refine ⟨mul_mem hx hy, ?_⟩
    have e : (⟨x * y, mul_mem hx hy⟩ : K) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    rw [e, map_mul, map_mul, px, py]

theorem exists_gt_norm_shiftedPoint_sub_lt_norm (hS : ValuationCharts.ExistsUniquePointWithCoordinates k Ω (ValuationAtlases.normValuation Ω))
    (hstd : C.IsStandardEtalePresentation θ G) (hEF : ValuationCharts.ExpNegEpsBoundedMonotoneTendsToOne k Ω (ValuationAtlases.normValuation Ω)) (hCor : ValuationCharts.NearPointExtendsToField k Ω (ValuationAtlases.normValuation Ω))
    (hChartStandardPresentation : ValuationCharts.ChartHasStandardPresentation k Ω (ValuationAtlases.normValuation Ω)) (hMonomialLocalUniformization : HasMonomialLocalUniformization (ValuationAtlases.normValuation Ω) K) (hFull : IsFull (ValuationAtlases.normValuation Ω) K)
    (hgauss : ∀ s : ℝ, 0 < s → s < 1 → ∃ u, IsGaussPointOneVar K u s)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) {u : Ω} (hu : IsGaussPointOneVar K u r)
    {θ₀ : ℝ} (hθ₀ : θ₀ < 1) (hnear : ∀ n : C.R, ‖shiftedPoint C hS j u n - n‖ ≤ θ₀ * ‖(n : Ω)‖) :
    ∃ s₁, r < s₁ ∧ s₁ < 1 ∧ ∀ b : Ω, ‖b‖ ≤ s₁ → ∀ g : C.R, (g : Ω) ≠ 0 →
      ‖shiftedPoint C hS j b g - g‖ < ‖(g : Ω)‖ := by
  set θ' : ℝ := (max θ₀ 0 + 1) / 2 with hθ'
  have hθ'0 : 0 < θ' := by have := le_max_right θ₀ 0; linarith
  have hθ'1 : θ' < 1 := by have := max_lt hθ₀ zero_lt_one; linarith
  have hθ₀' : θ₀ < θ' := by have := le_max_left θ₀ 0; linarith
  obtain ⟨-, -, -, hEF4⟩ := hEF K hMonomialLocalUniformization C
  set θ₂ : ℝ≥0 := ⟨(1 + θ') / 2, by positivity⟩
  obtain ⟨C', hLE, hlt⟩ := hEF4 hFull θ₂ (by
    rw [← NNReal.coe_lt_coe]; change (1 + θ') / 2 < 1; linarith)
  have hlt' : (1 + θ') / 2 < (C'.expNegEps : ℝ) := hlt
  have heps1 : (C'.expNegEps : ℝ) ≤ 1 := by exact_mod_cast (hEF K hMonomialLocalUniformization C').1
  have hθe : θ' < (C'.expNegEps : ℝ) ^ 2 := by nlinarith
  have hθe1 : θ' < (C'.expNegEps : ℝ) := by nlinarith
  have heps0 : 0 < (C'.expNegEps : ℝ) := by linarith
  obtain ⟨-, ϑ, G', hstd'⟩ := hChartStandardPresentation K C'
  set δ : ℝ≥0 := ⟨θ', hθ'0.le⟩
  have hden : ∀ f ∈ C'.R, ∃ n μ : C.R, (μ : Ω) ≠ 0 ∧ f = n / μ := fun f hf => by
    obtain ⟨b, hb, hmono, hfb⟩ := hLE.1.2 f hf
    have hb0 := ne_zero_of_isMonomial C' hmono
    exact ⟨⟨f * b, hfb⟩, ⟨b, hb⟩, hb0, by simp [hb0]⟩
  set y : Option (Option C'.CoordinateIndex) → Ω := fun o => Option.elim o C'.x0 fun o' => Option.elim o' ϑ C'.coord with hy
  have hyR : ∀ o, y o ∈ C'.R := fun o => by
    rcases o with _ | _ | i
    · exact C'.x0_mem.1
    · exact mem_ring_of_isStandardEtalePresentation hstd'
    · exact coord_mem_ring C' i
  choose nn μμ hμ0 hnμ using fun o => hden (y o) (hyR o)
  have hev : ∀ᶠ s in 𝓝 r, ((∀ o, ∀ b : Ω, ‖b‖ ≤ s → ‖shiftedPoint C hS j b (nn o) - nn o‖ ≤ θ' * ‖(nn o : Ω)‖) ∧
      (∀ o, ∀ b : Ω, ‖b‖ ≤ s → ‖shiftedPoint C hS j b (μμ o) - μμ o‖ ≤ θ' * ‖(μμ o : Ω)‖)) ∧ s < 1 :=
    ((eventually_all.2 fun o => eventually_norm_shiftedPoint_sub_le_mul_norm hS hstd hr0 hr hu hθ₀' (nn o) (hnear _)).and
      (eventually_all.2 fun o => eventually_norm_shiftedPoint_sub_le_mul_norm hS hstd hr0 hr hu hθ₀' (μμ o) (hnear _))).and
      (eventually_lt_nhds hr)
  obtain ⟨s₁, ⟨⟨h1, h2⟩, h3⟩, hs₁⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Ioi r ∈ 𝓝[>] r)).exists
  refine ⟨s₁, hs₁, h3, fun b hb g hg => ?_⟩
  have hs₁0 : 0 < s₁ := lt_of_le_of_lt hr0 hs₁
  obtain ⟨u₁, hu₁⟩ := hgauss s₁ hs₁0 h3
  refine (norm_shiftedPoint_sub_le_of_isGaussPointOneVar hS hstd hs₁0.le h3 hu₁ g hb).trans_lt ?_
  set Q₁ := shiftedPoint C hS j u₁ with hQ₁
  have hlow : ∀ x : C.R, ‖(x : Ω)‖ ≤ ‖Q₁ x‖ := fun x => norm_le_norm_shiftedPoint_of_isGaussPointOneVar hS hstd hs₁0.le h3 hu₁ x
  have hinj : Function.Injective Q₁ := (injective_iff_map_eq_zero Q₁).2 fun x hx => by
    have := hlow x; rw [hx, norm_zero] at this
    exact Subtype.ext (norm_le_zero_iff.1 this)
  obtain ⟨Q₁', hQ₁'⟩ := exists_algHom_extend_of_injective C Q₁ hinj
  have hu₁s : ‖u₁‖ ≤ s₁ := hu₁.1.le
  have hyK : ∀ o, y o ∈ K := fun o => mem_field_of_mem_ring C' (hyR o)
  have hQy : ∀ o, Q₁' ⟨y o, hyK o⟩ = Q₁ (nn o) / Q₁ (μμ o) := fun o => by
    have hμ' : Q₁ (μμ o) ≠ 0 := fun h => hμ0 o (by
      have := hlow (μμ o); rw [h, norm_zero] at this; exact norm_le_zero_iff.1 this)
    have e : (⟨y o, hyK o⟩ : K) * ⟨μμ o, mem_field_of_mem_ring C (μμ o).2⟩ = ⟨nn o, mem_field_of_mem_ring C (nn o).2⟩ :=
      Subtype.ext (by change y o * μμ o = nn o; rw [hnμ o, div_mul_cancel₀ _ (hμ0 o)])
    have := congrArg Q₁' e
    rw [map_mul, hQ₁', hQ₁'] at this
    rw [← this, mul_div_cancel_right₀ _ hμ']
  have hyc : ∀ o, ‖Q₁' ⟨y o, hyK o⟩ - y o‖ ≤ θ' * ‖y o‖ := fun o => by
    rw [hQy o, hnμ o]
    exact norm_div_sub_div_le_mul hθ'0.le hθ'1 (hμ0 o) (h1 o u₁ hu₁s) (h2 o u₁ hu₁s)
  set T' : C'.CoordinateIndex → Ω := fun i => Q₁' ⟨C'.coord i, mem_field_of_mem_ring C' (coord_mem_ring C' i)⟩ with hT'
  have hTc : ∀ i, ‖T' i - C'.coord i‖ ≤ θ' * ‖C'.coord i‖ := fun i => hyc (some (some i))
  have hTc' : ∀ i, ‖T' i - C'.coord i‖ ≤ θ' := fun i =>
    (hTc i).trans (mul_le_of_le_one_right hθ'0.le (norm_coord_le_one C' i))
  have hT1 : ∀ i, ‖T' i‖ ≤ 1 := fun i => norm_le_one_of_norm_sub_le_one (norm_coord_le_one C' i) ((hTc' i).trans hθ'1.le)
  obtain ⟨Q'', ⟨hQ''t, hQ''n⟩, -⟩ := hS K C' Ω (ValuationAtlases.normValuation Ω) C'.R.val (isCentred_val C') T' fun i f n hf hn => by
    rw [normValuation_lt_iff]; change ‖T' i - (f : Ω)‖ < ‖(n : Ω)‖; rw [hf, hn]
    rcases i with i | i
    · have hx : 0 < ‖C'.x i‖ := norm_pos_iff.2 (C'.valIndep.1 i)
      exact (hTc (Sum.inl i)).trans_lt (by change θ' * ‖C'.x i‖ < ‖C'.x i‖; nlinarith)
    · change _ < ‖(1 : Ω)‖
      rw [norm_one]; exact (hTc' _).trans_lt hθ'1
  have hNear : ValuationCharts.IsNear (ValuationAtlases.normValuation Ω) C' C'.R.val Q'' δ := by
    refine ⟨fun f => hQ''n f, fun i f n hf hn => ?_⟩
    rw [← NNReal.coe_le_coe, NNReal.coe_mul]
    change ‖Q'' f - (f : Ω)‖ ≤ θ' * ‖(n : Ω)‖
    rw [hQ''t i f hf, hf, hn]
    rcases i with i | i
    · exact hTc (Sum.inl i)
    · change _ ≤ θ' * ‖(1 : Ω)‖
      rw [norm_one, mul_one]; exact hTc' _
  obtain ⟨Q''', hQ'''1, hQ'''2⟩ := hCor K hMonomialLocalUniformization C' Ω (ValuationAtlases.normValuation Ω) K.val C'.R.val Q'' δ (fun f => rfl)
      (fun f g h => h) hNear (by
    rw [← NNReal.coe_lt_coe]; push_cast; exact hθe)
  have hQ3 : ∀ f : K, ‖Q''' f - f‖ * C'.expNegEps ≤ θ' * ‖(f : Ω)‖ := fun f => by
    have := NNReal.coe_le_coe.2 (hQ'''2 f); push_cast at this; exact this
  have hat : ∀ i, Q''' ⟨C'.coord i, mem_field_of_mem_ring C' (coord_mem_ring C' i)⟩ = Q₁' ⟨C'.coord i, mem_field_of_mem_ring C' (coord_mem_ring C' i)⟩ :=
    fun i => (hQ'''1 ⟨C'.coord i, coord_mem_ring C' i⟩ _ rfl).trans (hQ''t i _ rfl)
  set ϑK : K := ⟨ϑ, mem_field_of_mem_ring C' (mem_ring_of_isStandardEtalePresentation hstd')⟩ with hϑK
  set GK : Polynomial K := (ValuationCharts.RootsNearChartPoints.polyOverChartRing hstd').map (chartRingToField C') with hGK
  have hGK0 : GK.eval ϑK = 0 := by
    have h := ValuationCharts.RootsNearChartPoints.ringHom_eval_eq_eval_map (chartRingToField C') (ValuationCharts.RootsNearChartPoints.polyOverChartRing hstd') (ValuationCharts.RootsNearChartPoints.thetaInChartRing hstd')
    rw [ValuationCharts.RootsNearChartPoints.polyOverChartRing_eval_thetaInChartRing_eq_zero hstd', map_zero] at h
    exact h.symm
  have hroot : ∀ Q : K →ₐ[k] Ω, (GK.map (Q : K →+* Ω)).eval (Q ϑK) = 0 := fun Q => by
    have h := ValuationCharts.RootsNearChartPoints.ringHom_eval_eq_eval_map (Q : K →+* Ω) GK ϑK
    rw [hGK0, map_zero] at h
    exact h.symm
  have hcK : ∀ i, G'.coeff i ∈ K := fun i => mem_field_of_mem_ring C' (coeff_mem_ring_of_isStandardEtalePresentation hstd' i)
  have hcoef : ∀ (Q : K →ₐ[k] Ω) i, (GK.map (Q : K →+* Ω)).coeff i = Q ⟨G'.coeff i, hcK i⟩ := fun Q i => by
    rw [coeff_map, hGK, coeff_map]
    exact congrArg Q (Subtype.ext (ValuationCharts.RootsNearChartPoints.coeff_polyOverChartRing hstd' i))
  set gT := GK.map (Q₁' : K →+* Ω) with hgdef
  have hB0 : ∀ c ∈ C'.baseAlgebra, ∃ h : c ∈ K, ‖c‖ ≤ 1 ∧ ‖Q₁' ⟨c, h⟩ - c‖ ≤ θ' := fun c hc =>
    exists_mem_norm_algHom_sub_le_of_mem_adjoin Q₁' hθ'0.le hθ'1.le (by
      rintro _ (rfl | ⟨i, rfl⟩)
      · exact ⟨hyK none, norm_le_one_of_mem_ring C' C'.x0_mem.1,
          (hyc none).trans (mul_le_of_le_one_right hθ'0.le (norm_le_one_of_mem_ring C' C'.x0_mem.1))⟩
      · exact ⟨mem_field_of_mem_ring C' (coord_mem_ring C' i), norm_coord_le_one C' i, hTc' i⟩) hc
  have hgT : ∀ i, ‖gT.coeff i‖ ≤ 1 := fun i => by
    rw [hcoef]
    obtain ⟨h, h1, h2⟩ := hB0 _ (hstd'.2.1 i)
    exact norm_le_one_of_norm_sub_le_one h1 (h2.trans hθ'1.le)
  have hc : CoeffsClose gT G' θ' := fun i => by rw [hcoef]; exact (hB0 _ (hstd'.2.1 i)).2.2
  have hsame : GK.map (Q''' : K →+* Ω) = gT := by
    ext i
    rw [hcoef, hcoef]
    exact (apply_eq_of_mem_adjoin_of_forall_mem Q''' Q₁' (by
      rintro _ (rfl | ⟨i, rfl⟩)
      · exact ⟨mem_field_of_mem_ring C' C'.x0_mem.1, by
          rw [algHom_complementCoord_eq_pi_div_prod C' Q''', algHom_complementCoord_eq_pi_div_prod C' Q₁', Finset.prod_congr rfl fun i _ => hat (Sum.inl i)]⟩
      · exact ⟨mem_field_of_mem_ring C' (coord_mem_ring C' i), hat i⟩) (hstd'.2.1 i)).2
  have hϑ1 : ‖ϑ‖ ≤ 1 := norm_le_one_of_mem_ring C' (mem_ring_of_isStandardEtalePresentation hstd')
  have hc1 : ‖Q₁' ϑK - ϑ‖ < 1 := ((hyc (some none)).trans (mul_le_of_le_one_right hθ'0.le hϑ1)).trans_lt hθ'1
  have hc2 : ‖Q''' ϑK - ϑ‖ < 1 := by
    have := hQ3 ϑK
    have h4 : θ' * ‖ϑ‖ ≤ θ' := mul_le_of_le_one_right hθ'0.le hϑ1
    by_contra h5; push Not at h5
    nlinarith
  have hϑeq : Q''' ϑK = Q₁' ϑK := root_eq_of_coeffsClose hgT hc hθ'0.le hθ'1 hϑ1 hstd'.2.2.2.1 (norm_eval_derivative_eq_one hstd')
    (by rw [← hsame]; exact hroot Q''') (hroot Q₁') hc2 hc1
  have hag := algHom_apply_eq_of_coord_eq C' hstd' Q''' Q₁' hat hϑeq (hLE.1.1 g.2)
  have hfin : ‖Q₁ g - g‖ * C'.expNegEps ≤ θ' * ‖(g : Ω)‖ := by
    have := hQ3 ⟨g, mem_field_of_mem_ring C' (hLE.1.1 g.2)⟩
    rw [hag] at this
    have e : Q₁' ⟨g, mem_field_of_mem_ring C' (hLE.1.1 g.2)⟩ = Q₁ g := hQ₁' g
    rw [e] at this; exact this
  have hgp : 0 < ‖(g : Ω)‖ := norm_pos_iff.2 hg
  by_contra h6; push Not at h6
  nlinarith

end
end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedPoint
