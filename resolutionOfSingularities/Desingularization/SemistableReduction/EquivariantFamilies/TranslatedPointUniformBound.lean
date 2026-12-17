import Desingularization.SemistableReduction.EquivariantFamilies.TranslatedPointLipschitz
open Polynomial Filter Topology Set
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.EquivariantActions.TranslatedPoint
open Desingularization.SemistableReduction.LocalMonomialization

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} [IsAlgClosed Ω]
  {C : MonomialChart (FormalFlows.normValuation Ω) K} {j : Fin C.c} {θ : Ω} {G : Polynomial (MvPolynomial C.CoordinateIndex k)}

theorem exists_gt_forall_norm_translatedPoint_sub_lt (hS : Charts.ExistsUniquePointOfCoordinates k Ω (FormalFlows.normValuation Ω)) (htriv : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1)
    (hstd : C.IsStandardEtale θ G) (hEF : Charts.ExpNegEpsMonotoneTendstoOne k Ω (FormalFlows.normValuation Ω)) (hCor : Charts.ExistsLiftOfNearPoint k Ω (FormalFlows.normValuation Ω))
    (hSTD : Charts.ChartHasMonicStandardPresentation k Ω (FormalFlows.normValuation Ω)) (hLocalMonomialization : HasLocalMonomialization (FormalFlows.normValuation Ω) K) (hFull : IsFullValuation (FormalFlows.normValuation Ω) K)
    (hgauss : ∀ s : ℝ, 0 < s → s < 1 → ∃ u, IsGaussPoint K u s)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) {u : Ω} (hu : IsGaussPoint K u r)
    {θ₀ : ℝ} (hθ₀ : θ₀ < 1) (hnear : ∀ n : C.R, ‖translatedPoint C hS j u n - n‖ ≤ θ₀ * ‖(n : Ω)‖) :
    ∃ s₁, r < s₁ ∧ s₁ < 1 ∧ ∀ b : Ω, ‖b‖ ≤ s₁ → ∀ g : C.R, (g : Ω) ≠ 0 →
      ‖translatedPoint C hS j b g - g‖ < ‖(g : Ω)‖ := by
  set θ' : ℝ := (max θ₀ 0 + 1) / 2 with hθ'
  have hθ'0 : 0 < θ' := by have := le_max_right θ₀ 0; linarith
  have hθ'1 : θ' < 1 := by have := max_lt hθ₀ zero_lt_one; linarith
  have hθ₀' : θ₀ < θ' := by have := le_max_left θ₀ 0; linarith
  obtain ⟨-, -, -, hEF4⟩ := hEF K hLocalMonomialization C
  set θ₂ : ℝ≥0 := ⟨(1 + θ') / 2, by positivity⟩
  obtain ⟨C', hLE, hlt⟩ := hEF4 hFull θ₂ (by
    rw [← NNReal.coe_lt_coe]; change (1 + θ') / 2 < 1; linarith)
  have hlt' : (1 + θ') / 2 < (C'.infLogJacobianValuation : ℝ) := hlt
  have heps1 : (C'.infLogJacobianValuation : ℝ) ≤ 1 := by exact_mod_cast (hEF K hLocalMonomialization C').1
  have hθe : θ' < (C'.infLogJacobianValuation : ℝ) ^ 2 := by nlinarith
  have hθe1 : θ' < (C'.infLogJacobianValuation : ℝ) := by nlinarith
  have heps0 : 0 < (C'.infLogJacobianValuation : ℝ) := by linarith
  obtain ⟨-, ϑ, G', hstd'⟩ := hSTD K C'
  set δ : ℝ≥0 := ⟨θ', hθ'0.le⟩
  have hden : ∀ f ∈ C'.R, ∃ n μ : C.R, (μ : Ω) ≠ 0 ∧ f = n / μ := fun f hf => by
    obtain ⟨b, hb, hmono, hfb⟩ := hLE.1.2 f hf
    have hb0 := ne_zero_of_isMonomial C' hmono
    exact ⟨⟨f * b, hfb⟩, ⟨b, hb⟩, hb0, by simp [hb0]⟩
  set y : Option C'.CoordinateIndex → Ω := fun o => Option.elim o ϑ C'.coordinates with hy
  have hyR : ∀ o, y o ∈ C'.R := fun o => by
    cases o with
    | none => exact mem_localRing_of_isStandardEtale hstd'
    | some i => exact coordinates_mem_localRing C' i
  choose nn μμ hμ0 hnμ using fun o => hden (y o) (hyR o)
  have hev : ∀ᶠ s in 𝓝 r, ((∀ o, ∀ b : Ω, ‖b‖ ≤ s → ‖translatedPoint C hS j b (nn o) - nn o‖ ≤ θ' * ‖(nn o : Ω)‖) ∧
      (∀ o, ∀ b : Ω, ‖b‖ ≤ s → ‖translatedPoint C hS j b (μμ o) - μμ o‖ ≤ θ' * ‖(μμ o : Ω)‖)) ∧ s < 1 :=
    ((eventually_all.2 fun o => eventually_norm_translatedPoint_sub_le_mul_norm hS htriv hstd hr0 hr hu hθ₀' (nn o) (hnear _)).and
      (eventually_all.2 fun o => eventually_norm_translatedPoint_sub_le_mul_norm hS htriv hstd hr0 hr hu hθ₀' (μμ o) (hnear _))).and
      (eventually_lt_nhds hr)
  obtain ⟨s₁, ⟨⟨h1, h2⟩, h3⟩, hs₁⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Ioi r ∈ 𝓝[>] r)).exists
  refine ⟨s₁, hs₁, h3, fun b hb g hg => ?_⟩
  have hs₁0 : 0 < s₁ := lt_of_le_of_lt hr0 hs₁
  obtain ⟨u₁, hu₁⟩ := hgauss s₁ hs₁0 h3
  refine (norm_translatedPoint_sub_le_of_isGaussPoint hS htriv hstd hs₁0.le h3 hu₁ g hb).trans_lt ?_
  set Q₁ := translatedPoint C hS j u₁ with hQ₁
  have hlow : ∀ x : C.R, ‖(x : Ω)‖ ≤ ‖Q₁ x‖ := fun x => norm_le_norm_translatedPoint_of_isGaussPoint hS htriv hstd hs₁0.le h3 hu₁ x
  have hinj : Function.Injective Q₁ := (injective_iff_map_eq_zero Q₁).2 fun x hx => by
    have := hlow x; rw [hx, norm_zero] at this
    exact Subtype.ext (norm_le_zero_iff.1 this)
  obtain ⟨Q₁', hQ₁'⟩ := exists_extension_of_injective C Q₁ hinj
  have hu₁s : ‖u₁‖ ≤ s₁ := hu₁.1.le
  have hyK : ∀ o, y o ∈ K := fun o => mem_of_mem_localRing C' (hyR o)
  have hQy : ∀ o, Q₁' ⟨y o, hyK o⟩ = Q₁ (nn o) / Q₁ (μμ o) := fun o => by
    have hμ' : Q₁ (μμ o) ≠ 0 := fun h => hμ0 o (by
      have := hlow (μμ o); rw [h, norm_zero] at this; exact norm_le_zero_iff.1 this)
    have e : (⟨y o, hyK o⟩ : K) * ⟨μμ o, mem_of_mem_localRing C (μμ o).2⟩ = ⟨nn o, mem_of_mem_localRing C (nn o).2⟩ :=
      Subtype.ext (by change y o * μμ o = nn o; rw [hnμ o, div_mul_cancel₀ _ (hμ0 o)])
    have := congrArg Q₁' e
    rw [map_mul, hQ₁', hQ₁'] at this
    rw [← this, mul_div_cancel_right₀ _ hμ']
  have hyc : ∀ o, ‖Q₁' ⟨y o, hyK o⟩ - y o‖ ≤ θ' * ‖y o‖ := fun o => by
    rw [hQy o, hnμ o]
    exact norm_div_sub_div_le hθ'0.le hθ'1 (hμ0 o) (h1 o u₁ hu₁s) (h2 o u₁ hu₁s)
  set T' : C'.CoordinateIndex → Ω := fun i => Q₁' ⟨C'.coordinates i, mem_of_mem_localRing C' (coordinates_mem_localRing C' i)⟩ with hT'
  have hTc : ∀ i, ‖T' i - C'.coordinates i‖ ≤ θ' * ‖C'.coordinates i‖ := fun i => hyc (some i)
  have hTc' : ∀ i, ‖T' i - C'.coordinates i‖ ≤ θ' := fun i =>
    (hTc i).trans (mul_le_of_le_one_right hθ'0.le (norm_coordinates_le_one C' i))
  have hT1 : ∀ i, ‖T' i‖ ≤ 1 := fun i => norm_le_one_of_norm_sub_le_one (norm_coordinates_le_one C' i) ((hTc' i).trans hθ'1.le)
  obtain ⟨Q'', ⟨hQ''t, hQ''n⟩, -⟩ := hS K C' Ω (FormalFlows.normValuation Ω) C'.R.val (isCentred_val C') T' fun i f hf => by
    rw [normValuation_lt_one_iff]; change ‖T' i - (f : Ω)‖ < 1; rw [hf]; exact (hTc' i).trans_lt hθ'1
  have hK : C'.R ≤ K.toSubalgebra := fun f hf => mem_of_mem_localRing C' hf
  have hNear : Charts.IsNear (FormalFlows.normValuation Ω) C' (K.val.comp (Subalgebra.inclusion hK)) Q'' δ := by
    refine ⟨fun f => hQ''n f, fun i f n hf hn => ?_⟩
    rw [← NNReal.coe_le_coe, NNReal.coe_mul]
    change ‖Q'' f - (f : Ω)‖ ≤ θ' * ‖(n : Ω)‖
    rw [hQ''t i f hf, hf, hn]
    rcases i with i | i
    · exact hTc (Sum.inl i)
    · change _ ≤ θ' * ‖(1 : Ω)‖
      rw [norm_one, mul_one]; exact hTc' _
  obtain ⟨Q''', hQ'''1, hQ'''2⟩ := hCor K hLocalMonomialization C' hK Ω (FormalFlows.normValuation Ω) K.val Q'' δ (fun f => rfl) hNear (by
    rw [← NNReal.coe_lt_coe]; push_cast; exact hθe)
  have hQ3 : ∀ f : K, ‖Q''' f - f‖ * C'.infLogJacobianValuation ≤ θ' * ‖(f : Ω)‖ := fun f => by
    have := NNReal.coe_le_coe.2 (hQ'''2 f); push_cast at this; exact this
  have hat : ∀ i, Q''' ⟨C'.coordinates i, mem_of_mem_localRing C' (coordinates_mem_localRing C' i)⟩ = Q₁' ⟨C'.coordinates i, mem_of_mem_localRing C' (coordinates_mem_localRing C' i)⟩ :=
    fun i => (hQ'''1 ⟨C'.coordinates i, coordinates_mem_localRing C' i⟩).trans (hQ''t i _ rfl)
  set tK : C'.CoordinateIndex → K := fun i => ⟨C'.coordinates i, mem_of_mem_localRing C' (coordinates_mem_localRing C' i)⟩ with htK
  set ϑK : K := ⟨ϑ, mem_of_mem_localRing C' (mem_localRing_of_isStandardEtale hstd')⟩ with hϑK
  set E : K := G'.eval₂ (MvPolynomial.aeval tK).toRingHom ϑK with hE
  have hE0 : E = 0 := by
    apply Subtype.ext
    have := apply_eval₂_aeval_eq_eval_map K.val tK G' ϑK
    change K.val E = 0
    rw [this]
    exact hstd'.2.2.1
  set gT := G'.map (MvPolynomial.aeval T').toRingHom with hgdef
  have hroot : ∀ Q : K →ₐ[k] Ω, (∀ i, Q (tK i) = T' i) → gT.eval (Q ϑK) = 0 := fun Q hQ => by
    have := apply_eval₂_aeval_eq_eval_map Q tK G' ϑK
    have e : (fun l => Q (tK l)) = T' := funext hQ
    rw [e, ← hE, hE0, map_zero] at this
    exact this.symm
  have hgT : ∀ i, ‖gT.coeff i‖ ≤ 1 := fun i => by rw [coeff_map]; exact norm_aeval_le_one htriv hT1 _
  have hc : CoeffsClose gT (mapCoordinates C' G') θ' := fun i => by
    rw [coeff_map, coeff_map]
    exact norm_aeval_sub_aeval_le htriv (norm_coordinates_le_one C') hT1 hθ'0.le hTc' _
  have hϑ1 : ‖ϑ‖ ≤ 1 := norm_le_one_of_mem_localRing C' (mem_localRing_of_isStandardEtale hstd')
  have hc1 : ‖Q₁' ϑK - ϑ‖ < 1 := ((hyc none).trans (mul_le_of_le_one_right hθ'0.le hϑ1)).trans_lt hθ'1
  have hc2 : ‖Q''' ϑK - ϑ‖ < 1 := by
    have := hQ3 ϑK
    have h4 : θ' * ‖ϑ‖ ≤ θ' := mul_le_of_le_one_right hθ'0.le hϑ1
    by_contra h5; push Not at h5
    nlinarith
  have hϑeq : Q''' ϑK = Q₁' ϑK := eq_of_isRoot_of_coeffsClose hgT hc hθ'0.le hθ'1 hϑ1 hstd'.2.2.1 (norm_eval_derivative_mapCoordinates_eq_one hstd')
    (hroot Q''' fun i => hat i) (hroot Q₁' fun i => rfl) hc2 hc1
  have hag := apply_eq_apply_of_mem_localRing C' hstd' Q''' Q₁' hat hϑeq (hLE.1.1 g.2)
  have hfin : ‖Q₁ g - g‖ * C'.infLogJacobianValuation ≤ θ' * ‖(g : Ω)‖ := by
    have := hQ3 ⟨g, mem_of_mem_localRing C' (hLE.1.1 g.2)⟩
    rw [hag] at this
    have e : Q₁' ⟨g, mem_of_mem_localRing C' (hLE.1.1 g.2)⟩ = Q₁ g := hQ₁' g
    rw [e] at this; exact this
  have hgp : 0 < ‖(g : Ω)‖ := norm_pos_iff.2 hg
  by_contra h6; push Not at h6
  nlinarith

end
end Desingularization.SemistableReduction.EquivariantActions.TranslatedPoint
