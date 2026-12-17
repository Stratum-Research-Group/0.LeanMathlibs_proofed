import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AdmissibleEvaluation
open Set MvPolynomial

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure

open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete

theorem isFractionRing_of_forall_eq_div {K : Type*} [Field K] (S : Subring K)
    (h : ∀ z : K, ∃ a ∈ S, ∃ b ∈ S, b ≠ 0 ∧ z = a / b) : IsFractionRing S K := by
  rw [IsFractionRing, isLocalization_iff]
  refine ⟨fun y => ?_, fun z => ?_, fun {x y} e => ?_⟩
  · refine IsUnit.mk0 _ fun h0 => ?_
    have : (y : S) = 0 := Subtype.ext h0
    exact nonZeroDivisors.ne_zero y.2 this
  · obtain ⟨a, ha, b, hb, hb0, rfl⟩ := h z
    refine ⟨(⟨a, ha⟩, ⟨⟨b, hb⟩, mem_nonZeroDivisors_of_ne_zero
      fun e => hb0 (congrArg Subtype.val e)⟩), ?_⟩
    change a / b * b = a
    field_simp
  · exact ⟨1, by rw [Subtype.ext e]⟩

theorem order_eq_and_coeff_order_eq_of_norm_sub_lt {κ : Type*} [Field κ] {x y : RealHahnSeriesField κ} (h : ‖x - y‖ < ‖y‖) :
    x.order = y.order ∧ x.coeff x.order = y.coeff y.order := by
  have hy : y ≠ 0 := by
    rintro rfl; simp only [sub_zero, norm_zero] at h; exact (norm_nonneg _).not_gt h
  have hn : ‖x‖ = ‖y‖ := norm_eq_of_norm_sub_lt h
  have hx : x ≠ 0 := by rw [← norm_ne_zero_iff, hn]; exact norm_ne_zero_iff.2 hy
  have ho : x.order = y.order := by
    rw [RealHahnSeriesField.norm_of_ne_zero hx, RealHahnSeriesField.norm_of_ne_zero hy] at hn
    have := Real.exp_injective hn
    linarith
  refine ⟨ho, ?_⟩
  rw [RealHahnSeriesField.norm_of_ne_zero hy] at h
  have := RealHahnSeriesField.norm_lt_exp_iff.1 h y.order le_rfl
  rw [RealHahnSeriesField.coeff_sub, sub_eq_zero] at this
  rw [ho, this]

section
variable (k : Type*) {K : Type*} (κ : Type*) [Field k] [Field K] [Algebra k K] [Field κ]
  [Algebra k (RealHahnSeriesField κ)] (v : AbsoluteValue K ℝ) {N : ℕ} (U : MvPolynomial (Fin N) K)

structure BaseData where
  P₀ : K →ₐ[k] RealHahnSeriesField κ
  c₀ : Fin N → RealHahnSeriesField κ
  adm : IsAdmissible v U P₀ c₀
  gauss : IsGaussPoint P₀ c₀
  W₀ : K →ₐ[k] RealHahnSeriesField κ
  sg : HasSameLeadingTerms P₀ W₀
  frac : ∀ z : K, ∃ a b : K, W₀ a ∈ rangeClosure (awayLift U P₀ c₀ adm.evalAt_ne_zero) ∧ W₀ b ∈ rangeClosure (awayLift U P₀ c₀ adm.evalAt_ne_zero) ∧
    b ≠ 0 ∧ z = a / b

namespace BaseData
variable {k κ v U} (B : BaseData k κ v U)

noncomputable abbrev admissibleSubring : Subring (RealHahnSeriesField κ) := rangeClosure (awayLift U B.P₀ B.c₀ B.adm.evalAt_ne_zero)

noncomputable def comapClosure : Subring K := B.admissibleSubring.comap (B.W₀ : K →+* RealHahnSeriesField κ)

noncomputable instance instIsFractionRingComapClosure : IsFractionRing B.comapClosure K :=
  isFractionRing_of_forall_eq_div _ fun z => by
    obtain ⟨a, b, ha, hb, hb0, rfl⟩ := B.frac z
    exact ⟨a, ha, b, hb, hb0, rfl⟩

variable {Q Q₁ Q₂ : K →ₐ[k] RealHahnSeriesField κ} {c c₁ c₂ : Fin N → RealHahnSeriesField κ}

noncomputable def preimageRingHom (h : IsAdmissible v U Q c) : B.comapClosure →+* RealHahnSeriesField κ :=
  (evalOnClosure B.adm B.gauss h).comp ((B.W₀ : K →+* RealHahnSeriesField κ).restrict B.comapClosure B.admissibleSubring fun _ hx => hx)

theorem preimageRingHom_apply (h : IsAdmissible v U Q c) (f : B.comapClosure) :
    B.preimageRingHom h f = evalOnClosure B.adm B.gauss h ⟨B.W₀ f, f.2⟩ := rfl

theorem norm_preimageRingHom_sub_lt (h : IsAdmissible v U Q c) (f : B.comapClosure) (hf : (f : K) ≠ 0) :
    ‖B.preimageRingHom h f - Q f‖ < ‖Q f‖ := by
  have e := evalOnClosure_point B.adm B.gauss h (f : K)
  calc ‖B.preimageRingHom h f - Q f‖ = ‖evalOnClosure B.adm B.gauss h (⟨B.W₀ f, f.2⟩ - ⟨B.P₀ f, point_apply_mem_rangeClosure B.adm _⟩)‖ := by
        rw [map_sub, e]; rfl
    _ ≤ ‖B.W₀ f - B.P₀ f‖ := norm_evalOnClosure_le B.adm B.gauss h _
    _ < ‖B.P₀ f‖ := B.sg f hf
    _ = ‖Q f‖ := by rw [h.norm_Q, B.adm.norm_Q]

theorem preimageRingHom_injective (h : IsAdmissible v U Q c) : Function.Injective (B.preimageRingHom h) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra h0
  have h0' : (f : K) ≠ 0 := fun e => h0 (Subtype.ext e)
  have := B.norm_preimageRingHom_sub_lt h f h0'
  rw [hf, zero_sub, norm_neg] at this
  exact lt_irrefl _ this

theorem algebraMap_mem_comapClosure (a : k) : algebraMap k K a ∈ B.comapClosure := by
  change B.W₀ (algebraMap k K a) ∈ B.admissibleSubring
  rw [AlgHom.commutes, ← B.P₀.commutes]
  exact point_apply_mem_rangeClosure B.adm _

noncomputable def transformedPoint (h : IsAdmissible v U Q c) : K →ₐ[k] RealHahnSeriesField κ :=
  { IsFractionRing.lift (B.preimageRingHom_injective h) with
    commutes' := fun a => by
      change IsFractionRing.lift (B.preimageRingHom_injective h) (algebraMap B.comapClosure K ⟨_, B.algebraMap_mem_comapClosure a⟩) = _
      rw [IsFractionRing.lift_algebraMap, preimageRingHom_apply]
      have e : (⟨B.W₀ (algebraMap k K a), B.algebraMap_mem_comapClosure a⟩ : B.admissibleSubring) =
          ⟨B.P₀ (algebraMap k K a), point_apply_mem_rangeClosure B.adm _⟩ :=
        Subtype.ext (show B.W₀ (algebraMap k K a) = B.P₀ (algebraMap k K a) by
          rw [AlgHom.commutes, AlgHom.commutes])
      rw [e, evalOnClosure_point, AlgHom.commutes] }

theorem transformedPoint_of_mem_comapClosure (h : IsAdmissible v U Q c) (f : K) (hf : f ∈ B.comapClosure) :
    B.transformedPoint h f = evalOnClosure B.adm B.gauss h ⟨B.W₀ f, hf⟩ :=
  IsFractionRing.lift_algebraMap (B.preimageRingHom_injective h) ⟨f, hf⟩

theorem ringHom_eq_of_eqOn_comapClosure {φ₁ φ₂ : K →+* RealHahnSeriesField κ} (hφ : ∀ f ∈ B.comapClosure, φ₁ f = φ₂ f) (z : K) : φ₁ z = φ₂ z := by
  obtain ⟨a, b, ha, hb, -, rfl⟩ := B.frac z
  rw [map_div₀, map_div₀, hφ a ha, hφ b hb]

theorem hasSameLeadingTerms_transformedPoint (h : IsAdmissible v U Q c) : HasSameLeadingTerms Q (B.transformedPoint h) := fun z hz => by
  obtain ⟨a, b, ha, hb, hb0, rfl⟩ := B.frac z
  have ha0 : a ≠ 0 := by rintro rfl; exact hz (zero_div b)
  rw [map_div₀, map_div₀]
  refine norm_div_sub_div_lt ?_ ?_
  · rw [B.transformedPoint_of_mem_comapClosure h a ha]; exact B.norm_preimageRingHom_sub_lt h ⟨a, ha⟩ ha0
  · rw [B.transformedPoint_of_mem_comapClosure h b hb]; exact B.norm_preimageRingHom_sub_lt h ⟨b, hb⟩ hb0

theorem norm_transformedPoint (h : IsAdmissible v U Q c) (f : K) : ‖B.transformedPoint h f‖ = v f :=
  ((B.hasSameLeadingTerms_transformedPoint h).norm_eq f).trans (h.norm_Q f)

theorem norm_transformedPoint_sub_le (h₁ : IsAdmissible v U Q₁ c₁) (h₂ : IsAdmissible v U Q₂ c₂) {θ : ℝ} (hθ : 0 ≤ θ)
    (hQ : ∀ f, ‖Q₁ f - Q₂ f‖ ≤ θ * v f) (hc : ∀ i, ‖c₁ i - c₂ i‖ ≤ θ) (z : K) :
    ‖B.transformedPoint h₁ z - B.transformedPoint h₂ z‖ ≤ θ * ‖B.transformedPoint h₂ z‖ := by
  have key : ∀ f ∈ B.comapClosure, ‖B.transformedPoint h₁ f - B.transformedPoint h₂ f‖ ≤ θ * ‖B.transformedPoint h₂ f‖ := fun f hf => by
    have e1 := B.transformedPoint_of_mem_comapClosure h₁ f hf
    have e2 := B.transformedPoint_of_mem_comapClosure h₂ f hf
    have hn : ‖B.transformedPoint h₂ f‖ = ‖B.W₀ f‖ := by rw [B.norm_transformedPoint, ← B.adm.norm_Q, B.sg.norm_eq]
    calc ‖B.transformedPoint h₁ f - B.transformedPoint h₂ f‖ = ‖evalOnClosure B.adm B.gauss h₁ ⟨B.W₀ f, hf⟩ -
          evalOnClosure B.adm B.gauss h₂ ⟨B.W₀ f, hf⟩‖ := by rw [e1, e2]
      _ ≤ θ * ‖B.W₀ f‖ := norm_evalOnClosure_sub_le B.adm B.gauss h₁ h₂ hθ hQ hc ⟨B.W₀ f, hf⟩
      _ = θ * ‖B.transformedPoint h₂ f‖ := by rw [hn]
  obtain ⟨a, b, ha, hb, -, rfl⟩ := B.frac z
  simp only [map_div₀]
  exact norm_div_sub_div_le hθ (key a ha) (key b hb) (by rw [B.norm_transformedPoint, B.norm_transformedPoint])

theorem transformedPoint_admissible : B.transformedPoint B.adm = B.W₀ := AlgHom.ext fun z =>
  B.ringHom_eq_of_eqOn_comapClosure (φ₁ := (B.transformedPoint B.adm : K →+* RealHahnSeriesField κ)) (φ₂ := (B.W₀ : K →+* RealHahnSeriesField κ))
    (fun f hf => by
      change B.transformedPoint B.adm f = B.W₀ f
      rw [B.transformedPoint_of_mem_comapClosure B.adm f hf, evalOnClosure_self]) z

theorem comp_transformedPoint (h : IsAdmissible v U Q c) (γ : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) (hγ : ∀ x, ‖γ x‖ = ‖x‖) :
    (γ : RealHahnSeriesField κ →ₐ[k] RealHahnSeriesField κ).comp (B.transformedPoint h) = B.transformedPoint (isAdmissible_comp γ hγ h) := AlgHom.ext fun z =>
  B.ringHom_eq_of_eqOn_comapClosure (φ₁ := ((γ : RealHahnSeriesField κ →ₐ[k] RealHahnSeriesField κ).comp (B.transformedPoint h) : K →+* RealHahnSeriesField κ))
    (φ₂ := (B.transformedPoint (isAdmissible_comp γ hγ h) : K →+* RealHahnSeriesField κ))
    (fun f hf => by
      change γ (B.transformedPoint h f) = B.transformedPoint (isAdmissible_comp γ hγ h) f
      rw [B.transformedPoint_of_mem_comapClosure h f hf, B.transformedPoint_of_mem_comapClosure _ f hf, map_evalOnClosure _ _ _ γ hγ]) z

section
variable {k₀ : Type*} [Field k₀] [Algebra k₀ κ] [Algebra k₀ k] [hT : CoeffsInBaseField k₀ k κ]
  (R : Subring κ) (φ : R →+* κ)
  (hφk : ∀ a : k₀, ∃ hm : algebraMap k₀ κ a ∈ R, φ ⟨_, hm⟩ = algebraMap k₀ κ a)

theorem transformedPoint_mem_coeffSubring (h : IsAdmissible v U Q c) (hQR : ∀ f, Q f ∈ coeffSubring R) (hcR : ∀ i, c i ∈ coeffSubring R)
    (hUR : (evalAt Q c U)⁻¹ ∈ coeffSubring R)
    (hlc : ∀ f : K, f ≠ 0 → ∃ d ∈ R, d * (Q f).coeff (Q f).order = 1) (z : K) :
    B.transformedPoint h z ∈ coeffSubring R := by
  have hTransformedMemCoeff : ∀ f ∈ B.comapClosure, B.transformedPoint h f ∈ coeffSubring R := fun f hf => by
    rw [B.transformedPoint_of_mem_comapClosure h f hf]; exact evalOnClosure_mem_coeffSubring R B.adm B.gauss h hQR hcR hUR _
  obtain ⟨a, b, ha, hb, hb0, rfl⟩ := B.frac z
  rw [map_div₀, div_eq_mul_inv]
  refine (coeffSubring R).mul_mem (hTransformedMemCoeff a ha) ?_
  have hWb : B.transformedPoint h b ≠ 0 := by
    rw [← norm_ne_zero_iff, B.norm_transformedPoint, ← h.norm_Q]; simpa using hb0
  obtain ⟨d, hd, hd1⟩ := hlc b hb0
  obtain ⟨e1, e2⟩ := order_eq_and_coeff_order_eq_of_norm_sub_lt (B.hasSameLeadingTerms_transformedPoint h b hb0)
  exact inv_mem_coeffSubring (hTransformedMemCoeff b hb) hWb hd (by rw [e2]; exact hd1)

theorem exists_mul_leadingCoeff_transformedPoint_eq_one (h : IsAdmissible v U Q c) (hlc : ∀ f : K, f ≠ 0 → ∃ d ∈ R, d * (Q f).coeff (Q f).order = 1)
    (f : K) (hf : f ≠ 0) : ∃ d ∈ R, d * (B.transformedPoint h f).coeff (B.transformedPoint h f).order = 1 := by
  obtain ⟨-, e2⟩ := order_eq_and_coeff_order_eq_of_norm_sub_lt (B.hasSameLeadingTerms_transformedPoint h f hf)
  rw [e2]; exact hlc f hf

theorem mapCoeffComp_transformedPoint (h : IsAdmissible v U Q c) (hQR : ∀ f, Q f ∈ coeffSubring R) (hcR : ∀ i, c i ∈ coeffSubring R)
    (hUR : (evalAt Q c U)⁻¹ ∈ coeffSubring R)
    (hlc : ∀ f : K, f ≠ 0 → ∃ d ∈ R, d * (Q f).coeff (Q f).order = 1) :
    mapCoeffComp R φ hφk (B.transformedPoint h) (B.transformedPoint_mem_coeffSubring R h hQR hcR hUR hlc) =
      B.transformedPoint (isAdmissible_mapCoeffComp R φ hφk h hQR hcR hUR) := AlgHom.ext fun z =>
  B.ringHom_eq_of_eqOn_comapClosure (φ₁ := (mapCoeffComp R φ hφk (B.transformedPoint h) (B.transformedPoint_mem_coeffSubring R h hQR hcR hUR hlc) : K →+* RealHahnSeriesField κ))
    (φ₂ := (B.transformedPoint (isAdmissible_mapCoeffComp R φ hφk h hQR hcR hUR) : K →+* RealHahnSeriesField κ)) (fun f hf => by
      change mapCoeffComp R φ hφk (B.transformedPoint h) _ f = B.transformedPoint _ f
      rw [mapCoeffComp_apply, B.transformedPoint_of_mem_comapClosure (isAdmissible_mapCoeffComp R φ hφk h hQR hcR hUR) f hf,
        ← mapCoeffSubring_evalOnClosure R φ hφk B.adm B.gauss h hQR hcR hUR]
      congr 1
      exact Subtype.ext (B.transformedPoint_of_mem_comapClosure h f hf)) z

end

end BaseData

end

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure
