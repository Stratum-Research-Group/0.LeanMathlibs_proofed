import Desingularization.SemistableReduction.EquivariantFamilies.AdmissiblePoints
open Set MvPolynomial

namespace Desingularization.SemistableReduction.EquivariantActions.SeriesEvaluationOnClosure

open Desingularization.SemistableReduction.EquivariantActions.PointClassResidueField Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation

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

theorem order_eq_and_coeff_order_eq_of_norm_sub_lt {κ : Type*} [Field κ] {x y : Desingularization.AbsorbingWords.RealHahnSeries κ} (h : ‖x - y‖ < ‖y‖) :
    x.order = y.order ∧ x.coeff x.order = y.coeff y.order := by
  have hy : y ≠ 0 := by
    rintro rfl; simp only [sub_zero, norm_zero] at h; exact (norm_nonneg _).not_gt h
  have hn : ‖x‖ = ‖y‖ := Desingularization.AbsorbingWords.HahnSeriesApproximation.norm_eq_of_norm_sub_lt h
  have hx : x ≠ 0 := by rw [← norm_ne_zero_iff, hn]; exact norm_ne_zero_iff.2 hy
  have ho : x.order = y.order := by
    rw [Desingularization.AbsorbingWords.RealHahnSeries.norm_of_ne_zero hx, Desingularization.AbsorbingWords.RealHahnSeries.norm_of_ne_zero hy] at hn
    have := Real.exp_injective hn
    linarith
  refine ⟨ho, ?_⟩
  rw [Desingularization.AbsorbingWords.RealHahnSeries.norm_of_ne_zero hy] at h
  have := Desingularization.AbsorbingWords.RealHahnSeries.norm_lt_exp_neg_iff.1 h y.order le_rfl
  rw [Desingularization.AbsorbingWords.RealHahnSeries.coeff_sub, sub_eq_zero] at this
  rw [ho, this]

section
variable (k : Type*) {K : Type*} (κ : Type*) [Field k] [Field K] [Algebra k K] [Field κ]
  [Algebra k κ] (v : AbsoluteValue K ℝ) {N : ℕ} (U : MvPolynomial (Fin N) K)

structure BaseData where
  P₀ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ
  c₀ : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ
  adm : IsAdmissible v U P₀ c₀
  gauss : Desingularization.AbsorbingWords.IsGaussPoint P₀ c₀
  W₀ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ
  sg : Desingularization.AbsorbingWords.SameGraded P₀ W₀
  frac : ∀ z : K, ∃ a b : K, W₀ a ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U P₀ c₀ adm.evalAtPoint_ne_zero) ∧ W₀ b ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U P₀ c₀ adm.evalAtPoint_ne_zero) ∧
    b ≠ 0 ∧ z = a / b

namespace BaseData
variable {k κ v U} (B : BaseData k κ v U)

noncomputable abbrev closureSubring : Subring (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U B.P₀ B.c₀ B.adm.evalAtPoint_ne_zero)

noncomputable def preimageSubring : Subring K := B.closureSubring.comap (B.W₀ : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ)

noncomputable instance instIsFractionRingPreimageSubring : IsFractionRing B.preimageSubring K :=
  isFractionRing_of_forall_eq_div _ fun z => by
  obtain ⟨a, b, ha, hb, hb0, rfl⟩ := B.frac z
  exact ⟨a, ha, b, hb, hb0, rfl⟩

variable {Q Q₁ Q₂ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {c c₁ c₂ : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ}

noncomputable def evalOnPreimage (h : IsAdmissible v U Q c) : B.preimageSubring →+* Desingularization.AbsorbingWords.RealHahnSeries κ :=
  (evalOnClosure B.adm B.gauss h).comp ((B.W₀ : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ).restrict B.preimageSubring B.closureSubring fun _ hx => hx)

theorem evalOnPreimage_apply (h : IsAdmissible v U Q c) (f : B.preimageSubring) :
    B.evalOnPreimage h f = evalOnClosure B.adm B.gauss h ⟨B.W₀ f, f.2⟩ := rfl

theorem norm_evalOnPreimage_sub_lt (h : IsAdmissible v U Q c) (f : B.preimageSubring) (hf : (f : K) ≠ 0) :
    ‖B.evalOnPreimage h f - Q f‖ < ‖Q f‖ := by
  have e := evalOnClosure_algHom B.adm B.gauss h (f : K)
  calc ‖B.evalOnPreimage h f - Q f‖ = ‖evalOnClosure B.adm B.gauss h (⟨B.W₀ f, f.2⟩ - ⟨B.P₀ f, apply_mem_rangeClosure B.adm _⟩)‖ := by
        rw [map_sub, e]; rfl
    _ ≤ ‖B.W₀ f - B.P₀ f‖ := norm_evalOnClosure_le B.adm B.gauss h _
    _ < ‖B.P₀ f‖ := B.sg f hf
    _ = ‖Q f‖ := by rw [h.norm_Q, B.adm.norm_Q]

theorem evalOnPreimage_injective (h : IsAdmissible v U Q c) : Function.Injective (B.evalOnPreimage h) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra h0
  have h0' : (f : K) ≠ 0 := fun e => h0 (Subtype.ext e)
  have := B.norm_evalOnPreimage_sub_lt h f h0'
  rw [hf, zero_sub, norm_neg] at this
  exact lt_irrefl _ this

theorem algebraMap_mem_preimageSubring (a : k) : algebraMap k K a ∈ B.preimageSubring := by
  change B.W₀ (algebraMap k K a) ∈ B.closureSubring
  rw [AlgHom.commutes, ← B.P₀.commutes]
  exact apply_mem_rangeClosure B.adm _

noncomputable def transportedPoint (h : IsAdmissible v U Q c) : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ :=
  { IsFractionRing.lift (B.evalOnPreimage_injective h) with
    commutes' := fun a => by
      change IsFractionRing.lift (B.evalOnPreimage_injective h) (algebraMap B.preimageSubring K ⟨_, B.algebraMap_mem_preimageSubring a⟩) = _
      rw [IsFractionRing.lift_algebraMap, evalOnPreimage_apply]
      have e : (⟨B.W₀ (algebraMap k K a), B.algebraMap_mem_preimageSubring a⟩ : B.closureSubring) =
          ⟨B.P₀ (algebraMap k K a), apply_mem_rangeClosure B.adm _⟩ :=
        Subtype.ext (show B.W₀ (algebraMap k K a) = B.P₀ (algebraMap k K a) by
          rw [AlgHom.commutes, AlgHom.commutes])
      rw [e, evalOnClosure_algHom, AlgHom.commutes] }

theorem transportedPoint_of_mem_preimageSubring (h : IsAdmissible v U Q c) (f : K) (hf : f ∈ B.preimageSubring) :
    B.transportedPoint h f = evalOnClosure B.adm B.gauss h ⟨B.W₀ f, hf⟩ :=
  IsFractionRing.lift_algebraMap (B.evalOnPreimage_injective h) ⟨f, hf⟩

theorem ringHom_eq_of_eqOn_preimageSubring {φ₁ φ₂ : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ} (hφ : ∀ f ∈ B.preimageSubring, φ₁ f = φ₂ f) (z : K) : φ₁ z = φ₂ z := by
  obtain ⟨a, b, ha, hb, -, rfl⟩ := B.frac z
  rw [map_div₀, map_div₀, hφ a ha, hφ b hb]

theorem sameGraded_transportedPoint (h : IsAdmissible v U Q c) : Desingularization.AbsorbingWords.SameGraded Q (B.transportedPoint h) := fun z hz => by
  obtain ⟨a, b, ha, hb, hb0, rfl⟩ := B.frac z
  have ha0 : a ≠ 0 := by rintro rfl; exact hz (zero_div b)
  rw [map_div₀, map_div₀]
  refine norm_div_sub_div_lt ?_ ?_
  · rw [B.transportedPoint_of_mem_preimageSubring h a ha]; exact B.norm_evalOnPreimage_sub_lt h ⟨a, ha⟩ ha0
  · rw [B.transportedPoint_of_mem_preimageSubring h b hb]; exact B.norm_evalOnPreimage_sub_lt h ⟨b, hb⟩ hb0

theorem norm_transportedPoint (h : IsAdmissible v U Q c) (f : K) : ‖B.transportedPoint h f‖ = v f :=
  ((B.sameGraded_transportedPoint h).norm_eq f).trans (h.norm_Q f)

theorem norm_transportedPoint_sub_le (h₁ : IsAdmissible v U Q₁ c₁) (h₂ : IsAdmissible v U Q₂ c₂) {θ : ℝ} (hθ : 0 ≤ θ)
    (hQ : ∀ f, ‖Q₁ f - Q₂ f‖ ≤ θ * v f) (hc : ∀ i, ‖c₁ i - c₂ i‖ ≤ θ) (z : K) :
    ‖B.transportedPoint h₁ z - B.transportedPoint h₂ z‖ ≤ θ * ‖B.transportedPoint h₂ z‖ := by
  have key : ∀ f ∈ B.preimageSubring, ‖B.transportedPoint h₁ f - B.transportedPoint h₂ f‖ ≤ θ * ‖B.transportedPoint h₂ f‖ := fun f hf => by
    have e1 := B.transportedPoint_of_mem_preimageSubring h₁ f hf
    have e2 := B.transportedPoint_of_mem_preimageSubring h₂ f hf
    have hn : ‖B.transportedPoint h₂ f‖ = ‖B.W₀ f‖ := by rw [B.norm_transportedPoint, ← B.adm.norm_Q, B.sg.norm_eq]
    calc ‖B.transportedPoint h₁ f - B.transportedPoint h₂ f‖ = ‖evalOnClosure B.adm B.gauss h₁ ⟨B.W₀ f, hf⟩ -
          evalOnClosure B.adm B.gauss h₂ ⟨B.W₀ f, hf⟩‖ := by rw [e1, e2]
      _ ≤ θ * ‖B.W₀ f‖ := norm_evalOnClosure_sub_le B.adm B.gauss h₁ h₂ hθ hQ hc ⟨B.W₀ f, hf⟩
      _ = θ * ‖B.transportedPoint h₂ f‖ := by rw [hn]
  obtain ⟨a, b, ha, hb, -, rfl⟩ := B.frac z
  simp only [map_div₀]
  exact norm_div_sub_div_le hθ (key a ha) (key b hb) (by rw [B.norm_transportedPoint, B.norm_transportedPoint])

theorem transportedPoint_self : B.transportedPoint B.adm = B.W₀ := AlgHom.ext fun z =>
  B.ringHom_eq_of_eqOn_preimageSubring (φ₁ := (B.transportedPoint B.adm : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ)) (φ₂ := (B.W₀ : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ))
    (fun f hf => by
      change B.transportedPoint B.adm f = B.W₀ f
      rw [B.transportedPoint_of_mem_preimageSubring B.adm f hf, evalOnClosure_self]) z

theorem comp_transportedPoint (h : IsAdmissible v U Q c) (γ : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hγ : ∀ x, ‖γ x‖ = ‖x‖) :
    (γ : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp (B.transportedPoint h) = B.transportedPoint (isAdmissible_algEquiv_comp γ hγ h) := AlgHom.ext fun z =>
  B.ringHom_eq_of_eqOn_preimageSubring (φ₁ := ((γ : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp (B.transportedPoint h) : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ))
    (φ₂ := (B.transportedPoint (isAdmissible_algEquiv_comp γ hγ h) : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ))
    (fun f hf => by
      change γ (B.transportedPoint h f) = B.transportedPoint (isAdmissible_algEquiv_comp γ hγ h) f
      rw [B.transportedPoint_of_mem_preimageSubring h f hf, B.transportedPoint_of_mem_preimageSubring _ f hf, evalOnClosure_comp _ _ _ γ hγ]) z

section
variable (R : Subring κ) (φ : R →+* κ)
  (hφk : ∀ a : k, ∃ hm : algebraMap k κ a ∈ R, φ ⟨_, hm⟩ = algebraMap k κ a)

theorem transportedPoint_mem_seriesWithCoeffsIn (h : IsAdmissible v U Q c) (hQR : ∀ f, Q f ∈ seriesWithCoeffsIn R) (hcR : ∀ i, c i ∈ seriesWithCoeffsIn R)
    (hUR : (evalAtPoint Q c U)⁻¹ ∈ seriesWithCoeffsIn R)
    (hlc : ∀ f : K, f ≠ 0 → ∃ d ∈ R, d * (Q f).coeff (Q f).order = 1) (z : K) :
    B.transportedPoint h z ∈ seriesWithCoeffsIn R := by
  have hTransportedMemSeries : ∀ f ∈ B.preimageSubring, B.transportedPoint h f ∈ seriesWithCoeffsIn R := fun f hf => by
    rw [B.transportedPoint_of_mem_preimageSubring h f hf]; exact evalOnClosure_mem_seriesWithCoeffsIn R B.adm B.gauss h hQR hcR hUR _
  obtain ⟨a, b, ha, hb, hb0, rfl⟩ := B.frac z
  rw [map_div₀, div_eq_mul_inv]
  refine (seriesWithCoeffsIn R).mul_mem (hTransportedMemSeries a ha) ?_
  have hWb : B.transportedPoint h b ≠ 0 := by
    rw [← norm_ne_zero_iff, B.norm_transportedPoint, ← h.norm_Q]; simpa using hb0
  obtain ⟨d, hd, hd1⟩ := hlc b hb0
  obtain ⟨e1, e2⟩ := order_eq_and_coeff_order_eq_of_norm_sub_lt (B.sameGraded_transportedPoint h b hb0)
  exact inv_mem_seriesWithCoeffsIn (hTransportedMemSeries b hb) hWb hd (by rw [e2]; exact hd1)

theorem exists_mul_coeff_order_transportedPoint_eq_one (h : IsAdmissible v U Q c) (hlc : ∀ f : K, f ≠ 0 → ∃ d ∈ R, d * (Q f).coeff (Q f).order = 1)
    (f : K) (hf : f ≠ 0) : ∃ d ∈ R, d * (B.transportedPoint h f).coeff (B.transportedPoint h f).order = 1 := by
  obtain ⟨-, e2⟩ := order_eq_and_coeff_order_eq_of_norm_sub_lt (B.sameGraded_transportedPoint h f hf)
  rw [e2]; exact hlc f hf

theorem mapCoeffsComp_transportedPoint (h : IsAdmissible v U Q c) (hQR : ∀ f, Q f ∈ seriesWithCoeffsIn R) (hcR : ∀ i, c i ∈ seriesWithCoeffsIn R)
    (hUR : (evalAtPoint Q c U)⁻¹ ∈ seriesWithCoeffsIn R)
    (hlc : ∀ f : K, f ≠ 0 → ∃ d ∈ R, d * (Q f).coeff (Q f).order = 1) :
    mapCoeffsComp R φ hφk (B.transportedPoint h) (B.transportedPoint_mem_seriesWithCoeffsIn R h hQR hcR hUR hlc) =
      B.transportedPoint (isAdmissible_mapCoeffsComp R φ hφk h hQR hcR hUR) := AlgHom.ext fun z =>
  B.ringHom_eq_of_eqOn_preimageSubring (φ₁ := (mapCoeffsComp R φ hφk (B.transportedPoint h) (B.transportedPoint_mem_seriesWithCoeffsIn R h hQR hcR hUR hlc) : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ))
    (φ₂ := (B.transportedPoint (isAdmissible_mapCoeffsComp R φ hφk h hQR hcR hUR) : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ)) (fun f hf => by
      change mapCoeffsComp R φ hφk (B.transportedPoint h) _ f = B.transportedPoint _ f
      rw [mapCoeffsComp_apply, B.transportedPoint_of_mem_preimageSubring (isAdmissible_mapCoeffsComp R φ hφk h hQR hcR hUR) f hf,
        ← mapCoeffsOfSubring_evalOnClosure R φ hφk B.adm B.gauss h hQR hcR hUR]
      congr 1
      exact Subtype.ext (B.transportedPoint_of_mem_preimageSubring h f hf)) z

end

end BaseData

end

end Desingularization.SemistableReduction.EquivariantActions.SeriesEvaluationOnClosure
