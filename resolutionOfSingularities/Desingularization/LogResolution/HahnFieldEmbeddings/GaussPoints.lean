import Desingularization.LogResolution.HahnFieldEmbeddings.ClosureEvaluation
open Set MvPolynomial

namespace Desingularization.LogResolution.AdditiveWords.LetterSetup

open Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation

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

theorem order_eq_and_leadingCoeff_eq_of_norm_sub_lt {κ : Type*} [Field κ] {x y : Desingularization.AbsorbingWords.RealHahnSeries κ} (h : ‖x - y‖ < ‖y‖) :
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

structure GaussBase where
  P₀ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ
  c₀ : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ
  adm : IsAdmissible v U P₀ c₀
  gauss : Desingularization.AbsorbingWords.IsGaussPoint P₀ c₀
  W₀ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ
  sg : Desingularization.AbsorbingWords.SameGraded P₀ W₀
  frac : ∀ z : K, ∃ a b : K, W₀ a ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U P₀ c₀ adm.evalAt_ne_zero) ∧ W₀ b ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U P₀ c₀ adm.evalAt_ne_zero) ∧
    b ≠ 0 ∧ z = a / b

namespace GaussBase
variable {k κ v U} (B : GaussBase k κ v U)

noncomputable abbrev closureSubring : Subring (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U B.P₀ B.c₀ B.adm.evalAt_ne_zero)

noncomputable def preimageClosure : Subring K := B.closureSubring.comap (B.W₀ : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ)

noncomputable instance instIsFractionRingPreimageClosure : IsFractionRing B.preimageClosure K :=
  isFractionRing_of_forall_eq_div _ fun z => by
  obtain ⟨a, b, ha, hb, hb0, rfl⟩ := B.frac z
  exact ⟨a, ha, b, hb, hb0, rfl⟩

variable {Q Q₁ Q₂ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {c c₁ c₂ : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ}

noncomputable def closureEvalComp (h : IsAdmissible v U Q c) : B.preimageClosure →+* Desingularization.AbsorbingWords.RealHahnSeries κ :=
  (closureEval B.adm B.gauss h).comp ((B.W₀ : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ).restrict B.preimageClosure B.closureSubring fun _ hx => hx)

theorem closureEvalComp_apply (h : IsAdmissible v U Q c) (f : B.preimageClosure) :
    B.closureEvalComp h f = closureEval B.adm B.gauss h ⟨B.W₀ f, f.2⟩ := rfl

theorem norm_closureEvalComp_sub_lt (h : IsAdmissible v U Q c) (f : B.preimageClosure) (hf : (f : K) ≠ 0) :
    ‖B.closureEvalComp h f - Q f‖ < ‖Q f‖ := by
  have e := closureEval_algHom_apply B.adm B.gauss h (f : K)
  calc ‖B.closureEvalComp h f - Q f‖ = ‖closureEval B.adm B.gauss h (⟨B.W₀ f, f.2⟩ - ⟨B.P₀ f, apply_mem_rangeClosure B.adm _⟩)‖ := by
        rw [map_sub, e]; rfl
    _ ≤ ‖B.W₀ f - B.P₀ f‖ := norm_closureEval_le B.adm B.gauss h _
    _ < ‖B.P₀ f‖ := B.sg f hf
    _ = ‖Q f‖ := by rw [h.norm_Q, B.adm.norm_Q]

theorem closureEvalComp_injective (h : IsAdmissible v U Q c) : Function.Injective (B.closureEvalComp h) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra h0
  have h0' : (f : K) ≠ 0 := fun e => h0 (Subtype.ext e)
  have := B.norm_closureEvalComp_sub_lt h f h0'
  rw [hf, zero_sub, norm_neg] at this
  exact lt_irrefl _ this

theorem algebraMap_mem_preimageClosure (a : k) : algebraMap k K a ∈ B.preimageClosure := by
  change B.W₀ (algebraMap k K a) ∈ B.closureSubring
  rw [AlgHom.commutes, ← B.P₀.commutes]
  exact apply_mem_rangeClosure B.adm _

noncomputable def pointOf (h : IsAdmissible v U Q c) : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ :=
  { IsFractionRing.lift (B.closureEvalComp_injective h) with
    commutes' := fun a => by
      change IsFractionRing.lift (B.closureEvalComp_injective h) (algebraMap B.preimageClosure K ⟨_, B.algebraMap_mem_preimageClosure a⟩) = _
      rw [IsFractionRing.lift_algebraMap, closureEvalComp_apply]
      have e : (⟨B.W₀ (algebraMap k K a), B.algebraMap_mem_preimageClosure a⟩ : B.closureSubring) =
          ⟨B.P₀ (algebraMap k K a), apply_mem_rangeClosure B.adm _⟩ :=
        Subtype.ext (show B.W₀ (algebraMap k K a) = B.P₀ (algebraMap k K a) by
          rw [AlgHom.commutes, AlgHom.commutes])
      rw [e, closureEval_algHom_apply, AlgHom.commutes] }

theorem pointOf_eq_closureEval_of_mem (h : IsAdmissible v U Q c) (f : K) (hf : f ∈ B.preimageClosure) :
    B.pointOf h f = closureEval B.adm B.gauss h ⟨B.W₀ f, hf⟩ :=
  IsFractionRing.lift_algebraMap (B.closureEvalComp_injective h) ⟨f, hf⟩

theorem ringHom_eq_of_eqOn_preimageClosure {φ₁ φ₂ : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ} (hφ : ∀ f ∈ B.preimageClosure, φ₁ f = φ₂ f) (z : K) : φ₁ z = φ₂ z := by
  obtain ⟨a, b, ha, hb, -, rfl⟩ := B.frac z
  rw [map_div₀, map_div₀, hφ a ha, hφ b hb]

theorem sameGraded_pointOf (h : IsAdmissible v U Q c) : Desingularization.AbsorbingWords.SameGraded Q (B.pointOf h) := fun z hz => by
  obtain ⟨a, b, ha, hb, hb0, rfl⟩ := B.frac z
  have ha0 : a ≠ 0 := by rintro rfl; exact hz (zero_div b)
  rw [map_div₀, map_div₀]
  refine norm_div_sub_div_lt_of_norm_sub_lt ?_ ?_
  · rw [B.pointOf_eq_closureEval_of_mem h a ha]; exact B.norm_closureEvalComp_sub_lt h ⟨a, ha⟩ ha0
  · rw [B.pointOf_eq_closureEval_of_mem h b hb]; exact B.norm_closureEvalComp_sub_lt h ⟨b, hb⟩ hb0

theorem norm_pointOf (h : IsAdmissible v U Q c) (f : K) : ‖B.pointOf h f‖ = v f :=
  ((B.sameGraded_pointOf h).norm_eq f).trans (h.norm_Q f)

theorem norm_pointOf_sub_le (h₁ : IsAdmissible v U Q₁ c₁) (h₂ : IsAdmissible v U Q₂ c₂) {θ : ℝ} (hθ : 0 ≤ θ)
    (hQ : ∀ f, ‖Q₁ f - Q₂ f‖ ≤ θ * v f) (hc : ∀ i, ‖c₁ i - c₂ i‖ ≤ θ) (z : K) :
    ‖B.pointOf h₁ z - B.pointOf h₂ z‖ ≤ θ * ‖B.pointOf h₂ z‖ := by
  have key : ∀ f ∈ B.preimageClosure, ‖B.pointOf h₁ f - B.pointOf h₂ f‖ ≤ θ * ‖B.pointOf h₂ f‖ := fun f hf => by
    have e1 := B.pointOf_eq_closureEval_of_mem h₁ f hf
    have e2 := B.pointOf_eq_closureEval_of_mem h₂ f hf
    have hn : ‖B.pointOf h₂ f‖ = ‖B.W₀ f‖ := by rw [B.norm_pointOf, ← B.adm.norm_Q, B.sg.norm_eq]
    calc ‖B.pointOf h₁ f - B.pointOf h₂ f‖ = ‖closureEval B.adm B.gauss h₁ ⟨B.W₀ f, hf⟩ -
          closureEval B.adm B.gauss h₂ ⟨B.W₀ f, hf⟩‖ := by rw [e1, e2]
      _ ≤ θ * ‖B.W₀ f‖ := norm_closureEval_sub_le B.adm B.gauss h₁ h₂ hθ hQ hc ⟨B.W₀ f, hf⟩
      _ = θ * ‖B.pointOf h₂ f‖ := by rw [hn]
  obtain ⟨a, b, ha, hb, -, rfl⟩ := B.frac z
  simp only [map_div₀]
  exact norm_div_sub_div_le_of_norm_sub_le hθ (key a ha) (key b hb) (by rw [B.norm_pointOf, B.norm_pointOf])

theorem pointOf_isAdmissible_eq_endPoint : B.pointOf B.adm = B.W₀ := AlgHom.ext fun z =>
  B.ringHom_eq_of_eqOn_preimageClosure (φ₁ := (B.pointOf B.adm : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ)) (φ₂ := (B.W₀ : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ))
    (fun f hf => by
      change B.pointOf B.adm f = B.W₀ f
      rw [B.pointOf_eq_closureEval_of_mem B.adm f hf, closureEval_self]) z

theorem comp_pointOf (h : IsAdmissible v U Q c) (γ : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hγ : ∀ x, ‖γ x‖ = ‖x‖) :
    (γ : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp (B.pointOf h) = B.pointOf (isAdmissible_comp_algEquiv γ hγ h) := AlgHom.ext fun z =>
  B.ringHom_eq_of_eqOn_preimageClosure (φ₁ := ((γ : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp (B.pointOf h) : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ))
    (φ₂ := (B.pointOf (isAdmissible_comp_algEquiv γ hγ h) : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ))
    (fun f hf => by
      change γ (B.pointOf h f) = B.pointOf (isAdmissible_comp_algEquiv γ hγ h) f
      rw [B.pointOf_eq_closureEval_of_mem h f hf, B.pointOf_eq_closureEval_of_mem _ f hf, algEquiv_closureEval_eq _ _ _ γ hγ]) z

section
variable (R : Subring κ) (φ : R →+* κ)
  (hφk : ∀ a : k, ∃ hm : algebraMap k κ a ∈ R, φ ⟨_, hm⟩ = algebraMap k κ a)

theorem pointOf_mem_coeffSubring (h : IsAdmissible v U Q c) (hQR : ∀ f, Q f ∈ coeffSubring R) (hcR : ∀ i, c i ∈ coeffSubring R)
    (hUR : (evalAt Q c U)⁻¹ ∈ coeffSubring R)
    (hlc : ∀ f : K, f ≠ 0 → ∃ d ∈ R, d * (Q f).coeff (Q f).order = 1) (z : K) :
    B.pointOf h z ∈ coeffSubring R := by
  have hTransportedMemSeries : ∀ f ∈ B.preimageClosure, B.pointOf h f ∈ coeffSubring R := fun f hf => by
    rw [B.pointOf_eq_closureEval_of_mem h f hf]; exact closureEval_mem_coeffSubring R B.adm B.gauss h hQR hcR hUR _
  obtain ⟨a, b, ha, hb, hb0, rfl⟩ := B.frac z
  rw [map_div₀, div_eq_mul_inv]
  refine (coeffSubring R).mul_mem (hTransportedMemSeries a ha) ?_
  have hWb : B.pointOf h b ≠ 0 := by
    rw [← norm_ne_zero_iff, B.norm_pointOf, ← h.norm_Q]; simpa using hb0
  obtain ⟨d, hd, hd1⟩ := hlc b hb0
  obtain ⟨e1, e2⟩ := order_eq_and_leadingCoeff_eq_of_norm_sub_lt (B.sameGraded_pointOf h b hb0)
  exact inv_mem_coeffSubring (hTransportedMemSeries b hb) hWb hd (by rw [e2]; exact hd1)

theorem exists_mul_leadingCoeff_pointOf_eq_one (h : IsAdmissible v U Q c) (hlc : ∀ f : K, f ≠ 0 → ∃ d ∈ R, d * (Q f).coeff (Q f).order = 1)
    (f : K) (hf : f ≠ 0) : ∃ d ∈ R, d * (B.pointOf h f).coeff (B.pointOf h f).order = 1 := by
  obtain ⟨-, e2⟩ := order_eq_and_leadingCoeff_eq_of_norm_sub_lt (B.sameGraded_pointOf h f hf)
  rw [e2]; exact hlc f hf

theorem mapCoeffsComp_pointOf (h : IsAdmissible v U Q c) (hQR : ∀ f, Q f ∈ coeffSubring R) (hcR : ∀ i, c i ∈ coeffSubring R)
    (hUR : (evalAt Q c U)⁻¹ ∈ coeffSubring R)
    (hlc : ∀ f : K, f ≠ 0 → ∃ d ∈ R, d * (Q f).coeff (Q f).order = 1) :
    mapCoeffsComp R φ hφk (B.pointOf h) (B.pointOf_mem_coeffSubring R h hQR hcR hUR hlc) =
      B.pointOf (isAdmissible_mapCoeffs R φ hφk h hQR hcR hUR) := AlgHom.ext fun z =>
  B.ringHom_eq_of_eqOn_preimageClosure (φ₁ := (mapCoeffsComp R φ hφk (B.pointOf h) (B.pointOf_mem_coeffSubring R h hQR hcR hUR hlc) : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ))
    (φ₂ := (B.pointOf (isAdmissible_mapCoeffs R φ hφk h hQR hcR hUR) : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ)) (fun f hf => by
      change mapCoeffsComp R φ hφk (B.pointOf h) _ f = B.pointOf _ f
      rw [mapCoeffsComp_apply, B.pointOf_eq_closureEval_of_mem (isAdmissible_mapCoeffs R φ hφk h hQR hcR hUR) f hf,
        ← mapCoeffs_closureEval R φ hφk B.adm B.gauss h hQR hcR hUR]
      congr 1
      exact Subtype.ext (B.pointOf_eq_closureEval_of_mem h f hf)) z

end

end GaussBase

end

end Desingularization.LogResolution.AdditiveWords.LetterSetup
