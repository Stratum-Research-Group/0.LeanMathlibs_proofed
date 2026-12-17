import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.CommonWittLiftLocalization
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift.CongruentWittLifts

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer MvPolynomial

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
variable {Λ K' : Type u} [CommRing Λ] [Field K'] [Algebra Λ K'] {mm : ℕ} {t : Fin mm → Λ}

theorem constantCoeff_sub_mem_span_of_mk_eq {ξ : WittVector p O} {ϖ : O} (hξ : WittVector.constantCoeff ξ ∈ Ideal.span {ϖ})
    {w w' : WittVector p O} (h : Ideal.Quotient.mk (Ideal.span {ξ}) w = Ideal.Quotient.mk _ w') :
    WittVector.constantCoeff w - WittVector.constantCoeff w' ∈ Ideal.span {ϖ} := by
  rw [Ideal.Quotient.eq] at h
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 h
  rw [← map_sub, ← hd, map_mul]
  exact Ideal.mul_mem_left _ _ hξ

theorem mk_eq_of_wittImage_eq {ξ : WittVector p O} (hξ : IsDistinguished Vp ξ) {a b : WittVector p O} (h : wittImage Vp ξ a = wittImage Vp ξ b) :
    Ideal.Quotient.mk (Ideal.span {ξ}) a = Ideal.Quotient.mk _ b := by
  have : IsDomain (UntiltRing Vp ξ) := (ChartDistanceProperties.untiltFieldIsValued Vp ξ hξ).2.1
  exact IsFractionRing.injective (UntiltRing Vp ξ) (UntiltField Vp ξ) h

def HasCongruentWittLifts (ϖ : O) (P' Q' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ K' t) (f : K') : Prop :=
  ∃ (h1 : f ∈ P'.R) (h2 : f ∈ Q'.R) (wP wQ : WittVector p O), wittImage Vp P'.ξ wP = P'.η ⟨f, h1⟩ ∧
    wittImage Vp Q'.ξ wQ = Q'.η ⟨f, h2⟩ ∧ WittVector.constantCoeff wP - WittVector.constantCoeff wQ ∈ Ideal.span {ϖ}

variable {ϖ : O} {P' Q' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ K' t}

theorem hasCongruentWittLifts_add {f g : K'} (hf : HasCongruentWittLifts ϖ P' Q' f) (hg : HasCongruentWittLifts ϖ P' Q' g) : HasCongruentWittLifts ϖ P' Q' (f + g) := by
  obtain ⟨h1, h2, wP, wQ, eP, eQ, hw⟩ := hf
  obtain ⟨g1, g2, vP, vQ, fP, fQ, hv⟩ := hg
  refine ⟨P'.R.add_mem h1 g1, Q'.R.add_mem h2 g2, wP + vP, wQ + vQ, ?_, ?_, ?_⟩
  · rw [← wittImage_add, eP, fP]; exact (map_add P'.η ⟨f, h1⟩ ⟨g, g1⟩).symm
  · rw [← wittImage_add, eQ, fQ]; exact (map_add Q'.η ⟨f, h2⟩ ⟨g, g2⟩).symm
  · have e : WittVector.constantCoeff (wP + vP) - WittVector.constantCoeff (wQ + vQ) =
        (WittVector.constantCoeff wP - WittVector.constantCoeff wQ) +
          (WittVector.constantCoeff vP - WittVector.constantCoeff vQ) := by
      simp only [map_add]; ring
    rw [e]; exact Ideal.add_mem _ hw hv

theorem hasCongruentWittLifts_mul {f g : K'} (hf : HasCongruentWittLifts ϖ P' Q' f) (hg : HasCongruentWittLifts ϖ P' Q' g) : HasCongruentWittLifts ϖ P' Q' (f * g) := by
  obtain ⟨h1, h2, wP, wQ, eP, eQ, hw⟩ := hf
  obtain ⟨g1, g2, vP, vQ, fP, fQ, hv⟩ := hg
  refine ⟨P'.R.mul_mem h1 g1, Q'.R.mul_mem h2 g2, wP * vP, wQ * vQ, ?_, ?_, ?_⟩
  · rw [← wittImage_mul, eP, fP]; exact (map_mul P'.η ⟨f, h1⟩ ⟨g, g1⟩).symm
  · rw [← wittImage_mul, eQ, fQ]; exact (map_mul Q'.η ⟨f, h2⟩ ⟨g, g2⟩).symm
  · have e : WittVector.constantCoeff (wP * vP) - WittVector.constantCoeff (wQ * vQ) =
        WittVector.constantCoeff wP * (WittVector.constantCoeff vP - WittVector.constantCoeff vQ) +
          (WittVector.constantCoeff wP - WittVector.constantCoeff wQ) * WittVector.constantCoeff vQ := by
      simp only [map_mul]; ring
    rw [e]; exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hv) (Ideal.mul_mem_right _ _ hw)

theorem hasCongruentWittLifts_inv (hP0 : WittVector.constantCoeff P'.ξ ∈ Ideal.span {ϖ})
    (hQ0 : WittVector.constantCoeff Q'.ξ ∈ Ideal.span {ϖ}) {y : K'} (hy : HasCongruentWittLifts ϖ P' Q' y) (hy0 : y ≠ 0)
    (i1 : y⁻¹ ∈ P'.R) (i2 : y⁻¹ ∈ Q'.R) (n1 : untiltFieldNorm Vp P'.ξ (P'.η ⟨y⁻¹, i1⟩) ≤ 1)
    (n2 : untiltFieldNorm Vp Q'.ξ (Q'.η ⟨y⁻¹, i2⟩) ≤ 1) : HasCongruentWittLifts ϖ P' Q' y⁻¹ := by
  obtain ⟨h1, h2, wP, wQ, eP, eQ, hw⟩ := hy
  obtain ⟨vP, fP⟩ := exists_wittImage_eq_of_untiltFieldNorm_le_one P'.dist n1
  obtain ⟨vQ, fQ⟩ := exists_wittImage_eq_of_untiltFieldNorm_le_one Q'.dist n2
  have kP : wittImage Vp P'.ξ (wP * vP) = wittImage Vp P'.ξ 1 := by
    rw [← wittImage_mul, eP, fP, ← map_mul]
    have e1 : (⟨y, h1⟩ * ⟨y⁻¹, i1⟩ : P'.R) = 1 := Subtype.ext (mul_inv_cancel₀ hy0)
    rw [e1, map_one, wittImage, map_one, map_one]
  have kQ : wittImage Vp Q'.ξ (wQ * vQ) = wittImage Vp Q'.ξ 1 := by
    rw [← wittImage_mul, eQ, fQ, ← map_mul]
    have e1 : (⟨y, h2⟩ * ⟨y⁻¹, i2⟩ : Q'.R) = 1 := Subtype.ext (mul_inv_cancel₀ hy0)
    rw [e1, map_one, wittImage, map_one, map_one]
  have mP := constantCoeff_sub_mem_span_of_mk_eq hP0 (mk_eq_of_wittImage_eq P'.dist kP)
  have mQ := constantCoeff_sub_mem_span_of_mk_eq hQ0 (mk_eq_of_wittImage_eq Q'.dist kQ)
  rw [map_mul, map_one] at mP mQ
  refine ⟨i1, i2, vP, vQ, fP, fQ, ?_⟩
  have e : WittVector.constantCoeff vP - WittVector.constantCoeff vQ =
      -(WittVector.constantCoeff vP * WittVector.constantCoeff vQ) *
        (WittVector.constantCoeff wP - WittVector.constantCoeff wQ) +
      WittVector.constantCoeff vQ * (WittVector.constantCoeff wP * WittVector.constantCoeff vP - 1) -
      WittVector.constantCoeff vP * (WittVector.constantCoeff wQ * WittVector.constantCoeff vQ - 1) := by ring
  rw [e]
  exact Ideal.sub_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hw) (Ideal.mul_mem_left _ _ mP))
    (Ideal.mul_mem_left _ _ mQ)

theorem exists_untiltRing_algebraMap_eq_eval (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ K' t) {R : Subalgebra Λ K'} (hc : IsCenter P R) (x : R) :
    ∃ y : UntiltRing Vp P.ξ, algebraMap _ (UntiltField Vp P.ξ) y = P.η (Subalgebra.inclusion hc.1 x) := by
  apply ((ChartDistanceProperties.untiltFieldIsValued Vp _ P.dist).2.2.2.2.2.2 _).1
  have h := (hc.2 x x.2).1
  rw [seminorm_eq_untiltFieldNorm_eval P (hc.1 x.2)] at h
  exact_mod_cast h

noncomputable def centerRingHom (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ K' t) {R : Subalgebra Λ K'} (hc : IsCenter P R) : R →+* UntiltRing Vp P.ξ :=
  have inj : Function.Injective (algebraMap (UntiltRing Vp P.ξ) (UntiltField Vp P.ξ)) := by
    have : IsDomain (UntiltRing Vp P.ξ) := (ChartDistanceProperties.untiltFieldIsValued Vp _ P.dist).2.1
    exact IsFractionRing.injective _ _
  { toFun := fun x => Classical.choose (exists_untiltRing_algebraMap_eq_eval P hc x)
    map_one' := inj (by rw [Classical.choose_spec (exists_untiltRing_algebraMap_eq_eval P hc 1), map_one, map_one, map_one])
    map_mul' := fun x y => inj (by
      rw [Classical.choose_spec (exists_untiltRing_algebraMap_eq_eval P hc (x * y)), map_mul, map_mul, map_mul,
        Classical.choose_spec (exists_untiltRing_algebraMap_eq_eval P hc x), Classical.choose_spec (exists_untiltRing_algebraMap_eq_eval P hc y)])
    map_zero' := inj (by rw [Classical.choose_spec (exists_untiltRing_algebraMap_eq_eval P hc 0), map_zero, map_zero, map_zero])
    map_add' := fun x y => inj (by
      rw [Classical.choose_spec (exists_untiltRing_algebraMap_eq_eval P hc (x + y)), map_add, map_add, map_add,
        Classical.choose_spec (exists_untiltRing_algebraMap_eq_eval P hc x), Classical.choose_spec (exists_untiltRing_algebraMap_eq_eval P hc y)]) }

theorem algebraMap_centerRingHom_eq_eval (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ K' t) {R : Subalgebra Λ K'} (hc : IsCenter P R) (x : R)
    (h : (x : K') ∈ P.R) : algebraMap _ (UntiltField Vp P.ξ) (centerRingHom P hc x) = P.η ⟨x, h⟩ :=
  Classical.choose_spec (exists_untiltRing_algebraMap_eq_eval P hc x)

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] {mm : ℕ} {t : Fin mm → Λ}

theorem untiltRingNorm_centerRingHom_le_of_mem_span {X : UntiltPoint Vp Λ K' t} {R' : Subalgebra Λ K'} (hcX : IsCenter X R') {S : Set K'} {ϖ : O}
    (hS : ∀ s ∈ S, ∃ h : s ∈ X.R, untiltFieldNorm Vp X.ξ (X.η ⟨s, h⟩) ≤ Vp.v ϖ) {J : IdealSheaf Λ K'} (hJ : J R' = spanIn R' S) :
    ∀ x ∈ Ideal.span {x : R' | (x : K') ∈ J R'}, untiltRingNorm Vp X.ξ (centerRingHom X hcX x) ≤ Vp.v ϖ := by
  have hCy := ChartDistanceProperties.untiltFieldIsValued Vp X.ξ X.dist
  let φ : R' →+* UntiltField Vp X.ξ := X.η.comp (Subalgebra.inclusion hcX.1)
  have nO : ∀ x : R', untiltRingNorm Vp X.ξ (centerRingHom X hcX x) = untiltFieldNorm Vp X.ξ (φ x) := fun x => by
    rw [← hCy.2.2.2.2.2.1, algebraMap_centerRingHom_eq_eval X hcX x (hcX.1 x.2)]; rfl
  have le1 : ∀ x : R', untiltFieldNorm Vp X.ξ (φ x) ≤ 1 := fun x => untiltFieldNorm_eval_le_one_of_isCenter hcX x.2 (hcX.1 x.2)
  have hspan : ∀ y ∈ Submodule.span R' S, ∃ h : y ∈ X.R, untiltFieldNorm Vp X.ξ (X.η ⟨y, h⟩) ≤ Vp.v ϖ := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => exact hS y hy
    | zero =>
      refine ⟨zero_mem _, ?_⟩
      rw [show (⟨0, zero_mem _⟩ : X.R) = 0 from rfl, map_zero, (hCy.2.2.2.2.1 0).2 rfl]; positivity
    | add y w _ _ h1 h2 =>
      obtain ⟨a1, b1⟩ := h1
      obtain ⟨a2, b2⟩ := h2
      refine ⟨add_mem a1 a2, ?_⟩
      rw [show (⟨y + w, add_mem a1 a2⟩ : X.R) = ⟨y, a1⟩ + ⟨w, a2⟩ from rfl, map_add]
      exact (untiltFieldNorm_add_le_max X.dist _ _).trans (max_le b1 b2)
    | smul r y _ h =>
      obtain ⟨a1, b1⟩ := h
      have hr : (r : K') ∈ X.R := hcX.1 r.2
      have e : r • y = (r : K') * y := Subalgebra.smul_def r y
      have hm : r • y ∈ X.R := by rw [e]; exact X.R.mul_mem hr a1
      refine ⟨hm, ?_⟩
      have e2 : (⟨r • y, hm⟩ : X.R) = ⟨(r : K'), hr⟩ * ⟨y, a1⟩ := Subtype.ext e
      rw [e2, map_mul, untiltFieldNorm_mul X.dist]
      calc _ ≤ 1 * Vp.v ϖ := mul_le_mul' (untiltFieldNorm_eval_le_one_of_isCenter hcX r.2 hr) b1
        _ = Vp.v ϖ := one_mul _
  intro x hx
  rw [nO]
  induction hx using Submodule.span_induction with
  | mem x hx =>
    have hx' : (x : K') ∈ Submodule.span R' S := by
      have h := hx
      simp only [Set.mem_ofPred_eq, hJ] at h
      exact h
    obtain ⟨h, hb⟩ := hspan _ hx'
    exact hb
  | zero => rw [map_zero, (hCy.2.2.2.2.1 0).2 rfl]; positivity
  | add x y _ _ h1 h2 => rw [map_add]; exact (untiltFieldNorm_add_le_max X.dist _ _).trans (max_le h1 h2)
  | smul r x _ h =>
    rw [smul_eq_mul, map_mul, untiltFieldNorm_mul X.dist]
    calc _ ≤ 1 * Vp.v ϖ := mul_le_mul' (le1 r) h
      _ = Vp.v ϖ := one_mul _
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift.CongruentWittLifts
