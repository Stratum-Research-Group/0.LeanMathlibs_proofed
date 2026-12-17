import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.ProductChartPresentations.GradedSectionHypotheses
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

namespace FormallyUnramifiedAway

variable {kb Kb KY : Type u} [Field kb] [Field Kb] [Algebra kb Kb] [Field KY] [Algebra kb KY] {N1 : ℕ}
  (ib : Kb →ₐ[kb] KY) (β : Fin N1 → KY) (Rb : Subalgebra kb Kb)

theorem evalMap_eq_eval₂Hom (P : MvPolynomial (Fin N1) Rb) :
    evalPoly ib β P = MvPolynomial.eval₂Hom (ib.toRingHom.comp Rb.val.toRingHom) β P := by
  simp [evalPoly, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]

theorem evalMap_mul (P Q : MvPolynomial (Fin N1) Rb) : evalPoly ib β (P * Q) = evalPoly ib β P * evalPoly ib β Q := by
  rw [evalMap_eq_eval₂Hom, evalMap_eq_eval₂Hom, evalMap_eq_eval₂Hom, map_mul]

theorem evalMap_mem_prodChart (h : KY) (P : MvPolynomial (Fin N1) Rb) : evalPoly ib β P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β Rb h := by
  rw [evalMap_eq_eval₂Hom]
  induction P using MvPolynomial.induction_on with
  | C a => exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨a, a.2, by simp⟩))
  | add P Q hP hQ => rw [map_add]; exact add_mem hP hQ
  | mul_X P n hP =>
    rw [map_mul]
    exact mul_mem hP (Algebra.subset_adjoin (Or.inl (Or.inr ⟨n, by simp⟩)))

theorem evalMap_ne_zero (hind : AlgebraicIndependent ib.fieldRange β) (P : MvPolynomial (Fin N1) Rb) (hP : P ≠ 0) :
    evalPoly ib β P ≠ 0 := by
  set φ : Rb →+* KY := ib.toRingHom.comp Rb.val.toRingHom with hφ
  set Φ : MvPolynomial (Fin N1) Rb →+* KY := MvPolynomial.eval₂Hom φ β with hΦ
  let ψ : Rb →+* ib.fieldRange := φ.codRestrict ib.fieldRange (fun x => (AlgHom.mem_fieldRange).2 ⟨x, rfl⟩)
  have hψ : Function.Injective ψ := by
    intro x y hxy
    have := congrArg Subtype.val hxy
    exact Subtype.ext (ib.toRingHom.injective this)
  have hΦψ : ∀ P, Φ P = MvPolynomial.aeval (R := ib.fieldRange) β (MvPolynomial.map ψ P) := by
    intro P
    simp only [hΦ, MvPolynomial.coe_eval₂Hom, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    rfl
  have hinj : Function.Injective Φ := by
    intro P Q hPQ
    rw [hΦψ, hΦψ] at hPQ
    exact MvPolynomial.map_injective ψ hψ (hind hPQ)
  rw [evalMap_eq_eval₂Hom]
  exact (map_ne_zero_iff Φ hinj).2 hP

theorem prodChart_le_prodChart_mul (hind : AlgebraicIndependent ib.fieldRange β) (H₁ F : MvPolynomial (Fin N1) Rb) (hHF : H₁ * F ≠ 0) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β Rb (evalPoly ib β H₁) ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β Rb (evalPoly ib β (H₁ * F)) := by
  have hgF0 : evalPoly ib β F ≠ 0 := evalMap_ne_zero ib β Rb hind F (right_ne_zero_of_mul hHF)
  refine Algebra.adjoin_le ?_
  rintro x ((hx | hx) | hx)
  · exact Algebra.subset_adjoin (Or.inl (Or.inl hx))
  · exact Algebra.subset_adjoin (Or.inl (Or.inr hx))
  · rw [Set.mem_singleton_iff] at hx
    subst hx
    have : (evalPoly ib β H₁)⁻¹ = evalPoly ib β F * (evalPoly ib β (H₁ * F))⁻¹ := by
      rw [evalMap_mul, mul_inv, mul_comm (evalPoly ib β H₁)⁻¹, ← mul_assoc, mul_inv_cancel₀ hgF0, one_mul]
    rw [this]
    exact mul_mem (evalMap_mem_prodChart ib β Rb _ F) (Algebra.subset_adjoin (Or.inr rfl))

theorem inv_mul_pow_one_eq_inv_pow (g gF fv : KY) (k : ℕ) (_hg : g ≠ 0) (hgF : gF ≠ 0) (hfv : fv * g ^ k = gF) :
    (g * gF)⁻¹ * fv ^ 1 = g⁻¹ ^ (k + 1) := by
  have hfv0 : fv ≠ 0 := by rintro rfl; rw [zero_mul] at hfv; exact hgF hfv.symm
  rw [← hfv, pow_one, inv_pow, pow_succ, mul_inv, mul_inv, mul_comm fv⁻¹, ← mul_assoc, mul_assoc _ fv⁻¹ fv,
    inv_mul_cancel₀ hfv0, mul_one, mul_comm]
  exact (mul_inv _ _).symm

theorem mul_pow_succ_mul_inv_eq_one (g gF fv : KY) (k : ℕ) (hg : g ≠ 0) (hgF : gF ≠ 0) (hfv : fv * g ^ k = gF) :
    fv * (g ^ (k + 1) * (g * gF)⁻¹) = 1 := by
  rw [← hfv, pow_succ]
  have hfv0 : fv ≠ 0 := by rintro rfl; rw [zero_mul] at hfv; exact hgF hfv.symm
  field_simp

theorem exists_mul_pow_mem_prodChart_of_mem_prodChart_mul (hind : AlgebraicIndependent ib.fieldRange β) (H₁ F : MvPolynomial (Fin N1) Rb) (hHF : H₁ * F ≠ 0)
    (k : ℕ) (f : KY) (hf : f * evalPoly ib β H₁ ^ k = evalPoly ib β F) (hfA : f ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β Rb (evalPoly ib β H₁)) :
    ∀ y ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β Rb (evalPoly ib β (H₁ * F)),
      ∃ n : ℕ, ∃ a ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β Rb (evalPoly ib β H₁), y * f ^ n = a := by
  have hg₁0 : evalPoly ib β H₁ ≠ 0 := evalMap_ne_zero ib β Rb hind H₁ (left_ne_zero_of_mul hHF)
  have hg₁A : (evalPoly ib β H₁)⁻¹ ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β Rb (evalPoly ib β H₁) := Algebra.subset_adjoin (Or.inr rfl)
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with (hx | hx) | hx
    · exact ⟨0, x, Algebra.subset_adjoin (Or.inl (Or.inl hx)), by simp⟩
    · exact ⟨0, x, Algebra.subset_adjoin (Or.inl (Or.inr hx)), by simp⟩
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      refine ⟨1, (evalPoly ib β H₁)⁻¹ ^ (k + 1), pow_mem hg₁A _, ?_⟩
      rw [evalMap_mul]
      exact inv_mul_pow_one_eq_inv_pow _ _ _ k hg₁0 (evalMap_ne_zero ib β Rb hind F (right_ne_zero_of_mul hHF)) hf
  | algebraMap c => exact ⟨0, algebraMap kb KY c, Subalgebra.algebraMap_mem _ c, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, a, ha, hxa⟩ := hx
    obtain ⟨m, b, hb, hyb⟩ := hy
    refine ⟨n + m, a * f ^ m + b * f ^ n,
      add_mem (mul_mem ha (pow_mem hfA _)) (mul_mem hb (pow_mem hfA _)), ?_⟩
    rw [← hxa, ← hyb, pow_add]
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨n, a, ha, hxa⟩ := hx
    obtain ⟨m, b, hb, hyb⟩ := hy
    refine ⟨n + m, a * b, mul_mem ha hb, ?_⟩
    rw [← hxa, ← hyb, pow_add]
    ring

theorem formallyUnramified_aeval_of_away {A₁ A : Subalgebra kb KY} (hle : A₁ ≤ A) (f : A₁) (b : A) (hfb : (f : KY) * b = 1)
    (hfrac : ∀ y ∈ A, ∃ n : ℕ, ∃ a ∈ A₁, y * (f : KY) ^ n = a) {σ : Type} (z₁ : σ → A₁) (z : σ → A)
    (hz : ∀ a, (z₁ a : KY) = z a)
    (hunr : ((algebraMap _ (Localization.Away f)).comp (MvPolynomial.aeval (R := ℤ) z₁).toRingHom).FormallyUnramified) :
    (MvPolynomial.aeval (R := ℤ) z).toRingHom.FormallyUnramified := by
  have h1 : (Subalgebra.inclusion hle).toRingHom f * b = 1 := Subtype.ext hfb
  have hu : IsUnit ((Subalgebra.inclusion hle).toRingHom f) := ⟨⟨_, b, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
  have hf0 : (f : KY) ≠ 0 := by
    intro h; rw [h, zero_mul] at hfb; exact zero_ne_one hfb
  set e' := IsLocalization.Away.lift (S := Localization.Away f) f hu with he'
  have he : ∀ a, e' (algebraMap _ _ a) = (Subalgebra.inclusion hle).toRingHom a := fun a =>
    IsLocalization.Away.lift_eq f hu a
  have hsurj : Function.Surjective e' := by
    rintro ⟨y, hy⟩
    obtain ⟨n, a, ha, hya⟩ := hfrac y hy
    refine ⟨IsLocalization.mk' (Localization.Away f) (⟨a, ha⟩ : A₁) (⟨f ^ n, n, rfl⟩ : Submonoid.powers f), ?_⟩
    have hmk := congrArg (fun t => ((e' t : A) : KY))
      (IsLocalization.mk'_spec (Localization.Away f) (⟨a, ha⟩ : A₁) (⟨f ^ n, n, rfl⟩ : Submonoid.powers f))
    simp only [map_mul, he, Subalgebra.coe_mul] at hmk
    apply Subtype.ext
    refine mul_right_cancel₀ (pow_ne_zero n hf0) (hmk.trans (Eq.trans ?_ hya.symm))
    rfl
  have hcomp : (MvPolynomial.aeval (R := ℤ) z).toRingHom =
      e'.comp ((algebraMap _ (Localization.Away f)).comp (MvPolynomial.aeval (R := ℤ) z₁).toRingHom) := by
    refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) ?_
    · intro a
      apply Subtype.ext
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, he]
      exact (hz a).symm
  rw [hcomp]
  exact RingHom.FormallyUnramified.comp hunr (RingHom.FormallyUnramified.of_surjective hsurj)

end FormallyUnramifiedAway

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure.FormallyUnramifiedAway in
theorem formallyUnramified_prodChart : FormallyUnramifiedOfAwayProductChart.{u} := by
  intro kb Kb KY _ _ _ _ _ N1 ib β Rb H₁ F k f σ _ z₁ z hind hHF hf hz hunr
  have hg₁0 : evalPoly ib β H₁ ≠ 0 := evalMap_ne_zero ib β Rb hind H₁ (left_ne_zero_of_mul hHF)
  have hgF0 : evalPoly ib β F ≠ 0 := evalMap_ne_zero ib β Rb hind F (right_ne_zero_of_mul hHF)
  refine formallyUnramified_aeval_of_away (prodChart_le_prodChart_mul ib β Rb hind H₁ F hHF) f
    ⟨evalPoly ib β H₁ ^ (k + 1) * (evalPoly ib β (H₁ * F))⁻¹,
      mul_mem (pow_mem (prodChart_le_prodChart_mul ib β Rb hind H₁ F hHF (evalMap_mem_prodChart ib β Rb _ H₁)) _)
        (Algebra.subset_adjoin (Or.inr rfl))⟩ ?_ (exists_mul_pow_mem_prodChart_of_mem_prodChart_mul ib β Rb hind H₁ F hHF k f hf f.2) z₁ z hz hunr
  show (f : KY) * (evalPoly ib β H₁ ^ (k + 1) * (evalPoly ib β (H₁ * F))⁻¹) = 1
  rw [evalMap_mul]
  exact mul_pow_succ_mul_inv_eq_one _ _ _ k hg₁0 hgF0 hf

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure
