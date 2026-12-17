import Desingularization.LogResolution.FFiniteResolution.GroundChange.SeparablePairsTrivialNorm
import Desingularization.LogResolution.FFiniteResolution.GroundChange.IsometricAutomorphismMoving
import Desingularization.LogResolution.UniformizationStates.IsometricAmalgamation
open Polynomial

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
namespace ResidualIndependence.GaussNormRatFunc

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

noncomputable def gaussNormPoly (r : ℝ) (p : (Polynomial Ω)) : ℝ := p.gaussNorm (NormedField.toAbsoluteValue Ω) r

theorem isNonarchimedean_toAbsoluteValue : IsNonarchimedean (NormedField.toAbsoluteValue Ω) := fun a b =>
  IsUltrametricDist.norm_add_le_max a b

theorem gaussNormPoly_mul {r : ℝ} (hr : 0 < r) (p q : (Polynomial Ω)) : gaussNormPoly r (p * q) = gaussNormPoly r p * gaussNormPoly r q :=
  Polynomial.gaussNorm_mul isNonarchimedean_toAbsoluteValue hr p q

theorem gaussNormPoly_nonneg {r : ℝ} (hr : 0 < r) (p : (Polynomial Ω)) : 0 ≤ gaussNormPoly r p := p.gaussNorm_nonneg _ hr.le

theorem gaussNormPoly_pos {r : ℝ} (hr : 0 < r) {p : (Polynomial Ω)} (hp : p ≠ 0) : 0 < gaussNormPoly r p := by
  refine lt_of_le_of_ne (gaussNormPoly_nonneg hr p) (Ne.symm fun h => hp ?_)
  exact (Polynomial.gaussNorm_eq_zero_iff (NormedField.toAbsoluteValue Ω) p
    (fun x hx => norm_eq_zero.1 hx) hr).1 h

theorem gaussNormPoly_one {r : ℝ} : gaussNormPoly r (1 : (Polynomial Ω)) = 1 := by
  unfold gaussNormPoly
  rw [← Polynomial.C_1, Polynomial.gaussNorm_C]
  exact norm_one

theorem gaussNormPoly_eq_iSup_coeff {r : ℝ} (hr : 0 < r) (p : (Polynomial Ω)) (m : ℕ) (hm : ∀ j, m ≤ j → p.coeff j = 0) :
    gaussNormPoly r p = ⨆ i : Fin m, ‖p.coeff i‖ * r ^ (i : ℕ) := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := Polynomial.exists_eq_gaussNorm (NormedField.toAbsoluteValue Ω) r p
    unfold gaussNormPoly
    rw [hi]
    by_cases h : i < m
    · exact le_ciSup_of_le (Set.finite_range _).bddAbove ⟨i, h⟩ le_rfl
    · rw [hm i (not_lt.1 h), map_zero, zero_mul]
      exact Real.iSup_nonneg fun _ => by positivity
  · exact Real.iSup_le (fun i => p.le_gaussNorm (NormedField.toAbsoluteValue Ω) hr.le i) (gaussNormPoly_nonneg hr p)

theorem coeff_sum_C_mul_X_pow_fin (m : ℕ) (g : Fin m → Ω) (j : ℕ) :
    (∑ i : Fin m, C (g i) * X ^ (i : ℕ)).coeff j = if h : j < m then g ⟨j, h⟩ else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j, h⟩]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro e
      exact hb (Fin.ext e.symm)
    · simp
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg]
    intro e
    exact h (e ▸ i.2)

theorem gaussNormPoly_sum_C_mul_X_pow {r : ℝ} (hr : 0 < r) (m : ℕ) (g : Fin m → Ω) :
    gaussNormPoly r (∑ i : Fin m, C (g i) * X ^ (i : ℕ)) = ⨆ i : Fin m, ‖g i‖ * r ^ (i : ℕ) := by
  rw [gaussNormPoly_eq_iSup_coeff hr _ m (fun j hj => by rw [coeff_sum_C_mul_X_pow_fin, dif_neg (by omega)])]
  exact iSup_congr fun i => by rw [coeff_sum_C_mul_X_pow_fin, dif_pos i.2]

noncomputable def gaussNormRatFunc (r : ℝ) (f : RatFunc Ω) : ℝ := gaussNormPoly r f.num / gaussNormPoly r f.denom

theorem gaussNormRatFunc_div {r : ℝ} (hr : 0 < r) (p q : (Polynomial Ω)) (hq : q ≠ 0) :
    gaussNormRatFunc r (algebraMap (Polynomial Ω) (RatFunc Ω) p / algebraMap _ _ q) = gaussNormPoly r p / gaussNormPoly r q := by
  have h := (RatFunc.num_mul_eq_mul_denom_iff
    (x := algebraMap (Polynomial Ω) (RatFunc Ω) p / algebraMap _ _ q) hq).2 rfl
  have h2 := congrArg (gaussNormPoly r) h
  rw [gaussNormPoly_mul hr, gaussNormPoly_mul hr] at h2
  have hd := gaussNormPoly_pos hr (RatFunc.denom_ne_zero (algebraMap (Polynomial Ω) (RatFunc Ω) p / algebraMap _ _ q))
  have hq' := gaussNormPoly_pos hr hq
  unfold gaussNormRatFunc
  rw [div_eq_div_iff hd.ne' hq'.ne']
  exact h2

theorem gaussNormRatFunc_algebraMap {r : ℝ} (hr : 0 < r) (p : (Polynomial Ω)) : gaussNormRatFunc r (algebraMap (Polynomial Ω) (RatFunc Ω) p) = gaussNormPoly r p := by
  have e : algebraMap (Polynomial Ω) (RatFunc Ω) p = algebraMap (Polynomial Ω) (RatFunc Ω) p / algebraMap (Polynomial Ω) (RatFunc Ω) 1 := by
    rw [map_one, div_one]
  rw [e, gaussNormRatFunc_div hr _ _ one_ne_zero, gaussNormPoly_one, div_one]

theorem gaussNormRatFunc_nonneg {r : ℝ} (hr : 0 < r) (f : RatFunc Ω) : 0 ≤ gaussNormRatFunc r f :=
  div_nonneg (gaussNormPoly_nonneg hr _) (gaussNormPoly_nonneg hr _)

theorem gaussNormRatFunc_eq_zero_iff {r : ℝ} (hr : 0 < r) (f : RatFunc Ω) : gaussNormRatFunc r f = 0 ↔ f = 0 := by
  unfold gaussNormRatFunc
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · by_contra hf
      exact (gaussNormPoly_pos hr (RatFunc.num_eq_zero_iff.not.2 hf)).ne' h
    · exact absurd h (gaussNormPoly_pos hr (RatFunc.denom_ne_zero f)).ne'
  · rintro rfl
    left
    rw [RatFunc.num_zero]
    unfold gaussNormPoly
    exact Polynomial.gaussNorm_zero _ _

theorem gaussNormRatFunc_mul {r : ℝ} (hr : 0 < r) (f g : RatFunc Ω) : gaussNormRatFunc r (f * g) = gaussNormRatFunc r f * gaussNormRatFunc r g := by
  have e : f * g = algebraMap (Polynomial Ω) (RatFunc Ω) (f.num * g.num) / algebraMap _ _ (f.denom * g.denom) := by
    rw [map_mul, map_mul, ← div_mul_div_comm, RatFunc.num_div_denom, RatFunc.num_div_denom]
  rw [e, gaussNormRatFunc_div hr _ _ (mul_ne_zero f.denom_ne_zero g.denom_ne_zero), gaussNormPoly_mul hr, gaussNormPoly_mul hr,
    mul_div_mul_comm]
  rfl

theorem gaussNormRatFunc_add_le {r : ℝ} (hr : 0 < r) (f g : RatFunc Ω) : gaussNormRatFunc r (f + g) ≤ max (gaussNormRatFunc r f) (gaussNormRatFunc r g) := by
  have e : f + g = algebraMap (Polynomial Ω) (RatFunc Ω) (f.num * g.denom + f.denom * g.num) /
      algebraMap _ _ (f.denom * g.denom) := by
    conv_lhs => rw [← RatFunc.num_div_denom f, ← RatFunc.num_div_denom g]
    rw [div_add_div _ _ (RatFunc.algebraMap_ne_zero f.denom_ne_zero)
      (RatFunc.algebraMap_ne_zero g.denom_ne_zero)]
    simp only [map_add, map_mul]
  have hdf := gaussNormPoly_pos hr f.denom_ne_zero
  have hdg := gaussNormPoly_pos hr g.denom_ne_zero
  rw [e, gaussNormRatFunc_div hr _ _ (mul_ne_zero f.denom_ne_zero g.denom_ne_zero), gaussNormPoly_mul hr,
    div_le_iff₀ (mul_pos hdf hdg)]
  have hle : gaussNormPoly r (f.num * g.denom + f.denom * g.num) ≤
      max (gaussNormPoly r (f.num * g.denom)) (gaussNormPoly r (f.denom * g.num)) :=
    Polynomial.isNonarchimedean_gaussNorm (NormedField.toAbsoluteValue Ω) isNonarchimedean_toAbsoluteValue hr.le _ _
  rw [gaussNormPoly_mul hr, gaussNormPoly_mul hr] at hle
  refine hle.trans (max_le ?_ ?_)
  · calc gaussNormPoly r f.num * gaussNormPoly r g.denom = (gaussNormPoly r f.num / gaussNormPoly r f.denom) * (gaussNormPoly r f.denom * gaussNormPoly r g.denom) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · calc gaussNormPoly r f.denom * gaussNormPoly r g.num = (gaussNormPoly r g.num / gaussNormPoly r g.denom) * (gaussNormPoly r f.denom * gaussNormPoly r g.denom) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

noncomputable def gaussAbsoluteValue (r : ℝ) (hr : 0 < r) : AbsoluteValue (RatFunc Ω) ℝ where
  toFun := gaussNormRatFunc r
  map_mul' := gaussNormRatFunc_mul hr
  nonneg' := gaussNormRatFunc_nonneg hr
  eq_zero' := gaussNormRatFunc_eq_zero_iff hr
  add_le' f g := (gaussNormRatFunc_add_le hr f g).trans (max_le_add_of_nonneg (gaussNormRatFunc_nonneg hr f) (gaussNormRatFunc_nonneg hr g))

end

theorem exists_isometric_extension_gauss_element (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] {r : ℝ} (hr : 0 < r) :
    ∃ (E : Type u) (_ : NormedField E) (_ : IsUltrametricDist E) (c : Ω →+* E) (X : E),
      (∀ a, ‖c a‖ = ‖a‖) ∧
      ∀ (m : ℕ) (g : Fin m → Ω), ‖∑ i, c (g i) * X ^ (i : ℕ)‖ = ⨆ i, ‖g i‖ * r ^ (i : ℕ) := by
  have e : ∀ (m : ℕ) (g : Fin m → Ω), ∑ i : Fin m, ((algebraMap (Polynomial Ω) (RatFunc Ω)).comp Polynomial.C) (g i) *
      (algebraMap (Polynomial Ω) (RatFunc Ω) Polynomial.X) ^ (i : ℕ) =
      algebraMap (Polynomial Ω) (RatFunc Ω) (∑ i : Fin m, Polynomial.C (g i) * Polynomial.X ^ (i : ℕ)) := by
    intro m g
    simp only [map_sum, map_mul, map_pow, RingHom.comp_apply]
  let _ : NormedField (RatFunc Ω) := (gaussAbsoluteValue r hr).toNormedField
  have hn : ∀ f : RatFunc Ω, ‖f‖ = gaussNormRatFunc r f := fun f => rfl
  have : IsUltrametricDist (RatFunc Ω) :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun f g => gaussNormRatFunc_add_le hr f g
  refine ⟨RatFunc Ω, inferInstance, inferInstance, (algebraMap (Polynomial Ω) (RatFunc Ω)).comp Polynomial.C,
    algebraMap (Polynomial Ω) (RatFunc Ω) Polynomial.X, fun a => ?_, fun m g => ?_⟩
  · rw [hn, RingHom.comp_apply, gaussNormRatFunc_algebraMap hr]
    unfold gaussNormPoly
    rw [Polynomial.gaussNorm_C]
    rfl
  · rw [e, hn, gaussNormRatFunc_algebraMap hr]
    exact gaussNormPoly_sum_C_mul_X_pow hr m g

theorem exists_ratFunc_ringHom_extend {K : Type*} [Field K] {L : Type*} [Field L] (φ : (Polynomial K) →+* L) (hφ : ∀ Q, Q ≠ 0 → φ Q ≠ 0) :
    ∃ g : RatFunc K →+* L, ∀ Q, g (algebraMap (Polynomial K) (RatFunc K) Q) = φ Q :=
  ⟨RatFunc.liftRingHom φ (fun Q hQ => mem_nonZeroDivisors_of_ne_zero (hφ Q (nonZeroDivisors.ne_zero hQ))),
    fun Q => Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence.MaximalValuedFieldIsometry.liftRingHom_algebraMap _ _ Q⟩

theorem norm_eq_of_norm_algebraMap_eq {K : Type*} [Field K] {A B : Type*} [NormedField A] [NormedField B]
    (f : RatFunc K →+* A) (g : RatFunc K →+* B)
    (h : ∀ Q, ‖f (algebraMap (Polynomial K) (RatFunc K) Q)‖ = ‖g (algebraMap (Polynomial K) (RatFunc K) Q)‖) (x : RatFunc K) :
    ‖f x‖ = ‖g x‖ := by
  rw [← RatFunc.num_div_denom x, map_div₀, map_div₀, norm_div, norm_div, h, h]

end ResidualIndependence.GaussNormRatFunc

open Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence.GaussNormRatFunc in
theorem isometricEmbeddingPair_extends_gauss : IsometricEmbeddingPairExtendsGauss.{u} := by
  intro P _ _ K' T hT0 hT1 hG Ω _ _ ι₁ ι₂ hι
  classical
  obtain ⟨E, _, _, c, X, hc, hX⟩ := exists_isometric_extension_gauss_element Ω hT0
  have hexpP : ∀ Q : (Polynomial K'), Q.eval₂ K'.subtype T =
      ∑ i : Fin (Q.natDegree + 1), ((Q.coeff i : K') : P) * T ^ (i : ℕ) := by
    intro Q
    rw [Polynomial.eval₂_eq_sum_range,
      ← Fin.sum_univ_eq_sum_range (fun i => K'.subtype (Q.coeff i) * T ^ i)]
    rfl
  have hexpE : ∀ (ι : K' →+* Ω) (Q : (Polynomial K')), Q.eval₂ (c.comp ι) X =
      ∑ i : Fin (Q.natDegree + 1), c (ι (Q.coeff i)) * X ^ (i : ℕ) := by
    intro ι Q
    rw [Polynomial.eval₂_eq_sum_range,
      ← Fin.sum_univ_eq_sum_range (fun i => (c.comp ι) (Q.coeff i) * X ^ i)]
    rfl
  have hnP : ∀ Q : (Polynomial K'), ‖Q.eval₂ K'.subtype T‖ =
      ⨆ i : Fin (Q.natDegree + 1), ‖((Q.coeff i : K') : P)‖ * ‖T‖ ^ (i : ℕ) := fun Q => by
    rw [hexpP]
    exact hG _ (fun i => Q.coeff i)
  have hnE : ∀ ι : K' →+* Ω, (∀ x, ‖ι x‖ = ‖x‖) → ∀ Q : (Polynomial K'),
      ‖Q.eval₂ (c.comp ι) X‖ = ‖Q.eval₂ K'.subtype T‖ := by
    intro ι hι' Q
    rw [hexpE, hX, hnP]
    exact iSup_congr fun i => by rw [hι']; rfl
  have hpos : ∀ Q : (Polynomial K'), Q ≠ 0 → Q.eval₂ K'.subtype T ≠ 0 := by
    intro Q hQ h0
    have h1 := hnP Q
    rw [h0, norm_zero] at h1
    have h2 := le_ciSup (Set.finite_range
      (fun i : Fin (Q.natDegree + 1) => ‖((Q.coeff i : K') : P)‖ * ‖T‖ ^ (i : ℕ))).bddAbove
      (⟨Q.natDegree, Nat.lt_succ_self _⟩ : Fin (Q.natDegree + 1))
    rw [← h1] at h2
    have h3 : 0 < ‖((Q.coeff Q.natDegree : K') : P)‖ :=
      norm_pos_iff.2 (by rw [Ne, ZeroMemClass.coe_eq_zero]; exact Polynomial.leadingCoeff_ne_zero.2 hQ)
    have h4 : 0 < ‖((Q.coeff Q.natDegree : K') : P)‖ * ‖T‖ ^ Q.natDegree := mul_pos h3 (pow_pos hT0 _)
    simp only at h2
    linarith
  have hposE : ∀ ι : K' →+* Ω, (∀ x, ‖ι x‖ = ‖x‖) → ∀ Q : (Polynomial K'), Q ≠ 0 → Q.eval₂ (c.comp ι) X ≠ 0 := by
    intro ι hι' Q hQ h0
    have := hnE ι hι' Q
    rw [h0, norm_zero] at this
    exact hpos Q hQ (norm_eq_zero.1 this.symm)
  have hι₁ : ∀ x, ‖ι₁ x‖ = ‖x‖ := fun x => (hι x).1
  have hι₂ : ∀ x, ‖ι₂ x‖ = ‖x‖ := fun x => (hι x).2
  obtain ⟨gP, hgP⟩ := exists_ratFunc_ringHom_extend (Polynomial.eval₂RingHom K'.subtype T) hpos
  obtain ⟨ψ₁, hψ₁⟩ := exists_ratFunc_ringHom_extend (Polynomial.eval₂RingHom (c.comp ι₁) X) (hposE ι₁ hι₁)
  obtain ⟨ψ₂, hψ₂⟩ := exists_ratFunc_ringHom_extend (Polynomial.eval₂RingHom (c.comp ι₂) X) (hposE ι₂ hι₂)
  have hn1 : ∀ y, ‖ψ₁ y‖ = ‖gP y‖ := norm_eq_of_norm_algebraMap_eq ψ₁ gP fun Q => by
    rw [hψ₁, hgP]; exact hnE ι₁ hι₁ Q
  have hn2 : ∀ y, ‖ψ₂ y‖ = ‖gP y‖ := norm_eq_of_norm_algebraMap_eq ψ₂ gP fun Q => by
    rw [hψ₂, hgP]; exact hnE ι₂ hι₂ Q
  have yC : ∀ x : K', ∃ y, gP y = (x : P) ∧ ψ₁ y = c (ι₁ x) ∧ ψ₂ y = c (ι₂ x) := fun x =>
    ⟨algebraMap (Polynomial K') (RatFunc K') (Polynomial.C x), by
      refine ⟨?_, ?_, ?_⟩ <;>
      simp only [hgP, hψ₁, hψ₂, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.comp_apply] <;> rfl⟩
  have yX : ∃ y, gP y = T ∧ ψ₁ y = X ∧ ψ₂ y = X :=
    ⟨algebraMap (Polynomial K') (RatFunc K') Polynomial.X, by
      simp only [hgP, hψ₁, hψ₂, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, and_self]⟩
  let _ : NormedField (RatFunc K') := NormedField.induced (RatFunc K') P gP gP.injective
  obtain ⟨S1, _, _, _, _, a1, b1, ha1, hb1, hab1⟩ :=
    Desingularization.LogResolution.AlgClosedValuedFields.amalgamationProperty.{u} (RatFunc K') P E gP ψ₁ (fun y => ⟨rfl, hn1 y⟩)
  obtain ⟨S2, _, _, _, _, a2, b2, ha2, hb2, hab2⟩ :=
    Desingularization.LogResolution.AlgClosedValuedFields.amalgamationProperty.{u} (RatFunc K') P E gP ψ₂ (fun y => ⟨rfl, hn2 y⟩)
  obtain ⟨S, _, _, _, _, h1, h2, hh1, hh2, hh⟩ :=
    Desingularization.LogResolution.AlgClosedValuedFields.amalgamationProperty.{u} E S1 S2 b1 b2 (fun y => ⟨hb1 y, hb2 y⟩)
  obtain ⟨Q, _, _, hQ, κ, hκ⟩ := Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence.MaximalValuedFieldIsometry.exists_isMaximalValuedField_isometry S
  have hb : ∀ z, h1 (b1 z) = h2 (b2 z) := fun z => RingHom.congr_fun hh z
  refine ⟨Q, inferInstance, inferInstance, κ.comp (h1.comp (b1.comp c)), κ.comp (h1.comp a1),
    κ.comp (h2.comp a2), hQ, fun x => ?_, fun x => ⟨?_, ?_⟩, fun x => ⟨?_, ?_⟩, ?_⟩
  · simp only [RingHom.comp_apply, hκ, hh1, hb1, hc]
  · simp only [RingHom.comp_apply, hκ, hh1, ha1]
  · simp only [RingHom.comp_apply, hκ, hh2, ha2]
  · obtain ⟨y, hy, hy1, -⟩ := yC x
    have := RingHom.congr_fun hab1 y
    simp only [RingHom.comp_apply, hy, hy1] at this
    simp only [RingHom.comp_apply, this]
  · obtain ⟨y, hy, -, hy2⟩ := yC x
    have := RingHom.congr_fun hab2 y
    simp only [RingHom.comp_apply, hy, hy2] at this
    simp only [RingHom.comp_apply, this, hb]
  · obtain ⟨y, hy, hy1, hy2⟩ := yX
    have e1 := RingHom.congr_fun hab1 y
    have e2 := RingHom.congr_fun hab2 y
    simp only [RingHom.comp_apply, hy, hy1, hy2] at e1 e2
    simp only [RingHom.comp_apply, e1, e2, hb]

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
