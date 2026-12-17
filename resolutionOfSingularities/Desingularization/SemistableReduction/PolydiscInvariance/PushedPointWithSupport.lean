import Desingularization.SemistableReduction.PolydiscInvariance.PushDataWithSupport
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.BallGaussPointProperties
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.CubeTranslations.FamiliesPreservePushedValuation
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

namespace PushDataWithSupport
variable {q : SeriesAlgHom k K σ} {η : Desingularization.LogRegularModels.SeminormPoint k K} {A : Subalgebra k K} {h : K} {m : ℝ} (P : PushDataWithSupport q η A h m)
include P

lemma valueOfFraction_eq_div (hWeightedBoundProperties : WeightedBoundProperties k) [Finite σ] (hfr : SpansFractionField A) {x a b : K} (ha : a ∈ A) (hb : b ∈ A) (hb0 : b ≠ 0)
    (hx : x = a / b) : valueOfFraction q η m hfr x = gaussNormAtRadius q η m a / gaussNormAtRadius q η m b := by
  obtain ⟨a', ha', b', hb', hb0', hx', he⟩ := exists_valueOfFraction_eq_div q η m hfr x
  rw [he]
  have key := (div_eq_div_iff hb0 hb0').1 (hx.symm.trans hx')
  have e := congrArg (gaussNormAtRadius q η m) key
  rw [P.gaussNormAtRadius_mul hWeightedBoundProperties _ _ ha hb', P.gaussNormAtRadius_mul hWeightedBoundProperties _ _ ha' hb] at e
  rw [div_eq_div_iff (P.gaussNormAtRadius_pos b' hb' hb0').ne' (P.gaussNormAtRadius_pos b hb hb0).ne']
  linarith

lemma valueOfFraction_eq_gaussNormAtRadius (hWeightedBoundProperties : WeightedBoundProperties k) [Finite σ] (hfr : SpansFractionField A) {f : K} (hf : f ∈ A) : valueOfFraction q η m hfr f = gaussNormAtRadius q η m f := by
  rw [P.valueOfFraction_eq_div hWeightedBoundProperties hfr hf (Subalgebra.one_mem _) one_ne_zero (div_one f).symm, P.gaussNormAtRadius_one, div_one]

lemma valueOfFraction_nonneg (hfr : SpansFractionField A) (x : K) : 0 ≤ valueOfFraction q η m hfr x := by
  obtain ⟨a, ha, b, hb, -, -, he⟩ := exists_valueOfFraction_eq_div q η m hfr x
  rw [he]
  exact div_nonneg (le_trans (η.nonneg a) (P.toFun_le_gaussNormAtRadius a ha)) (le_trans (η.nonneg b) (P.toFun_le_gaussNormAtRadius b hb))

noncomputable def pushedPoint (hWeightedBoundProperties : WeightedBoundProperties k) [Finite σ] (hfr : SpansFractionField A) : Desingularization.LogRegularModels.SeminormPoint k K where
  R := ⊤
  v := valueOfFraction q η m hfr
  junk := fun x hx => absurd trivial hx
  nonneg := P.valueOfFraction_nonneg hfr
  one := by rw [P.valueOfFraction_eq_gaussNormAtRadius hWeightedBoundProperties hfr (Subalgebra.one_mem _), P.gaussNormAtRadius_one]
  mul := by
    intro x _ y _
    obtain ⟨a, ha, b, hb, hb0, hx, ex⟩ := exists_valueOfFraction_eq_div q η m hfr x
    obtain ⟨a', ha', b', hb', hb0', hy, ey⟩ := exists_valueOfFraction_eq_div q η m hfr y
    rw [ex, ey, P.valueOfFraction_eq_div hWeightedBoundProperties hfr (A.mul_mem ha ha') (A.mul_mem hb hb') (mul_ne_zero hb0 hb0')
      (by rw [hx, hy]; field_simp), P.gaussNormAtRadius_mul hWeightedBoundProperties _ _ ha ha', P.gaussNormAtRadius_mul hWeightedBoundProperties _ _ hb hb']
    field_simp
  add := by
    intro x _ y _
    obtain ⟨a, ha, b, hb, hb0, hx, ex⟩ := exists_valueOfFraction_eq_div q η m hfr x
    obtain ⟨a', ha', b', hb', hb0', hy, ey⟩ := exists_valueOfFraction_eq_div q η m hfr y
    have pb := P.gaussNormAtRadius_pos b hb hb0
    have pb' := P.gaussNormAtRadius_pos b' hb' hb0'
    rw [ex, ey, P.valueOfFraction_eq_div hWeightedBoundProperties hfr (A.add_mem (A.mul_mem ha hb') (A.mul_mem ha' hb)) (A.mul_mem hb hb')
      (mul_ne_zero hb0 hb0') (by rw [hx, hy]; field_simp), P.gaussNormAtRadius_mul hWeightedBoundProperties _ _ hb hb', div_le_iff₀ (mul_pos pb pb')]
    refine le_trans (P.gaussNormAtRadius_add_le hWeightedBoundProperties _ _ (A.mul_mem ha hb') (A.mul_mem ha' hb)) (max_le ?_ ?_)
    · rw [P.gaussNormAtRadius_mul hWeightedBoundProperties _ _ ha hb']
      calc gaussNormAtRadius q η m a * gaussNormAtRadius q η m b' = gaussNormAtRadius q η m a / gaussNormAtRadius q η m b * (gaussNormAtRadius q η m b * gaussNormAtRadius q η m b') := by field_simp
        _ ≤ _ := by gcongr; exact le_max_left _ _
    · rw [P.gaussNormAtRadius_mul hWeightedBoundProperties _ _ ha' hb]
      calc gaussNormAtRadius q η m a' * gaussNormAtRadius q η m b = gaussNormAtRadius q η m a' / gaussNormAtRadius q η m b' * (gaussNormAtRadius q η m b * gaussNormAtRadius q η m b') := by field_simp
        _ ≤ _ := by gcongr; exact le_max_right _ _
  triv := by
    intro c
    rw [P.valueOfFraction_eq_gaussNormAtRadius hWeightedBoundProperties hfr (A.algebraMap_mem c)]
    exact P.gaussNormAtRadius_le_one _ (A.algebraMap_mem c)
  supp := by
    intro x _
    rw [isUnitIn_top_iff, not_not]
    obtain ⟨a, ha, b, hb, hb0, hx, ex⟩ := exists_valueOfFraction_eq_div q η m hfr x
    rw [ex, div_eq_zero_iff, hx, div_eq_zero_iff]
    constructor
    · rintro (e | e)
      · left; by_contra hne; exact (P.gaussNormAtRadius_pos a ha hne).ne' e
      · exact absurd e (P.gaussNormAtRadius_pos b hb hb0).ne'
    · rintro (e | e)
      · left; rw [e, gaussNormAtRadius_zero]
      · exact absurd e hb0

lemma pushedPoint_ring (hWeightedBoundProperties : WeightedBoundProperties k) [Finite σ] (hfr : SpansFractionField A) : (P.pushedPoint hWeightedBoundProperties hfr).R = ⊤ := rfl

lemma pushedPoint_toFun (hWeightedBoundProperties : WeightedBoundProperties k) [Finite σ] (hfr : SpansFractionField A) (x : K) : (P.pushedPoint hWeightedBoundProperties hfr).v x = valueOfFraction q η m hfr x := rfl

lemma isBoundedOnPolydisc_coeff_series (hWeightedBoundProperties : WeightedBoundProperties k) (hA : CoeffSpanProperties k) (hB : DeformationExtensionProperties k) [Fintype σ] {x : σ → K} {ε : σ → Bool} (hb : IsCoordinateBall k q x ε)
    (f : K) (hf : f ∈ A) (e : σ →₀ ℕ) :
    IsBoundedOnPolydisc η (fun _ => m) (q (coeff e (q f))) (gaussNormAtRadius q η m f / m ^ Finsupp.degree e) := by
  have hρ : ∀ j : σ ⊕ σ, 0 ≤ Sum.elim (fun _ : σ => m) (fun _ : σ => m) j := fun j => by
    cases j <;> exact P.m0.le
  have s := hWeightedBoundProperties.subst (c := groupLaw ε) P.radius_nonneg hρ (P.isBoundedOnPolydisc_gaussNormAtRadius f hf)
    (fun i => ⟨constantCoeff_groupLaw ε i, isBoundedOnPolydisc_groupLaw hWeightedBoundProperties P.m0.le P.radius_le_one ε i⟩)
  rw [← compExpand_eq_subst_groupLaw hA hB q x ε hb f] at s
  have := (hWeightedBoundProperties.dbl_iff (w := η) (ρ := fun _ : σ => m) (ρ' := fun _ : σ => m) q q).1 s
  refine ⟨fun d => (this d e).1, fun d => ?_⟩
  have hpos : 0 < m ^ Finsupp.degree e := pow_pos P.m0 _
  rw [le_div_iff₀ hpos, ← radiusPow_const]
  exact (this d e).2

lemma valueOfFraction_eq_gaussNorm (hWeightedBoundProperties : WeightedBoundProperties k) [Finite σ] (hfr : SpansFractionField A) (g : K) (n : ℕ) (hn : h ^ n * g ∈ A) {t : ℝ}
    (hb : IsBoundedOnPolydisc η (fun _ => m) (q g) t) : valueOfFraction q η m hfr g = Desingularization.SemistableReduction.CubeTranslations.FamiliesPreservePushedValuation.gaussNorm η (fun _ => m) (q g) := by
  have hn0 : h ^ n ≠ 0 := pow_ne_zero _ P.h_ne_zero
  have hhA : h ^ n ∈ A := A.pow_mem P.hA n
  rw [P.valueOfFraction_eq_div hWeightedBoundProperties hfr hn hhA hn0 (by field_simp)]
  have e : gaussNormAtRadius q η m (h ^ n * g) = gaussNormAtRadius q η m (h ^ n) * Desingularization.SemistableReduction.CubeTranslations.FamiliesPreservePushedValuation.gaussNorm η (fun _ => m) (q g) := by
    unfold gaussNormAtRadius
    rw [map_mul]
    exact gaussNorm_mul hWeightedBoundProperties P.radius_nonneg (P.isBoundedOnPolydisc_one _ hhA) hb
  rw [e]
  field_simp [(P.gaussNormAtRadius_pos _ hhA hn0).ne']

lemma isBoundedOnPolydisc_pushedPoint (hWeightedBoundProperties : WeightedBoundProperties k) (hA : CoeffSpanProperties k) (hB : DeformationExtensionProperties k) [Fintype σ] {x : σ → K} {ε : σ → Bool} (hb : IsCoordinateBall k q x ε)
    (hfr : SpansFractionField A) (f : K) (hf : f ∈ A) : IsBoundedOnPolydisc (P.pushedPoint hWeightedBoundProperties hfr) (fun _ => m) (q f) ((P.pushedPoint hWeightedBoundProperties hfr).v f) := by
  refine ⟨fun d => trivial, fun e => ?_⟩
  rw [pushedPoint_toFun, pushedPoint_toFun, P.valueOfFraction_eq_gaussNormAtRadius hWeightedBoundProperties hfr hf]
  have bc := P.isBoundedOnPolydisc_coeff_series hWeightedBoundProperties hA hB hb f hf e
  rw [P.valueOfFraction_eq_gaussNorm hWeightedBoundProperties hfr _ _ (P.pow_degree_mul_coeff_mem f hf e) bc, radiusPow_const]
  have hpos : 0 < m ^ Finsupp.degree e := pow_pos P.m0 _
  have := gaussNorm_le_of_isBoundedOnPolydisc bc
  rw [le_div_iff₀ hpos] at this
  exact this

lemma isInvariantUnderPolydisc_pushedPoint (hWeightedBoundProperties : WeightedBoundProperties k) (hA : CoeffSpanProperties k) (hB : DeformationExtensionProperties k) [Fintype σ] {x : σ → K} {ε : σ → Bool} (hb : IsCoordinateBall k q x ε)
    (hfr : SpansFractionField A) : IsInvariantUnderPolydisc (P.pushedPoint hWeightedBoundProperties hfr) (fun _ => m) q := by
  refine hWeightedBoundProperties.frac q P.radius_nonneg hb.1 ⟨fun _ _ => trivial, fun x' _ => ?_⟩ (P.isBoundedOnPolydisc_pushedPoint hWeightedBoundProperties hA hB hb hfr)
  obtain ⟨a, ha, b, hb', hb0, hx⟩ := hfr x'
  exact ⟨a, ha, b, hb', (isUnitIn_top_iff (k := k) b).2 hb0, hx⟩

end PushDataWithSupport
end Desingularization.SemistableReduction.CubeTranslations.BallGaussPointProperties
