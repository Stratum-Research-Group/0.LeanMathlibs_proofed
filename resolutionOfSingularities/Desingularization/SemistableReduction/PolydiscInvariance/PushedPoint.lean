import Desingularization.SemistableReduction.PolydiscInvariance.PushData
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.FamiliesPreservePushedValuation
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

lemma isUnitIn_mul {R : Subalgebra k K} {x y : K} (hx : Desingularization.LogRegularModels.IsUnitIn R x) (hy : Desingularization.LogRegularModels.IsUnitIn R y) : Desingularization.LogRegularModels.IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

lemma isUnitIn_inv {R : Subalgebra k K} {x : K} (hx : Desingularization.LogRegularModels.IsUnitIn R x) : Desingularization.LogRegularModels.IsUnitIn R x⁻¹ :=
  ⟨hx.2.2, inv_ne_zero hx.2.1, by rw [inv_inv]; exact hx.1⟩

noncomputable def valueOfFraction (q : SeriesAlgHom k K σ) (η : Desingularization.LogRegularModels.SeminormPoint k K) (m : ℝ) {A : Subalgebra k K} (hfr : SpansFractionField A) (x : K) : ℝ :=
  gaussNormAtRadius q η m (Classical.choose (hfr x)) / gaussNormAtRadius q η m (Classical.choose (Classical.choose_spec (hfr x)).2)

lemma exists_valueOfFraction_eq_div (q : SeriesAlgHom k K σ) (η : Desingularization.LogRegularModels.SeminormPoint k K) (m : ℝ) {A : Subalgebra k K} (hfr : SpansFractionField A) (x : K) :
    ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b ∧ valueOfFraction q η m hfr x = gaussNormAtRadius q η m a / gaussNormAtRadius q η m b := by
  obtain ⟨ha, hb⟩ := Classical.choose_spec (hfr x)
  obtain ⟨hb1, hb2, hb3⟩ := Classical.choose_spec hb
  exact ⟨_, ha, _, hb1, hb2, hb3, rfl⟩

lemma gaussNormAtRadius_zero (q : SeriesAlgHom k K σ) (η : Desingularization.LogRegularModels.SeminormPoint k K) (m : ℝ) : gaussNormAtRadius q η m 0 = 0 := by
  unfold gaussNormAtRadius gaussNorm gaussNormTerm; simp [map_zero, toFun_zero]

namespace PushData
variable {q : SeriesAlgHom k K σ} {η : Desingularization.LogRegularModels.SeminormPoint k K} {A : Subalgebra k K} {h : K} {m : ℝ} (P : PushData q η A h m)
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
  rw [he]; exact div_nonneg (le_trans (η.nonneg a) (P.toFun_le_gaussNormAtRadius a ha)) (le_trans (η.nonneg b) (P.toFun_le_gaussNormAtRadius b hb))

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

end PushData
end Desingularization.SemistableReduction.CubeTranslations.FamiliesPreservePushedValuation
