import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.MoveGaussNorm
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.PushedValuationIsInvariant
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

noncomputable def valueOfFraction (q : PowerSeriesHom k K σ) (η : SeminormPoint k K) (m : ℝ) {A : Subalgebra k K} (hfr : IsFractionSubalgebra A) (x : K) : ℝ :=
  moveGaussNorm q η m (Classical.choose (hfr x)) / moveGaussNorm q η m (Classical.choose (Classical.choose_spec (hfr x)).2)

lemma exists_valueOfFraction_eq_div (q : PowerSeriesHom k K σ) (η : SeminormPoint k K) (m : ℝ) {A : Subalgebra k K} (hfr : IsFractionSubalgebra A) (x : K) :
    ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b ∧ valueOfFraction q η m hfr x = moveGaussNorm q η m a / moveGaussNorm q η m b := by
  obtain ⟨ha, hb⟩ := Classical.choose_spec (hfr x)
  obtain ⟨hb1, hb2, hb3⟩ := Classical.choose_spec hb
  exact ⟨_, ha, _, hb1, hb2, hb3, rfl⟩

lemma moveGaussNorm_zero (q : PowerSeriesHom k K σ) (η : SeminormPoint k K) (m : ℝ) : moveGaussNorm q η m 0 = 0 := by
  unfold moveGaussNorm gaussNorm gaussNormTerm; simp [map_zero, toFun_zero]

namespace PushSetting
variable {q : PowerSeriesHom k K σ} {η : SeminormPoint k K} {A : Subalgebra k K} {h : K} {m : ℝ} (P : PushSetting q η A h m)
include P

lemma valueOfFraction_eq_div (hGaussBoundRules : GaussBoundRules k) [Finite σ] (hfr : IsFractionSubalgebra A) {x a b : K} (ha : a ∈ A) (hb : b ∈ A) (hb0 : b ≠ 0)
    (hx : x = a / b) : valueOfFraction q η m hfr x = moveGaussNorm q η m a / moveGaussNorm q η m b := by
  obtain ⟨a', ha', b', hb', hb0', hx', he⟩ := exists_valueOfFraction_eq_div q η m hfr x
  rw [he]
  have key := (div_eq_div_iff hb0 hb0').1 (hx.symm.trans hx')
  have e := congrArg (moveGaussNorm q η m) key
  rw [P.moveGaussNorm_mul hGaussBoundRules _ _ ha hb', P.moveGaussNorm_mul hGaussBoundRules _ _ ha' hb] at e
  rw [div_eq_div_iff (P.moveGaussNorm_pos b' hb' hb0').ne' (P.moveGaussNorm_pos b hb hb0).ne']
  linarith

lemma valueOfFraction_of_mem (hGaussBoundRules : GaussBoundRules k) [Finite σ] (hfr : IsFractionSubalgebra A) {f : K} (hf : f ∈ A) : valueOfFraction q η m hfr f = moveGaussNorm q η m f := by
  rw [P.valueOfFraction_eq_div hGaussBoundRules hfr hf (Subalgebra.one_mem _) one_ne_zero (div_one f).symm, P.moveGaussNorm_one, div_one]

lemma valueOfFraction_nonneg (hfr : IsFractionSubalgebra A) (x : K) : 0 ≤ valueOfFraction q η m hfr x := by
  obtain ⟨a, ha, b, hb, -, -, he⟩ := exists_valueOfFraction_eq_div q η m hfr x
  rw [he]; exact div_nonneg (le_trans (η.nonneg a) (P.toFun_le_moveGaussNorm a ha)) (le_trans (η.nonneg b) (P.toFun_le_moveGaussNorm b hb))

noncomputable def pushedPoint (hGaussBoundRules : GaussBoundRules k) [Finite σ] (hfr : IsFractionSubalgebra A) : SeminormPoint k K where
  R := ⊤
  v := valueOfFraction q η m hfr
  junk := fun x hx => absurd trivial hx
  nonneg := P.valueOfFraction_nonneg hfr
  one := by rw [P.valueOfFraction_of_mem hGaussBoundRules hfr (Subalgebra.one_mem _), P.moveGaussNorm_one]
  mul := by
    intro x _ y _
    obtain ⟨a, ha, b, hb, hb0, hx, ex⟩ := exists_valueOfFraction_eq_div q η m hfr x
    obtain ⟨a', ha', b', hb', hb0', hy, ey⟩ := exists_valueOfFraction_eq_div q η m hfr y
    rw [ex, ey, P.valueOfFraction_eq_div hGaussBoundRules hfr (A.mul_mem ha ha') (A.mul_mem hb hb') (mul_ne_zero hb0 hb0')
      (by rw [hx, hy]; field_simp), P.moveGaussNorm_mul hGaussBoundRules _ _ ha ha', P.moveGaussNorm_mul hGaussBoundRules _ _ hb hb']
    field_simp
  add := by
    intro x _ y _
    obtain ⟨a, ha, b, hb, hb0, hx, ex⟩ := exists_valueOfFraction_eq_div q η m hfr x
    obtain ⟨a', ha', b', hb', hb0', hy, ey⟩ := exists_valueOfFraction_eq_div q η m hfr y
    have pb := P.moveGaussNorm_pos b hb hb0
    have pb' := P.moveGaussNorm_pos b' hb' hb0'
    rw [ex, ey, P.valueOfFraction_eq_div hGaussBoundRules hfr (A.add_mem (A.mul_mem ha hb') (A.mul_mem ha' hb)) (A.mul_mem hb hb')
      (mul_ne_zero hb0 hb0') (by rw [hx, hy]; field_simp), P.moveGaussNorm_mul hGaussBoundRules _ _ hb hb', div_le_iff₀ (mul_pos pb pb')]
    refine le_trans (P.moveGaussNorm_add_le hGaussBoundRules _ _ (A.mul_mem ha hb') (A.mul_mem ha' hb)) (max_le ?_ ?_)
    · rw [P.moveGaussNorm_mul hGaussBoundRules _ _ ha hb']
      calc moveGaussNorm q η m a * moveGaussNorm q η m b' = moveGaussNorm q η m a / moveGaussNorm q η m b * (moveGaussNorm q η m b * moveGaussNorm q η m b') := by field_simp
        _ ≤ _ := by gcongr; exact le_max_left _ _
    · rw [P.moveGaussNorm_mul hGaussBoundRules _ _ ha' hb]
      calc moveGaussNorm q η m a' * moveGaussNorm q η m b = moveGaussNorm q η m a' / moveGaussNorm q η m b' * (moveGaussNorm q η m b * moveGaussNorm q η m b') := by field_simp
        _ ≤ _ := by gcongr; exact le_max_right _ _
  triv := by
    intro c
    rw [P.valueOfFraction_of_mem hGaussBoundRules hfr (A.algebraMap_mem c)]
    exact P.moveGaussNorm_le_one _ (A.algebraMap_mem c)
  supp := by
    intro x _
    rw [isUnitIn_top_iff, not_not]
    obtain ⟨a, ha, b, hb, hb0, hx, ex⟩ := exists_valueOfFraction_eq_div q η m hfr x
    rw [ex, div_eq_zero_iff, hx, div_eq_zero_iff]
    constructor
    · rintro (e | e)
      · left; by_contra hne; exact (P.moveGaussNorm_pos a ha hne).ne' e
      · exact absurd e (P.moveGaussNorm_pos b hb hb0).ne'
    · rintro (e | e)
      · left; rw [e, moveGaussNorm_zero]
      · exact absurd e hb0

lemma pushedPoint_support (hGaussBoundRules : GaussBoundRules k) [Finite σ] (hfr : IsFractionSubalgebra A) : (P.pushedPoint hGaussBoundRules hfr).R = ⊤ := rfl
lemma pushedPoint_toFun (hGaussBoundRules : GaussBoundRules k) [Finite σ] (hfr : IsFractionSubalgebra A) (x : K) : (P.pushedPoint hGaussBoundRules hfr).v x = valueOfFraction q η m hfr x := rfl

end PushSetting
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.PushedValuationIsInvariant
