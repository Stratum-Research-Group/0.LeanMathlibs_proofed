import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuedFieldExtensions.SeparatingElement
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.BlockTriangularJacobian
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.FirstOrderDerivations
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

section

theorem completeSpace_of_sphericallyComplete {F : Type*} [PseudoMetricSpace F] (h : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete F) :
    CompleteSpace F := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  choose M hM using fun n : ℕ => Metric.cauchySeq_iff'.1 hu (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨z, hz⟩ := h (Set.range fun n : ℕ => (u (M n), 1 / ((n : ℝ) + 1))) (Set.range_nonempty _) (by
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
    exact ⟨u (max (M n) (M m)), (hM n _ (le_max_left _ _)).le, (hM m _ (le_max_right _ _)).le⟩)
  refine ⟨z, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨M n, fun m hm => ?_⟩
  have h1 := hM n m hm
  have h2 : dist z (u (M n)) ≤ 1 / ((n : ℝ) + 1) := Set.mem_iInter₂.1 hz _ ⟨n, rfl⟩
  have := dist_triangle_right (u m) z (u (M n))
  linarith

variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_eq_of_sub_lt {x y : P} (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  have h1 : ‖x‖ ≤ max ‖x - y‖ ‖y‖ := by
    simpa using IsUltrametricDist.norm_add_le_max (x - y) y
  have h2 : ‖y‖ ≤ max ‖y - x‖ ‖x‖ := by
    simpa using IsUltrametricDist.norm_add_le_max (y - x) x
  rw [norm_sub_rev] at h2
  have a1 : ‖x‖ ≤ ‖y‖ := h1.trans (max_le h.le le_rfl)
  have a2 : ‖y‖ ≤ ‖x‖ := by
    rcases le_max_iff.1 h2 with h5 | h5
    · linarith
    · exact h5
  exact le_antisymm a1 a2

lemma isometry_of_mem {k : Type u} [Field k] [Algebra k P] {g : P ≃ₐ[k] P} (hg : MemValueGroup g) (x : P) :
    ‖g x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · rw [hx, map_zero]
  · exact norm_eq_of_sub_lt (hg x hx)

theorem transfer_of_large_index {k Q : Type u} [Field k] [Algebra k P] [NormedField Q]
    (hP : LargeAction k P) (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) (hac : IsAlgClosed Q)
    (hsph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete Q) (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : Q, ‖a‖ = r) :
    @LargeAction k Q _ _ (i.comp (algebraMap k P)).toAlgebra := by
  letI : Algebra k Q := (i.comp (algebraMap k P)).toAlgebra
  exact Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ValuedExtension.valued_extension_map hP i hi (fun _ => rfl) hac hsph honto

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

lemma constantCoeff_jacobian (F : Fin j → GlobalFrames.series j P) :
    constantCoeff (GlobalFrames.jacobian F) = (Matrix.of fun a b => coeff (Finsupp.single b 1) (F a)).det := by
  unfold GlobalFrames.jacobian
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp [coeff_one_eq_sum]

lemma eval_jacobian [CompleteSpace P] (F : Fin j → GlobalFrames.series j P) (hF : ∀ x, IsBounded (F x))
    {a : Fin j → P} (ha : GlobalFrames.IsInDomain a) :
    evalAt a (GlobalFrames.jacobian F) = (Matrix.of fun x b => evalAt a (pairing b (F x))).det := by
  let M : Matrix (Fin j) (Fin j) (SeriesComposition.bounded (Fin j) P) :=
    Matrix.of fun x b => ⟨pairing b (F x), SeriesComposition.isBounded_pderiv (hF x) b⟩
  have h1 : GlobalFrames.jacobian F = (SeriesComposition.bounded (Fin j) P).val M.det := by
    rw [AlgHom.map_det]; rfl
  have h2 : evalAt a (GlobalFrames.jacobian F) = SeriesComposition.evalHom a ha M.det := by rw [h1]; rfl
  rw [h2, AlgHom.map_det]; rfl

end

section
variable {n j : ℕ} (hj : j ≤ n) {P : Type u} [NormedField P]

lemma coeff_single_evalSndZero (f : MvPowerSeries (Fin n) P) (b : Fin j) :
    coeff (Finsupp.single b 1) (killCompl (embedding hj) f) = coeff (Finsupp.single (embedding hj b) 1) f := by
  rw [coeff_killCompl, Finsupp.embDomain_single]

lemma constantCoeff_evalSndZero (f : MvPowerSeries (Fin n) P) :
    constantCoeff (killCompl (embedding hj) f) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_killCompl, Finsupp.embDomain_zero,
    coeff_zero_eq_constantCoeff_apply]

lemma coeff_single_rename (f : GlobalFrames.series j P) (b : Fin n) :
    coeff (Finsupp.single b 1) (rename (embedding hj) f) =
      if h : (b : ℕ) < j then coeff (Finsupp.single ⟨b, h⟩ 1) f else 0 := by
  split_ifs with h
  · have hb : b = embedding hj ⟨b, h⟩ := rfl
    have hB : IsInBall (j := j) (Finsupp.single b 1) := by
      intro x hx
      rw [Finsupp.single_apply, if_neg]
      rintro rfl; omega
    rw [coeff_rename_of_mem_range hj _ hB]
    have : unitPart hj (Finsupp.single b 1) = Finsupp.single ⟨b, h⟩ 1 := by
      conv_lhs => rw [hb]
      exact fstBlock_single hj _ 1
    rw [this]
  · apply coeff_rename_of_not_mem_range hj
    intro hB
    have := hB b (not_lt.1 h)
    simp at this

end
end Desingularization.SemistableReduction.RegularModels.HullDynamics.FirstOrderDerivations
