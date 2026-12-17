import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.QuotientTowers
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.RescaledEquationSystem
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberExtension
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  [NormedField Q] [IsUltrametricDist Q] {σ : Type} [Finite σ] [LinearOrder σ]

lemma monomial_map (i : P →+* Q) (a : σ → P) (I : σ →₀ ℕ) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial (fun m => i (a m)) I = i (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial a I) := by
  simp [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial, Finsupp.prod, map_prod, map_pow]

lemma evalAt_map (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) {a : σ → P} (ha : ∀ m, ‖a m‖ < 1)
    {f : MvPowerSeries σ P} (hf : IsBounded f) :
    evalAt (fun m => i (a m)) (map i f) = i (evalAt a f) := by
  have hc : Continuous i := (AddMonoidHomClass.isometry_of_norm i hi).continuous
  have h := ((summable_eval ha hf).hasSum).map i.toAddMonoidHom hc
  rw [eval_eq_tsum, eval_eq_tsum]
  refine Eq.trans ?_ h.tsum_eq
  congr 1
  funext I
  simp [coeff_map, monomial_map]

lemma isBounded_map (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) {f : MvPowerSeries σ P} (hf : IsBounded f) :
    IsBounded (map i f) := by
  obtain ⟨B, hB⟩ := hf
  exact ⟨B, fun I => by rw [coeff_map, hi]; exact hB I⟩

lemma supNorm_map (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) (f : MvPowerSeries σ P) :
    supNorm (map i f) = supNorm f := by
  simp only [supNorm, coeff_map, hi]

end

lemma charP_of_charP (k P : Type u) [Field k] [Field P] [Algebra k P] (p : ℕ) [CharP k p] : CharP P p :=
  charP_of_injective_algebraMap (algebraMap k P).injective p

section
lemma coeff_pderiv {P : Type u} [NormedField P] {σ : Type} (b : σ) (f : MvPowerSeries σ P) (I : σ →₀ ℕ) :
    coeff I (pairing b f) = ((I b + 1 : ℕ) : P) * coeff (I + Finsupp.single b 1) f := rfl
variable {P Q : Type u} [NormedField P] [NormedField Q] {j : ℕ}

lemma pderiv_map (i : P →+* Q) (m : Fin j) (f : series j P) : pairing m (map i f) = map i (pairing m f) := by
  ext I
  rw [coeff_map, coeff_pderiv, coeff_pderiv, coeff_map, map_mul, map_natCast]

lemma jacobian_map (i : P →+* Q) (β : Fin j → series j P) : jacobian (fun x => map i (β x)) = map i (jacobian β) := by
  rw [jacobian, jacobian, RingHom.map_det]
  congr 1
  ext a b
  simp [pderiv_map]

lemma normConstantCoeff_map (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant f) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (map i f) := by
  refine ⟨by rw [constantCoeff_map]; exact (map_ne_zero i).2 hf.1, fun I => ?_⟩
  rw [coeff_map, constantCoeff_map, hi, hi]
  exact hf.2 I

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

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

variable [CompleteSpace P] {j : ℕ}

lemma evalAt_jacobian (F : Fin j → series j P) (hF : ∀ x, IsBounded (F x)) {a : Fin j → P}
    (ha : ∀ m, ‖a m‖ < 1) :
    evalAt a (jacobian F) = Matrix.det (Matrix.of fun x b => evalAt a (pairing b (F x))) := by
  let M : Matrix (Fin j) (Fin j) (bounded (Fin j) P) :=
    Matrix.of fun x b => ⟨pairing b (F x), isBounded_pderiv (hF x) b⟩
  have h1 : jacobian F = (bounded (Fin j) P).val M.det := by
    rw [AlgHom.map_det]; rfl
  have h2 : evalAt a (jacobian F) = evalHom a ha M.det := by rw [h1]; rfl
  rw [h2, AlgHom.map_det]; rfl

lemma norm_evalAt_sub_const_le {a : Fin j → P} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (ha : ∀ m, ‖a m‖ ≤ ρ) (ha1 : ∀ m, ‖a m‖ < 1) {f : series j P} (hf : IsBounded f) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : ∀ I, I ≠ 0 → ‖coeff I f‖ ≤ c) :
    ‖evalAt a f - constantCoeff f‖ ≤ c * ρ := by
  classical
  rw [eval_eq_tsum, (summable_eval ha1 hf).tsum_eq_add_tsum_ite 0]
  have h0 : coeff 0 f * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial a 0 = constantCoeff f := by simp [monomial_zero]
  rw [h0, add_sub_cancel_left]
  refine norm_tsum_le_of_le (mul_nonneg hc0 hρ0) fun I => ?_
  split_ifs with hI
  · simp only [norm_zero]; positivity
  · rw [norm_mul]
    have h1 := norm_monomial_le hρ0 ha I
    have h2 : ρ ^ I.degree ≤ ρ :=
      pow_le_of_le_one hρ0 hρ1 (fun h => hI ((Finsupp.degree_eq_zero_iff I).1 h))
    exact mul_le_mul (hc I hI) (h1.trans h2) (norm_nonneg _) hc0

lemma norm_evalAt_const {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant f) {a : Fin j → P}
    (ha : ∀ m, ‖a m‖ < 1) : ‖evalAt a f‖ = ‖constantCoeff f‖ := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_radius ha
  have hpos : 0 < ‖constantCoeff f‖ := norm_pos_iff.2 hf.1
  have := norm_evalAt_sub_const_le hρ0 hρ1.le hρ ha ⟨_, hf.2⟩ (norm_nonneg _) (fun I _ => hf.2 I)
  refine norm_eq_of_sub_lt (lt_of_le_of_lt this ?_)
  nlinarith

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberExtension
