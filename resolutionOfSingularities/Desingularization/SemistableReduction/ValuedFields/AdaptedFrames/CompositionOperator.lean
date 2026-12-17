import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.AutomorphismComposition
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CompositionOperator

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_det_one_add {ι : Type} [Fintype ι] [DecidableEq ι] (N : Matrix ι ι P) (hN : ∀ a b, ‖N a b‖ < 1) :
    ‖(1 + N).det‖ = 1 := by
  let N' : Matrix ι ι (stalk P) := fun a b => ⟨N a b, mem_integers.2 (hN a b).le⟩
  have hres : (IsLocalRing.residue (stalk P)).mapMatrix N' = 0 := by
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply]
    by_contra h
    exact (ne_of_lt (hN a b)) ((residue_ne_zero_iff _).1 h)
  have e : (1 + N) = (stalk P).subtype.mapMatrix (1 + N') := by
    ext a b
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.add_apply, map_add,
      Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp [N']
  rw [e, ← RingHom.map_det]
  have hu : IsUnit (1 + N').det := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, RingHom.map_det, map_add, map_one, hres, add_zero,
      Matrix.det_one]
    exact one_ne_zero
  exact (isUnit_integers_iff _).1 hu

variable [CompleteSpace P] {j : ℕ}

theorem exists_lipschitz_bound {f : series j P} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ I, ‖coeff I f‖ ≤ C) {y z : Fin j → P} (hy : IsInDomain y)
    (hz : IsInDomain z) : ‖evalAt y f - evalAt z f‖ ≤ ‖y - z‖ * C := by
  have hw := mem_disk_sub hy hz
  have hfb : IsBounded f := ⟨C, hf⟩
  have h0 : IsInDomain (0 : Fin j → P) := fun m => by simp
  have e1 : evalAt y f = evalAt (fun m => y m - z m) (comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter z) f) := by
    rw [evalAt_recenter hz hw hfb]
    congr 1
    funext m
    ring
  have e2 : evalAt z f = constantCoeff (comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter z) f) := by
    rw [← evalAt_zero_eq_constantCoeff, evalAt_recenter hz h0 hfb]
    congr 1
    funext m
    simp
  rw [e1, e2]
  have hnw : ‖y - z‖ < 1 := (pi_norm_lt_iff zero_lt_one).2 fun m => by simpa using hw m
  exact norm_evalAt_sub_const_le (norm_nonneg (y - z)) hnw
    (fun m => by simpa using norm_le_pi_norm (y - z) m) hC
    (f := comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter z) f) (fun I => by
      refine (norm_coeff_le_supNorm (isBounded_recenter hz hfb) I).trans ?_
      rw [supNorm_recenter hz hfb]
      exact supNorm_le hC hf)
end

lemma lift_C {P : Type u} [NormedField P] [IsUltrametricDist P] {n j : ℕ} (hj : j ≤ n) (c : P) : chartLift hj (C c : series j P) = C c := by
  rw [← liftHom_apply, ← algebraMap_powerSeries, AlgHom.commutes, algebraMap_powerSeries]

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : ChartDatum p η t j hj .top)

noncomputable def taylorSeries (x : Y.Kj) : series j P := coordinateValuation hj (Y.tayj (Subfield.inclusion Y.Kj_le x)) 0

lemma lift_compOperator (hT : TaylorData Y) (x : Y.Kj) : chartLift hj (taylorSeries Y x) = Y.tayj (Subfield.inclusion Y.Kj_le x) :=
  (eq_embed_of_varsIn hj (hT.only _ x.2)).symm

lemma lift_mul {n : ℕ} (hj : j ≤ n) (f g : series j P) : chartLift hj (f * g) = chartLift hj f * chartLift hj g := by
  rw [← liftHom_apply, ← liftHom_apply, ← liftHom_apply, map_mul]

lemma compOperator_mul (hT : TaylorData Y) (x y : Y.Kj) : taylorSeries Y (x * y) = taylorSeries Y x * taylorSeries Y y := by
  have hx := lift_compOperator Y hT x
  have hy := lift_compOperator Y hT y
  show coordinateValuation hj (Y.tayj (Subfield.inclusion Y.Kj_le (x * y))) 0 = taylorSeries Y x * taylorSeries Y y
  rw [map_mul, map_mul, ← hx, ← hy, ← lift_mul, valuation_coeff_lift_zero]

lemma compOperator_add (hT : TaylorData Y) (x y : Y.Kj) : taylorSeries Y (x + y) = taylorSeries Y x + taylorSeries Y y := by
  have hx := lift_compOperator Y hT x
  have hy := lift_compOperator Y hT y
  show coordinateValuation hj (Y.tayj (Subfield.inclusion Y.Kj_le (x + y))) 0 = taylorSeries Y x + taylorSeries Y y
  rw [map_add, map_add, ← hx, ← hy, ← lift_add, valuation_coeff_lift_zero]

lemma compOperator_one (hT : TaylorData Y) : taylorSeries Y 1 = 1 := by
  unfold taylorSeries
  have h1 : (1 : series n P) = chartLift hj 1 := by rw [← liftHom_apply, map_one]
  rw [map_one, map_one, h1, valuation_coeff_lift_zero]

lemma compOperator_zero (hT : TaylorData Y) : taylorSeries Y 0 = 0 := by
  unfold taylorSeries
  have h0 : (0 : series n P) = chartLift hj 0 := by rw [← liftHom_apply, map_zero]
  rw [map_zero, map_zero, h0, valuation_coeff_lift_zero]

noncomputable def taylorSeriesHom (hT : TaylorData Y) : Y.Kj →+* series j P where
  toFun := taylorSeries Y
  map_one' := compOperator_one Y hT
  map_mul' := compOperator_mul Y hT
  map_zero' := compOperator_zero Y hT
  map_add' := compOperator_add Y hT

lemma coeff_compOperator_le (x : Y.Kj) (J : Fin j →₀ ℕ) : ‖coeff J (taylorSeries Y x)‖ ≤ ‖(x : P)‖ :=
  Y.tayj_le _ _

lemma constantCoeff_compOperator (x : Y.Kj) : constantCoeff (taylorSeries Y x) = x := by
  unfold taylorSeries
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_varChange, Finsupp.mapDomain_zero, Finsupp.mapDomain_zero, add_zero,
    coeff_zero_eq_constantCoeff_apply, Y.tayj_c]
  rfl

lemma hasBoundedCoeffs_compOperator (x : Y.Kj) : IsBounded (taylorSeries Y x) := ⟨_, coeff_compOperator_le Y x⟩

lemma compOperator_coordinate (m : Fin j) : taylorSeries Y (Y.uj m) = C (Y.uj m : P) + X m := by
  unfold taylorSeries
  have e : Subfield.inclusion Y.Kj_le (Y.uj m) = Y.εj (Fin.castLE hj m) := Subtype.ext (unitVector_eq_basisVector Y m)
  rw [e, Y.tayj_ε, ← unitVector_eq_basisVector, ← lift_C hj, ← lift_X hj, ← lift_add, valuation_coeff_lift_zero]
end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CompositionOperator
