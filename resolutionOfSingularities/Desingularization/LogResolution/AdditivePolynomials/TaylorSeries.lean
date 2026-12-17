import Desingularization.LogResolution.AdditivePolynomials.PolydiscAutomorphismComp
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations

universe u
namespace Desingularization.LogResolution.AnalyticFrames.FiberAtZero

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_det_one_add_eq_one {ι : Type} [Fintype ι] [DecidableEq ι] (N : Matrix ι ι P) (hN : ∀ a b, ‖N a b‖ < 1) :
    ‖(1 + N).det‖ = 1 := by
  let N' : Matrix ι ι (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) := fun a b => ⟨N a b, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 (hN a b).le⟩
  have hres : (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)).mapMatrix N' = 0 := by
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply]
    by_contra h; exact (ne_of_lt (hN a b)) ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one _).1 h)
  have e : (1 + N) = (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P).subtype.mapMatrix (1 + N') := by
    ext a b
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.add_apply, map_add,
      Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp [N']
  rw [e, ← RingHom.map_det]
  have hu : IsUnit (1 + N').det := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, RingHom.map_det, map_add, map_one, hres, add_zero,
      Matrix.det_one]
    exact one_ne_zero
  exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isUnit_ringOfIntegers_iff _).1 hu

variable [CompleteSpace P] {j : ℕ}

theorem norm_evalTsum_sub_le_mul_of_norm_coeff_le {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ I, ‖coeff I f‖ ≤ C) {y z : Fin j → P} (hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y)
    (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) : ‖Desingularization.NonarchimedeanAnalysis.evalTsum y f - Desingularization.NonarchimedeanAnalysis.evalTsum z f‖ ≤ ‖y - z‖ * C := by
  have hw := inOpenUnitPolydisc_sub hy hz
  have hfb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := ⟨C, hf⟩
  have h0 : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (0 : Fin j → P) := fun m => by simp
  have e1 : Desingularization.NonarchimedeanAnalysis.evalTsum y f = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => y m - z m) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst z) f) := by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp_translateSubst hz hw hfb]; congr 1; funext m; ring
  have e2 : Desingularization.NonarchimedeanAnalysis.evalTsum z f = constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst z) f) := by
    rw [← evalTsum_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp_translateSubst hz h0 hfb]; congr 1; funext m; simp
  rw [e1, e2]
  have hnw : ‖y - z‖ < 1 := (pi_norm_lt_iff zero_lt_one).2 fun m => by simpa using hw m
  exact norm_evalTsum_sub_constantCoeff_le (norm_nonneg (y - z)) hnw
    (fun m => by simpa using norm_le_pi_norm (y - z) m) hC
    (f := Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst z) f) (fun I => by
      refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp_translateSubst hz hfb) I).trans ?_
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_translateSubst hz hfb]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hC hf)
end

lemma baseToAll_C {P : Type u} [NormedField P] [IsUltrametricDist P] {n j : ℕ} (hj : j ≤ n) (c : P) : baseToAll hj (C c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = C c := by
  rw [← baseInclusionAlgHom_apply, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, AlgHom.commutes, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C]

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : DescentLevel p η t j hj .top)

noncomputable def taylorSeries (x : Y.Kj) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fiberCoeff hj (Y.tayj (Subfield.inclusion Y.Kj_le x)) 0

lemma baseToAll_taylorSeries (hT : TaylorExpansionProperties Y) (x : Y.Kj) : baseToAll hj (taylorSeries Y x) = Y.tayj (Subfield.inclusion Y.Kj_le x) :=
  (eq_baseToAll_fiberCoeff_zero_of_varsSubset hj (hT.only _ x.2)).symm

lemma baseToAll_mul {n : ℕ} (hj : j ≤ n) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : baseToAll hj (f * g) = baseToAll hj f * baseToAll hj g := by
  rw [← baseInclusionAlgHom_apply, ← baseInclusionAlgHom_apply, ← baseInclusionAlgHom_apply, map_mul]

lemma taylorSeries_mul (hT : TaylorExpansionProperties Y) (x y : Y.Kj) : taylorSeries Y (x * y) = taylorSeries Y x * taylorSeries Y y := by
  have hx := baseToAll_taylorSeries Y hT x
  have hy := baseToAll_taylorSeries Y hT y
  show fiberCoeff hj (Y.tayj (Subfield.inclusion Y.Kj_le (x * y))) 0 = taylorSeries Y x * taylorSeries Y y
  rw [map_mul, map_mul, ← hx, ← hy, ← baseToAll_mul, fiberCoeff_baseToAll_zero]

lemma taylorSeries_add (hT : TaylorExpansionProperties Y) (x y : Y.Kj) : taylorSeries Y (x + y) = taylorSeries Y x + taylorSeries Y y := by
  have hx := baseToAll_taylorSeries Y hT x
  have hy := baseToAll_taylorSeries Y hT y
  show fiberCoeff hj (Y.tayj (Subfield.inclusion Y.Kj_le (x + y))) 0 = taylorSeries Y x + taylorSeries Y y
  rw [map_add, map_add, ← hx, ← hy, ← baseToAll_add, fiberCoeff_baseToAll_zero]

lemma taylorSeries_one (hT : TaylorExpansionProperties Y) : taylorSeries Y 1 = 1 := by
  unfold taylorSeries
  have : (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = baseToAll hj 1 := by rw [← baseInclusionAlgHom_apply, map_one]
  rw [map_one, map_one, this, fiberCoeff_baseToAll_zero]

lemma taylorSeries_zero (hT : TaylorExpansionProperties Y) : taylorSeries Y 0 = 0 := by
  unfold taylorSeries
  have : (0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = baseToAll hj 0 := by rw [← baseInclusionAlgHom_apply, map_zero]
  rw [map_zero, map_zero, this, fiberCoeff_baseToAll_zero]

noncomputable def taylorSeriesRingHom (hT : TaylorExpansionProperties Y) : Y.Kj →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P where
  toFun := taylorSeries Y
  map_one' := taylorSeries_one Y hT
  map_mul' := taylorSeries_mul Y hT
  map_zero' := taylorSeries_zero Y hT
  map_add' := taylorSeries_add Y hT

lemma norm_coeff_taylorSeries_le (x : Y.Kj) (J : Fin j →₀ ℕ) : ‖coeff J (taylorSeries Y x)‖ ≤ ‖(x : P)‖ :=
  Y.tayj_le _ _

lemma constantCoeff_taylorSeries (x : Y.Kj) : constantCoeff (taylorSeries Y x) = x := by
  unfold taylorSeries
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_fiberCoeff, Finsupp.mapDomain_zero, Finsupp.mapDomain_zero, add_zero,
    coeff_zero_eq_constantCoeff_apply, Y.tayj_c]; rfl

lemma hasBoundedCoeffs_taylorSeries (x : Y.Kj) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (taylorSeries Y x) := ⟨_, norm_coeff_taylorSeries_le Y x⟩

lemma taylorSeries_coeffCoords (m : Fin j) : taylorSeries Y (Y.uj m) = C (Y.uj m : P) + X m := by
  unfold taylorSeries
  have e : Subfield.inclusion Y.Kj_le (Y.uj m) = Y.εj (Fin.castLE hj m) := Subtype.ext (coeffCoords_eq_completedCoords Y m)
  rw [e, Y.tayj_ε, ← coeffCoords_eq_completedCoords, ← baseToAll_C hj, ← baseToAll_X hj, ← baseToAll_add, fiberCoeff_baseToAll_zero]
end
end Desingularization.LogResolution.AnalyticFrames.FiberAtZero
