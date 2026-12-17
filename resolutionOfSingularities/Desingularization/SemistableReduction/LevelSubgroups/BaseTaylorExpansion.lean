import Desingularization.SemistableReduction.LevelSubgroups.EvaluationLipschitz
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.AdmissibleAutomorphismAction
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}
  {hj : j ≤ n} (Y : LevelData p η t j hj .top) {U : FrameSetting k p η j}

noncomputable def baseTaylor (x : Y.KKj) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := frameCoeff hj (Y.tayj x) 0

lemma coeff_baseTaylor (x : Y.KKj) (J : Fin j →₀ ℕ) :
    coeff J (baseTaylor Y x) = coeff (Finsupp.mapDomain (Fin.castLE hj) J) (Y.tayj x) := by
  rw [baseTaylor, coeff_fiberCoeff, Finsupp.mapDomain_zero, add_zero]

lemma constantCoeff_baseTaylor (x : Y.KKj) : constantCoeff (baseTaylor Y x) = x := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_baseTaylor, Finsupp.mapDomain_zero,
    coeff_zero_eq_constantCoeff_apply, Y.tayj_c]

lemma norm_coeff_baseTaylor_le (x : Y.KKj) (J : Fin j →₀ ℕ) : ‖coeff J (baseTaylor Y x)‖ ≤ ‖(x : P)‖ := by
  rw [coeff_baseTaylor]
  exact Y.tayj_le x _

lemma isBounded_baseTaylor (x : Y.KKj) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (baseTaylor Y x) := ⟨_, norm_coeff_baseTaylor_le Y x⟩

lemma supNorm_baseTaylor (x : Y.KKj) : Desingularization.NonarchimedeanAnalysis.supNorm (baseTaylor Y x) = ‖(x : P)‖ := by
  apply le_antisymm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) (norm_coeff_baseTaylor_le Y x))
  have h := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (isBounded_baseTaylor Y x) 0
  rwa [coeff_zero_eq_constantCoeff_apply, constantCoeff_baseTaylor] at h

lemma baseTaylor_add (x y : Y.KKj) : baseTaylor Y (x + y) = baseTaylor Y x + baseTaylor Y y := by
  rw [baseTaylor, map_add, fiberCoeff_add]
  rfl

lemma baseTaylor_one : baseTaylor Y 1 = 1 := by
  rw [baseTaylor, map_one, ← map_one (C (σ := Fin n) (R := P)), fiberCoeff_C, map_one]

variable (hSt : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (Y.tayj x))
include hSt

lemma extendVars_baseTaylor (x : Y.KKj) (hx : (x : P) ∈ Y.Kj) : extendVars hj (baseTaylor Y x) = Y.tayj x :=
  extendVars_fiberCoeff_zero hj (hSt x hx)

lemma baseTaylor_mul (x y : Y.KKj) (hx : (x : P) ∈ Y.Kj) (hy : (y : P) ∈ Y.Kj) :
    baseTaylor Y (x * y) = baseTaylor Y x * baseTaylor Y y := by
  apply eq_of_extendVars_eq hj
  rw [extendVars_mul, extendVars_baseTaylor Y hSt _ (Y.Kj.mul_mem hx hy), extendVars_baseTaylor Y hSt _ hx, extendVars_baseTaylor Y hSt _ hy, map_mul]

variable {Y}

omit hSt in
lemma mem_levelField_of_mem_coeffField (hK : Y.Kj = U.K') (x : U.K') : (x : P) ∈ Y.Kj := by
  rw [hK]
  exact x.2

noncomputable def taylorRingHom (hK : Y.Kj = U.K') : U.K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P where
  toFun x := baseTaylor Y ⟨x, Y.Kj_le (mem_levelField_of_mem_coeffField hK x)⟩
  map_one' := baseTaylor_one Y
  map_mul' x y := baseTaylor_mul Y hSt ⟨x, _⟩ ⟨y, _⟩ (mem_levelField_of_mem_coeffField hK x) (mem_levelField_of_mem_coeffField hK y)
  map_zero' := by
    have := baseTaylor_add Y 0 0; rw [add_zero] at this; exact left_eq_add.1 this
  map_add' x y := baseTaylor_add Y ⟨x, _⟩ ⟨y, _⟩

lemma taylorRingHom_apply (hK : Y.Kj = U.K') (x : U.K') (x' : Y.KKj) (hx : (x' : P) = x) :
    taylorRingHom hSt hK x = baseTaylor Y x' := by
  have h : x' = ⟨x, Y.Kj_le (mem_levelField_of_mem_coeffField hK x)⟩ := Subtype.ext hx
  rw [h]
  rfl

lemma baseTaylor_levelCoord (i : Fin j) : baseTaylor Y ⟨Y.uj i, Y.Kj_le (Y.uj i).2⟩ = C (Y.uj i : P) + X i := by
  have h1 : (⟨Y.uj i, Y.Kj_le (Y.uj i).2⟩ : Y.KKj) = Y.εj (Fin.castLE hj i) := by
    apply Subtype.ext
    have hf : ((ofBoundedBaseSeries Y (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X (σ := Fin j) (E := Y.P₀) i)) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀) =
        X (Fin.castLE hj i) := by
      rw [coe_ofBoundedBaseSeries, ← X_castLE_eq_extendVars_X]
    rw [Y.εj_eq _ _ hf]
    exact Y.uj_eq i _ hf
  have hv : ((Y.εj (Fin.castLE hj i) : Y.KKj) : P) = Y.uj i := (congrArg Subtype.val h1).symm
  rw [h1, baseTaylor, Y.tayj_ε, fiberCoeff_add, fiberCoeff_C, fiberCoeff_X_castLE, hv]

end
end Desingularization.SemistableReduction.AnalyticFrames.AdmissibleAutomorphismAction
