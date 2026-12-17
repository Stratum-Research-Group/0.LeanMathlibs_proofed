import Desingularization.LogResolution.AdditivePolynomials.EvaluationDifferenceNorm
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}
  {hj : j ≤ n} (Y : DescentLevel p η t j hj .top) {U : FramedSeriesSetting k p η j}

noncomputable def taylorBase (x : Y.KKj) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fiberCoeff hj (Y.tayj x) 0

lemma coeff_taylorBase (x : Y.KKj) (J : Fin j →₀ ℕ) :
    coeff J (taylorBase Y x) = coeff (Finsupp.mapDomain (Fin.castLE hj) J) (Y.tayj x) := by
  rw [taylorBase, coeff_eq_coeff_mapDomain_add_mapDomain, Finsupp.mapDomain_zero, add_zero]

lemma constantCoeff_taylorBase (x : Y.KKj) : constantCoeff (taylorBase Y x) = x := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_taylorBase, Finsupp.mapDomain_zero,
    coeff_zero_eq_constantCoeff_apply, Y.tayj_c]

lemma norm_coeff_taylorBase_le (x : Y.KKj) (J : Fin j →₀ ℕ) : ‖coeff J (taylorBase Y x)‖ ≤ ‖(x : P)‖ := by
  rw [coeff_taylorBase]
  exact Y.tayj_le x _

lemma hasBoundedCoeffs_taylorBase (x : Y.KKj) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (taylorBase Y x) := ⟨_, norm_coeff_taylorBase_le Y x⟩

lemma supNorm_taylorBase (x : Y.KKj) : Desingularization.NonarchimedeanAnalysis.supNorm (taylorBase Y x) = ‖(x : P)‖ := by
  apply le_antisymm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) (norm_coeff_taylorBase_le Y x))
  have h := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_taylorBase Y x) 0
  rwa [coeff_zero_eq_constantCoeff_apply, constantCoeff_taylorBase] at h

lemma taylorBase_add (x y : Y.KKj) : taylorBase Y (x + y) = taylorBase Y x + taylorBase Y y := by
  rw [taylorBase, map_add, fiberCoeff_add]
  rfl

lemma taylorBase_one : taylorBase Y 1 = 1 := by
  rw [taylorBase, map_one, ← map_one (C (σ := Fin n) (R := P)), fiberCoeff_C_zero, map_one]

variable (hSt : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (Y.tayj x))
include hSt

lemma baseToAll_taylorBase (x : Y.KKj) (hx : (x : P) ∈ Y.Kj) : baseToAll hj (taylorBase Y x) = Y.tayj x :=
  baseToAll_fiberCoeff_zero_of_varsSubset hj (hSt x hx)

lemma taylorBase_mul (x y : Y.KKj) (hx : (x : P) ∈ Y.Kj) (hy : (y : P) ∈ Y.Kj) :
    taylorBase Y (x * y) = taylorBase Y x * taylorBase Y y := by
  apply eq_of_baseToAll_eq hj
  rw [baseToAll_mul, baseToAll_taylorBase Y hSt _ (Y.Kj.mul_mem hx hy), baseToAll_taylorBase Y hSt _ hx, baseToAll_taylorBase Y hSt _ hy, map_mul]

variable {Y}

omit hSt in
lemma coe_mem_coeffField (hK : Y.Kj = U.K') (x : U.K') : (x : P) ∈ Y.Kj := by
  rw [hK]
  exact x.2

noncomputable def taylorSubfieldHom (hK : Y.Kj = U.K') : U.K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P where
  toFun x := taylorBase Y ⟨x, Y.Kj_le (coe_mem_coeffField hK x)⟩
  map_one' := taylorBase_one Y
  map_mul' x y := taylorBase_mul Y hSt ⟨x, _⟩ ⟨y, _⟩ (coe_mem_coeffField hK x) (coe_mem_coeffField hK y)
  map_zero' := by
    have := taylorBase_add Y 0 0; rw [add_zero] at this; exact left_eq_add.1 this
  map_add' x y := taylorBase_add Y ⟨x, _⟩ ⟨y, _⟩

lemma taylorSubfieldHom_apply (hK : Y.Kj = U.K') (x : U.K') (x' : Y.KKj) (hx : (x' : P) = x) :
    taylorSubfieldHom hSt hK x = taylorBase Y x' := by
  have h : x' = ⟨x, Y.Kj_le (coe_mem_coeffField hK x)⟩ := Subtype.ext hx
  rw [h]
  rfl

lemma taylorBase_coeffCoords (i : Fin j) : taylorBase Y ⟨Y.uj i, Y.Kj_le (Y.uj i).2⟩ = C (Y.uj i : P) + X i := by
  have h1 : (⟨Y.uj i, Y.Kj_le (Y.uj i).2⟩ : Y.KKj) = Y.εj (Fin.castLE hj i) := by
    apply Subtype.ext
    have hf : ((ofBoundedBaseSeries Y (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X (σ := Fin j) (E := Y.P₀) i)) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀) =
        X (Fin.castLE hj i) := by
      rw [coe_ofBoundedBaseSeries, ← X_castLE_eq_baseToAll_X]
    rw [Y.εj_eq _ _ hf]
    exact Y.uj_eq i _ hf
  have hv : ((Y.εj (Fin.castLE hj i) : Y.KKj) : P) = Y.uj i := (congrArg Subtype.val h1).symm
  rw [h1, taylorBase, Y.tayj_ε, fiberCoeff_add, fiberCoeff_C_zero, fiberCoeff_X_castLE_zero, hv]

end
end Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap
