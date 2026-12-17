import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.DifferenceEstimates
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.TorsorAction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}
  {hj : j ≤ n} (Y : ChartDatum p η t j hj .top) {U : UnitData k p η j}

noncomputable def TorsorAtIndex (x : Y.KKj) : series j P := coordinateValuation hj (Y.tayj x) 0

lemma coeff_translate (x : Y.KKj) (J : Fin j →₀ ℕ) :
    coeff J (TorsorAtIndex Y x) = coeff (Finsupp.mapDomain (Fin.castLE hj) J) (Y.tayj x) := by
  rw [TorsorAtIndex, coeff_changeOfVariables, Finsupp.mapDomain_zero, add_zero]

lemma translate_const (x : Y.KKj) : constantCoeff (TorsorAtIndex Y x) = x := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_translate, Finsupp.mapDomain_zero,
    coeff_zero_eq_constantCoeff_apply, Y.tayj_c]

lemma translate_le (x : Y.KKj) (J : Fin j →₀ ℕ) : ‖coeff J (TorsorAtIndex Y x)‖ ≤ ‖(x : P)‖ := by
  rw [coeff_translate]; exact Y.tayj_le x _

lemma hasBoundedCoeffs_translate (x : Y.KKj) : IsBounded (TorsorAtIndex Y x) := ⟨_, translate_le Y x⟩

lemma supNorm_translate (x : Y.KKj) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (TorsorAtIndex Y x) = ‖(x : P)‖ := by
  apply le_antisymm (supNorm_le (norm_nonneg _) (translate_le Y x))
  have := norm_coeff_le_supNorm (hasBoundedCoeffs_translate Y x) 0
  rwa [coeff_zero_eq_constantCoeff_apply, translate_const] at this

lemma translate_add (x y : Y.KKj) : TorsorAtIndex Y (x + y) = TorsorAtIndex Y x + TorsorAtIndex Y y := by
  rw [TorsorAtIndex, map_add, coeffValuation_add]; rfl

lemma translate_one : TorsorAtIndex Y 1 = 1 := by
  rw [TorsorAtIndex, map_one, ← map_one (C (σ := Fin n) (R := P)), coeffValuation_C, map_one]

variable (hSt : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → SupportedIn {m : Fin n | (m : ℕ) < j} (Y.tayj x))
include hSt

lemma lift_translate (x : Y.KKj) (hx : (x : P) ∈ Y.Kj) : chartLift hj (TorsorAtIndex Y x) = Y.tayj x := lift_coeffValuation hj (hSt x hx)

lemma translate_mul (x y : Y.KKj) (hx : (x : P) ∈ Y.Kj) (hy : (y : P) ∈ Y.Kj) :
    TorsorAtIndex Y (x * y) = TorsorAtIndex Y x * TorsorAtIndex Y y := by
  apply lift_injective hj
  rw [lift_mul, lift_translate Y hSt _ (Y.Kj.mul_mem hx hy), lift_translate Y hSt _ hx, lift_translate Y hSt _ hy, map_mul]

variable {Y}

omit hSt in
lemma mem_invariants (hK : Y.Kj = U.K') (x : U.K') : (x : P) ∈ Y.Kj := by rw [hK]; exact x.2

noncomputable def TorsorOverField (hK : Y.Kj = U.K') : U.K' →+* series j P where
  toFun x := TorsorAtIndex Y ⟨x, Y.Kj_le (mem_invariants hK x)⟩
  map_one' := translate_one Y
  map_mul' x y := translate_mul Y hSt ⟨x, _⟩ ⟨y, _⟩ (mem_invariants hK x) (mem_invariants hK y)
  map_zero' := by
    have := translate_add Y 0 0; rw [add_zero] at this; exact left_eq_add.1 this
  map_add' x y := translate_add Y ⟨x, _⟩ ⟨y, _⟩

lemma fieldTranslate_apply (hK : Y.Kj = U.K') (x : U.K') (x' : Y.KKj) (hx : (x' : P) = x) :
    TorsorOverField hSt hK x = TorsorAtIndex Y x' := by
  have : x' = ⟨x, Y.Kj_le (mem_invariants hK x)⟩ := Subtype.ext hx
  rw [this]; rfl

lemma translate_unit (i : Fin j) : TorsorAtIndex Y ⟨Y.uj i, Y.Kj_le (Y.uj i).2⟩ = C (Y.uj i : P) + X i := by
  have h1 : (⟨Y.uj i, Y.Kj_le (Y.uj i).2⟩ : Y.KKj) = Y.εj (Fin.castLE hj i) := by
    apply Subtype.ext
    have hf : ((invariantOrbit Y (hasBoundedCoeffs_X (σ := Fin j) (E := Y.P₀) i)) : series n Y.P₀) = X (Fin.castLE hj i) := by
      rw [coe_toIntegers, ← lift_X]
    rw [Y.εj_eq _ _ hf]; exact Y.uj_eq i _ hf
  have hv : ((Y.εj (Fin.castLE hj i) : Y.KKj) : P) = Y.uj i := (congrArg Subtype.val h1).symm
  rw [h1, TorsorAtIndex, Y.tayj_ε, coeffValuation_add, coeffValuation_C, coeffValuation_X, hv]

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.TorsorAction
