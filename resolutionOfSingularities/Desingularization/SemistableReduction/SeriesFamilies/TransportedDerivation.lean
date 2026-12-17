import Desingularization.SemistableReduction.SeriesFamilies.IndependentDerivations
open MvPowerSeries IsLocalRing
namespace Desingularization.SemistableReduction.BallFamilies.GoodDescendsFromGenericTranslate
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section
variable {σ : Type} [DecidableEq σ] {τ : SeriesAlgHom k K σ} {z : Subalgebra k K}

noncomputable def coeffInSubalgebra (hk : PreservesCoeffs τ z) (f : z) (d : σ →₀ ℕ) : z := ⟨coeff d (τ f), hk f f.2 d⟩

theorem coeffInSubalgebra_add (hk : PreservesCoeffs τ z) (f g : z) (d : σ →₀ ℕ) : coeffInSubalgebra hk (f + g) d = coeffInSubalgebra hk f d + coeffInSubalgebra hk g d := by
  apply Subtype.ext
  simp [coeffInSubalgebra]

theorem coeffInSubalgebra_mul (hk : PreservesCoeffs τ z) (f g : z) (d : σ →₀ ℕ) :
    coeffInSubalgebra hk (f * g) d = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, coeffInSubalgebra hk f p.1 * coeffInSubalgebra hk g p.2 := by
  apply Subtype.ext
  rw [AddSubmonoidClass.coe_finsetSum]
  simp only [coeffInSubalgebra, Subalgebra.coe_mul, map_mul, coeff_mul]

theorem coeffInSubalgebra_algebraMap (hk : PreservesCoeffs τ z) (c : k) (d : σ →₀ ℕ) :
    coeffInSubalgebra hk (algebraMap k z c) d = if d = 0 then algebraMap k z c else 0 := by
  apply Subtype.ext
  have h : τ (algebraMap k K c) = C (algebraMap k K c) := by
    rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply]
  simp only [coeffInSubalgebra, Subalgebra.coe_algebraMap, h, coeff_C]
  split_ifs <;> simp

theorem coeffInSubalgebra_one (hk : PreservesCoeffs τ z) (d : σ →₀ ℕ) : coeffInSubalgebra hk 1 d = if d = 0 then 1 else 0 := by
  have h := coeffInSubalgebra_algebraMap hk (1 : k) d
  simpa using h

theorem coeffInSubalgebra_zero (hk : PreservesCoeffs τ z) (d : σ →₀ ℕ) : coeffInSubalgebra hk 0 d = 0 := by
  apply Subtype.ext
  simp [coeffInSubalgebra]

theorem coeffInSubalgebra_apply_zero_of_isDeformation (hm : IsDeformation τ) (hk : PreservesCoeffs τ z) (f : z) : coeffInSubalgebra hk f 0 = f := by
  apply Subtype.ext
  simp only [coeffInSubalgebra]
  rw [coeff_zero_eq_constantCoeff_apply]
  exact hm f

variable [IsLocalRing z]

noncomputable def residueSeries (hk : PreservesCoeffs τ z) (f : z) : MvPowerSeries σ (ResidueField z) :=
  fun d => residue z (coeffInSubalgebra hk f d)

theorem coeff_residueSeries (hk : PreservesCoeffs τ z) (f : z) (d : σ →₀ ℕ) : coeff d (residueSeries hk f) = residue z (coeffInSubalgebra hk f d) := rfl

noncomputable def residueSeriesAlgHom (hk : PreservesCoeffs τ z) : z →ₐ[k] MvPowerSeries σ (ResidueField z) where
  toFun := residueSeries hk
  map_one' := by
    ext d; rw [coeff_residueSeries, coeffInSubalgebra_one, coeff_one]; split_ifs <;> simp
  map_mul' f g := by
    ext d; rw [coeff_residueSeries, coeffInSubalgebra_mul, coeff_mul, map_sum]
    simp only [map_mul, coeff_residueSeries]
  map_zero' := by
    ext d; rw [coeff_residueSeries, coeffInSubalgebra_zero, map_zero, map_zero]
  map_add' f g := by
    ext d; rw [coeff_residueSeries, coeffInSubalgebra_add, map_add, map_add, coeff_residueSeries, coeff_residueSeries]
  commutes' c := by
    ext d
    rw [coeff_residueSeries, coeffInSubalgebra_algebraMap, MvPowerSeries.algebraMap_apply, coeff_C]
    split_ifs
    · rfl
    · simp

theorem coeff_residueSeriesAlgHom (hk : PreservesCoeffs τ z) (f : z) (d : σ →₀ ℕ) : coeff d (residueSeriesAlgHom hk f) = residue z (coeffInSubalgebra hk f d) := rfl

noncomputable def transportedDerivation (hk : PreservesCoeffs τ z) (D : z → ResidueField z) (f : z) : MvPowerSeries σ (ResidueField z) :=
  fun d => D (coeffInSubalgebra hk f d)

theorem coeff_transportedDerivation (hk : PreservesCoeffs τ z) (D : z → ResidueField z) (f : z) (d : σ →₀ ℕ) :
    coeff d (transportedDerivation hk D f) = D (coeffInSubalgebra hk f d) := rfl

theorem isDerivationAlong_transportedDerivation (hk : PreservesCoeffs τ z) {D : z → ResidueField z}
    (hD : IsDerivationAlong (IsScalarTower.toAlgHom k z (ResidueField z)) D) : IsDerivationAlong (residueSeriesAlgHom hk) (transportedDerivation (σ := σ) hk D) := by
  refine ⟨fun a b => ?_, fun a b => ?_, fun c => ?_⟩
  · ext d
    simp only [coeff_transportedDerivation, map_add, coeffInSubalgebra_add, hD.add]
  · ext d
    rw [coeff_transportedDerivation, coeffInSubalgebra_mul, hD.map_sum, map_add, coeff_mul, mul_comm (residueSeriesAlgHom hk b), coeff_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hD.leib, coeff_residueSeriesAlgHom, coeff_residueSeriesAlgHom, coeff_transportedDerivation, coeff_transportedDerivation]
    simp only [IsScalarTower.coe_toAlgHom']
    rw [mul_comm (D _)]
    rfl
  · ext d
    rw [coeff_transportedDerivation, coeffInSubalgebra_algebraMap, map_zero]
    split_ifs
    · exact hD.const c
    · exact hD.map_zero

theorem coeff_zero_transportedDerivation_of_isDeformation (hm : IsDeformation τ) (hk : PreservesCoeffs τ z) (D : z → ResidueField z) (f : z) :
    coeff 0 (transportedDerivation hk D f) = D f := by
  rw [coeff_transportedDerivation, coeffInSubalgebra_apply_zero_of_isDeformation hm]

end
end Desingularization.SemistableReduction.BallFamilies.GoodDescendsFromGenericTranslate
