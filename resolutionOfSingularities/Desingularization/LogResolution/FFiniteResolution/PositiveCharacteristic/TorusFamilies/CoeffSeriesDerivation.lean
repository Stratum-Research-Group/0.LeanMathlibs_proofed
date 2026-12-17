import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.DualNumberDerivations
open MvPowerSeries IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GoodnessDescendsFromGenericTranslate

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section

variable {σ : Type} [DecidableEq σ] {τ : PowerSeriesHom k K σ} {z : Subalgebra k K}

noncomputable def coeffSubalg (hk : Preserves τ z) (f : z) (d : σ →₀ ℕ) : z := ⟨coeff d (τ f), hk f f.2 d⟩

theorem coeffSubalg_add (hk : Preserves τ z) (f g : z) (d : σ →₀ ℕ) : coeffSubalg hk (f + g) d = coeffSubalg hk f d + coeffSubalg hk g d := by
  apply Subtype.ext
  simp [coeffSubalg]

theorem coeffSubalg_mul (hk : Preserves τ z) (f g : z) (d : σ →₀ ℕ) :
    coeffSubalg hk (f * g) d = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, coeffSubalg hk f p.1 * coeffSubalg hk g p.2 := by
  apply Subtype.ext
  rw [AddSubmonoidClass.coe_finsetSum]
  simp only [coeffSubalg, Subalgebra.coe_mul, map_mul, coeff_mul]

theorem coeffSubalg_algebraMap (hk : Preserves τ z) (c : (⊥ : Subfield k)) (d : σ →₀ ℕ) :
    coeffSubalg hk (algebraMap (⊥ : Subfield k) z c) d = if d = 0 then algebraMap (⊥ : Subfield k) z c else 0 := by
  apply Subtype.ext
  have e : ((algebraMap (⊥ : Subfield k) z c : z) : K) = algebraMap (⊥ : Subfield k) K c := rfl
  have h : τ (algebraMap (⊥ : Subfield k) K c) = C (algebraMap (⊥ : Subfield k) K c) := by
    rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply]
  simp only [coeffSubalg, e, h, coeff_C]
  split_ifs <;> simp [e]

theorem coeffSubalg_one (hk : Preserves τ z) (d : σ →₀ ℕ) : coeffSubalg hk 1 d = if d = 0 then 1 else 0 := by
  have h := coeffSubalg_algebraMap hk (1 : (⊥ : Subfield k)) d
  simpa using h

theorem coeffSubalg_zero (hk : Preserves τ z) (d : σ →₀ ℕ) : coeffSubalg hk 0 d = 0 := by
  apply Subtype.ext
  simp [coeffSubalg]

theorem coeffSubalg_apply_zero_of_isConstantCoeffSection (hm : IsConstantCoeffSection τ) (hk : Preserves τ z) (f : z) : coeffSubalg hk f 0 = f := by
  apply Subtype.ext
  simp only [coeffSubalg]
  rw [coeff_zero_eq_constantCoeff_apply]
  exact hm f

variable [IsLocalRing z]

noncomputable def residueCoeffSeries (hk : Preserves τ z) (f : z) : MvPowerSeries σ (ResidueField z) :=
  fun d => residue z (coeffSubalg hk f d)

theorem coeff_residueCoeffSeries (hk : Preserves τ z) (f : z) (d : σ →₀ ℕ) : coeff d (residueCoeffSeries hk f) = residue z (coeffSubalg hk f d) := rfl

noncomputable def residueCoeffAlgHom (hk : Preserves τ z) : z →ₐ[(⊥ : Subfield k)] MvPowerSeries σ (ResidueField z) where
  toFun := residueCoeffSeries hk
  map_one' := by
    ext d; rw [coeff_residueCoeffSeries, coeffSubalg_one, coeff_one]; split_ifs <;> simp
  map_mul' f g := by
    ext d; rw [coeff_residueCoeffSeries, coeffSubalg_mul, coeff_mul, map_sum]
    simp only [map_mul, coeff_residueCoeffSeries]
  map_zero' := by
    ext d; rw [coeff_residueCoeffSeries, coeffSubalg_zero, map_zero, map_zero]
  map_add' f g := by
    ext d; rw [coeff_residueCoeffSeries, coeffSubalg_add, map_add, map_add, coeff_residueCoeffSeries, coeff_residueCoeffSeries]
  commutes' c := by
    ext d
    rw [coeff_residueCoeffSeries, coeffSubalg_algebraMap, MvPowerSeries.algebraMap_apply, coeff_C]
    split_ifs
    · rfl
    · simp

theorem coeff_residueCoeffAlgHom (hk : Preserves τ z) (f : z) (d : σ →₀ ℕ) : coeff d (residueCoeffAlgHom hk f) = residue z (coeffSubalg hk f d) := rfl

noncomputable def derivCoeffSeries (hk : Preserves τ z) (D : z → ResidueField z) (f : z) : MvPowerSeries σ (ResidueField z) :=
  fun d => D (coeffSubalg hk f d)

theorem coeff_derivCoeffSeries (hk : Preserves τ z) (D : z → ResidueField z) (f : z) (d : σ →₀ ℕ) :
    coeff d (derivCoeffSeries hk D f) = D (coeffSubalg hk f d) := rfl

theorem coeff_zero_derivCoeffSeries_of_isConstantCoeffSection (hm : IsConstantCoeffSection τ) (hk : Preserves τ z) (D : z → ResidueField z) (f : z) :
    coeff 0 (derivCoeffSeries hk D f) = D f := by
  rw [coeff_derivCoeffSeries, coeffSubalg_apply_zero_of_isConstantCoeffSection hm]

end

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GoodnessDescendsFromGenericTranslate
