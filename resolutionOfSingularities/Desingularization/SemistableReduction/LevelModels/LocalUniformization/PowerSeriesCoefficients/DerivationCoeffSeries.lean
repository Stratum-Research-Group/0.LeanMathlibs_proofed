import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.IndependentDerivations
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries IsLocalRing
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodnessDescendsFromGenericTranslate
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

section
variable {σ : Type} [DecidableEq σ] {τ : PowerSeriesHom vk K σ} {z : Subalgebra vk.integer K}

noncomputable def coeffInSubalgebra (hk : MapsCoeffsInto τ z) (f : z) (d : σ →₀ ℕ) : z := ⟨coeff d (τ f), hk f f.2 d⟩

theorem coeffInSubalgebra_add (hk : MapsCoeffsInto τ z) (f g : z) (d : σ →₀ ℕ) : coeffInSubalgebra hk (f + g) d = coeffInSubalgebra hk f d + coeffInSubalgebra hk g d := by
  apply Subtype.ext; simp [coeffInSubalgebra]

theorem coeffInSubalgebra_mul (hk : MapsCoeffsInto τ z) (f g : z) (d : σ →₀ ℕ) :
    coeffInSubalgebra hk (f * g) d = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, coeffInSubalgebra hk f p.1 * coeffInSubalgebra hk g p.2 := by
  apply Subtype.ext
  rw [AddSubmonoidClass.coe_finsetSum]
  simp only [coeffInSubalgebra, Subalgebra.coe_mul, map_mul, coeff_mul]

theorem coeffInSubalgebra_algebraMap (hk : MapsCoeffsInto τ z) (c : vk.integer) (d : σ →₀ ℕ) :
    coeffInSubalgebra hk (algebraMap vk.integer z c) d = if d = 0 then algebraMap vk.integer z c else 0 := by
  apply Subtype.ext
  have : τ (algebraMap k K (c : k)) = C (algebraMap k K (c : k)) := by
    rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply]
  show coeff d (τ (algebraMap k K (c : k))) = _
  rw [this, coeff_C]
  split_ifs <;> rfl

theorem coeffInSubalgebra_one (hk : MapsCoeffsInto τ z) (d : σ →₀ ℕ) : coeffInSubalgebra hk 1 d = if d = 0 then 1 else 0 := by
  have := coeffInSubalgebra_algebraMap hk (1 : vk.integer) d
  simpa using this

theorem coeffInSubalgebra_zero (hk : MapsCoeffsInto τ z) (d : σ →₀ ℕ) : coeffInSubalgebra hk 0 d = 0 := by
  apply Subtype.ext; simp [coeffInSubalgebra]

theorem coeffInSubalgebra_at_zero_of_isDeformationMap (hm : IsDeformationMap τ) (hk : MapsCoeffsInto τ z) (f : z) : coeffInSubalgebra hk f 0 = f := by
  apply Subtype.ext; simp only [coeffInSubalgebra]; rw [coeff_zero_eq_constantCoeff_apply]; exact hm f

theorem aeval_coe_eq_coe_aeval (z : Subalgebra vk.integer K) {ι : Type} (v : ι → z) (q : MvPolynomial ι vk.integer) :
    MvPolynomial.aeval (fun i => (v i : K)) q = ((MvPolynomial.aeval v q : z) : K) := by
  have := congrArg (fun φ => φ q) (MvPolynomial.comp_aeval (R := vk.integer) v z.val)
  simp only [AlgHom.comp_apply, Subalgebra.coe_val] at this
  exact this.symm

variable {κ : Type u} [Field κ] [Algebra vk.integer κ]

noncomputable def residueCoeffSeries (hk : MapsCoeffsInto τ z) (r : z →ₐ[vk.integer] κ) (f : z) : MvPowerSeries σ κ :=
  fun d => r (coeffInSubalgebra hk f d)

theorem coeff_residueCoeffSeries (hk : MapsCoeffsInto τ z) (r : z →ₐ[vk.integer] κ) (f : z) (d : σ →₀ ℕ) :
    coeff d (residueCoeffSeries hk r f) = r (coeffInSubalgebra hk f d) := rfl

noncomputable def residueCoeffAlgHom (hk : MapsCoeffsInto τ z) (r : z →ₐ[vk.integer] κ) : z →ₐ[vk.integer] MvPowerSeries σ κ where
  toFun := residueCoeffSeries hk r
  map_one' := by
    ext d; rw [coeff_residueCoeffSeries, coeffInSubalgebra_one, coeff_one]; split_ifs <;> simp
  map_mul' f g := by
    ext d; rw [coeff_residueCoeffSeries, coeffInSubalgebra_mul, coeff_mul, map_sum]
    simp only [map_mul, coeff_residueCoeffSeries]
  map_zero' := by
    ext d; rw [coeff_residueCoeffSeries, coeffInSubalgebra_zero, map_zero, map_zero]
  map_add' f g := by
    ext d; rw [coeff_residueCoeffSeries, coeffInSubalgebra_add, map_add, map_add, coeff_residueCoeffSeries, coeff_residueCoeffSeries]
  commutes' c := by
    ext d
    rw [coeff_residueCoeffSeries, coeffInSubalgebra_algebraMap, MvPowerSeries.algebraMap_apply, coeff_C]
    split_ifs
    · exact r.commutes c
    · simp

theorem coeff_residueCoeffAlgHom (hk : MapsCoeffsInto τ z) (r : z →ₐ[vk.integer] κ) (f : z) (d : σ →₀ ℕ) :
    coeff d (residueCoeffAlgHom hk r f) = r (coeffInSubalgebra hk f d) := rfl

noncomputable def derivationCoeffSeries (hk : MapsCoeffsInto τ z) (D : z → κ) (f : z) : MvPowerSeries σ κ :=
  fun d => D (coeffInSubalgebra hk f d)

theorem coeff_derivationCoeffSeries (hk : MapsCoeffsInto τ z) (D : z → κ) (f : z) (d : σ →₀ ℕ) :
    coeff d (derivationCoeffSeries hk D f) = D (coeffInSubalgebra hk f d) := rfl

theorem isDerivationAlong_derivationCoeffSeries (hk : MapsCoeffsInto τ z) (r : z →ₐ[vk.integer] κ) {D : z → κ}
    (hD : IsDerivationAlong r D) : IsDerivationAlong (residueCoeffAlgHom hk r) (derivationCoeffSeries (σ := σ) hk D) := by
  refine ⟨fun a b => ?_, fun a b => ?_, fun c => ?_⟩
  · ext d; simp only [coeff_derivationCoeffSeries, map_add, coeffInSubalgebra_add, hD.add]
  · ext d
    rw [coeff_derivationCoeffSeries, coeffInSubalgebra_mul, hD.map_sum, map_add, coeff_mul, mul_comm (residueCoeffAlgHom hk r b), coeff_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hD.leib, coeff_residueCoeffAlgHom, coeff_residueCoeffAlgHom, coeff_derivationCoeffSeries, coeff_derivationCoeffSeries]
    rw [mul_comm (D _)]
  · ext d
    rw [coeff_derivationCoeffSeries, coeffInSubalgebra_algebraMap, map_zero]
    split_ifs
    · exact hD.const c
    · exact hD.map_zero

theorem coeff_zero_derivationCoeffSeries_of_isDeformationMap (hm : IsDeformationMap τ) (hk : MapsCoeffsInto τ z) (D : z → κ) (f : z) :
    coeff 0 (derivationCoeffSeries hk D f) = D f := by rw [coeff_derivationCoeffSeries, coeffInSubalgebra_at_zero_of_isDeformationMap hm]

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodnessDescendsFromGenericTranslate
