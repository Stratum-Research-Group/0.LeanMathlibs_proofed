import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.SeminormOfPolynomialEvaluation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.BallGaussPointProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PushedValuationInvariant
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {σ : Type}

noncomputable def taylorCoeffPoly {s : ℕ} (q : K → MvPowerSeries σ K) (d : σ →₀ ℕ) (P : MvPolynomial (Fin s) K) :
    MvPolynomial (Fin s) K :=
  ∑ m ∈ P.support, MvPolynomial.monomial m (coeff d (q (P.coeff m)))

theorem taylorCoeffPoly_coeff {s : ℕ} (q : PowerSeriesHom vk K σ) (d : σ →₀ ℕ) (P : MvPolynomial (Fin s) K) (m : Fin s →₀ ℕ) :
    (taylorCoeffPoly q d P).coeff m = coeff d (q (P.coeff m)) := by
  classical
  unfold taylorCoeffPoly
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.1 h, map_zero, map_zero]

theorem eval₂_taylorCoeffPoly {s : ℕ} (i : K →ₐ[k] K') (v : Fin s → K') (q : PowerSeriesHom vk K σ) (d : σ →₀ ℕ) (P : MvPolynomial (Fin s) K) :
    MvPolynomial.eval₂ (i : K →+* K') v (taylorCoeffPoly q d P) =
      ∑ m ∈ P.support, i (coeff d (q (P.coeff m))) * ∏ j ∈ m.support, v j ^ m j := by
  unfold taylorCoeffPoly
  rw [MvPolynomial.eval₂_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.eval₂_monomial]; rfl

variable {s : ℕ} (i : K →ₐ[k] K') (v : Fin s → K') (b : Fin s) (q : PowerSeriesHom vk K σ) (q' ψ : PowerSeriesHom vk K' σ)

theorem coeff_rescaleBy_map (hE : IsExtensionFixing i v q q') (hψ : ∀ f, ψ f = rescaleBy (fun _ => v b) q' f) (g : K) (d : σ →₀ ℕ) :
    coeff d (ψ (i g)) = v b ^ Finsupp.degree d * i (coeff d (q g)) := by
  rw [hψ]; simp only [rescaleBy, coeff_rescale, prod_pow_eq_pow_degree]; rw [hE.1]

theorem rescaleBy_var_eq_C (hE : IsExtensionFixing i v q q') (hψ : ∀ f, ψ f = rescaleBy (fun _ => v b) q' f) (a : Fin s) :
    ψ (v a) = MvPowerSeries.C (v a) := by
  classical
  rw [hψ]
  ext d
  simp only [rescaleBy, coeff_rescale, prod_pow_eq_pow_degree, hE.2 a, coeff_C]
  split_ifs with h
  · subst h; simp
  · simp

theorem coeff_rescaleBy_eval₂ (hE : IsExtensionFixing i v q q') (hψ : ∀ f, ψ f = rescaleBy (fun _ => v b) q' f) (P : MvPolynomial (Fin s) K)
    (d : σ →₀ ℕ) : coeff d (ψ (MvPolynomial.eval₂ (i : K →+* K') v P)) =
      v b ^ Finsupp.degree d * MvPolynomial.eval₂ (i : K →+* K') v (taylorCoeffPoly q d P) := by
  rw [MvPolynomial.eval₂_eq, eval₂_taylorCoeffPoly, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, map_prod]
  simp only [map_pow, rescaleBy_var_eq_C i v b q q' ψ hE hψ]
  have e : ∏ x ∈ m.support, (MvPowerSeries.C (v x) : MvPowerSeries σ K') ^ m x =
      MvPowerSeries.C (∏ x ∈ m.support, v x ^ m x) := by rw [map_prod]; simp [map_pow]
  rw [e, coeff_mul_C]
  show coeff d (ψ (i (P.coeff m))) * _ = _
  rw [coeff_rescaleBy_map i v b q q' ψ hE hψ]
  ring

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.BallGaussPointProperties
