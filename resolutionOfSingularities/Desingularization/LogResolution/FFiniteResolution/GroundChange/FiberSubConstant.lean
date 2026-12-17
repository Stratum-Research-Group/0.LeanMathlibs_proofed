import Desingularization.LogResolution.FFiniteResolution.GroundChange.PolydiscHull
import Desingularization.LogResolution.OrthonormalFrames.RestrictionToFiber
import Desingularization.LogResolution.AdditivePolynomials.BoundedCoefficients
import Desingularization.CompleteValuedFields.SupNormMul
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FiberCloseToConstant
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.FiniteGeneration Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.ThickLocalUniformization

section
variable {σ : Type} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma charP_mvPowerSeries (p : ℕ) [CharP P p] : CharP (MvPowerSeries σ P) p :=
  charP_of_injective_algebraMap (algebraMap P (MvPowerSeries σ P)).injective p

lemma pow_char_pow_sub_pow_char_pow (p : ℕ) [Fact p.Prime] [CharP P p] (F G : MvPowerSeries σ P) (d : ℕ) :
    F ^ p ^ d - G ^ p ^ d = (F - G) ^ p ^ d := by
  have := charP_mvPowerSeries (σ := σ) (P := P) p
  rw [sub_pow_char_pow]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {n j : ℕ}

lemma norm_coeff_restrictToFiber_le (F : MvPowerSeries (Fin n) P) {B : ℝ} (hF : ∀ I, ‖coeff I F‖ ≤ B) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    ‖coeff I (restrictToFiber (j := j) F)‖ ≤ B := hF _

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}

noncomputable def fiberSubConstant (S : TangentModelData p ι t j) (h : S.M) : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) P :=
  restrictToFiber (j := j) (S.Φ h) - C (ι h)

lemma hasBoundedCoeffs_fiberSubConstant (S : TangentModelData p ι t j) (h : S.M) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (fiberSubConstant S h) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub ⟨‖ι h‖, fun I => norm_coeff_restrictToFiber_le _ (fun I' => S.vc.contr h I') I⟩ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _)

end

lemma algHom_sub_C_pow_char_pow {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
    [Algebra k P] {p m : ℕ} [Fact p.Prime] [CharP P p] (η : K →ₐ[k] P) (Ψ : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) (h : K) (d : ℕ) :
    Ψ (h ^ p ^ d) - C (η (h ^ p ^ d)) = (Ψ h - C (η h)) ^ p ^ d := by
  rw [map_pow, map_pow, map_pow, pow_char_pow_sub_pow_char_pow p]

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FiberCloseToConstant
