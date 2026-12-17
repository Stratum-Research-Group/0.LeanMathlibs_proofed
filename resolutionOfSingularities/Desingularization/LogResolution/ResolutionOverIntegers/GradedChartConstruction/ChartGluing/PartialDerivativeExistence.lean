import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.ChartGluing.PowerSeriesPartialDerivatives
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Unramified.Basic
import Mathlib.RingTheory.Etale.Basic
import Mathlib.Algebra.TrivSqZeroExt.Ideal
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates

universe w

namespace DerivationSections

variable {S : Type w} [CommRing S]

def derivationOfSection (σ : S →+* TrivSqZeroExt S S) (hσ : ∀ s, (σ s).fst = s) : Derivation ℤ S S where
  toLinearMap := AddMonoidHom.toIntLinearMap
    { toFun := fun s => (σ s).snd
      map_zero' := by simp
      map_add' := fun a b => by simp }
  map_one_eq_zero' := by simp
  leibniz' := fun a b => by
    change (σ (a * b)).snd = a • (σ b).snd + b • (σ a).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, hσ, hσ]
    simp only [smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    ring

lemma derivationOfSection_apply (σ : S →+* TrivSqZeroExt S S) (hσ : ∀ s, (σ s).fst = s) (s : S) :
    derivationOfSection σ hσ s = (σ s).snd := rfl

end DerivationSections

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates
