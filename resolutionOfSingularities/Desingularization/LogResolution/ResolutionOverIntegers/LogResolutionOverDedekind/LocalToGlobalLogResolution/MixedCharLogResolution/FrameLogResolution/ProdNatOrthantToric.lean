import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ToricMonomialSplitting
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension MvPolynomial

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitToricChart

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem unitMonomial_append_zero {r₁ b : ℕ} (e : Fin (r₁ + b) → Kˣ) (a : Fin r₁ → ℤ) :
    unitMonomial e (Fin.append a 0) = unitMonomial (fun i => e (Fin.castAdd b i)) a := by
  simp [unitMonomial, Fin.prod_univ_add]

theorem unitMonomial_append_single {r₁ b : ℕ} (e : Fin (r₁ + b) → Kˣ) (j : Fin b) :
    unitMonomial e (Fin.append 0 (Pi.single j 1)) = ((e (Fin.natAdd r₁ j) : Kˣ) : K) := by
  simp only [unitMonomial, Fin.prod_univ_add, Fin.append_left, Fin.append_right, Pi.zero_apply, zpow_zero,
    Finset.prod_const_one, one_mul]
  rw [Finset.prod_eq_single j (fun x _ hx => by simp [hx]) (fun h => absurd (Finset.mem_univ j) h)]
  simp

end
end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitToricChart
