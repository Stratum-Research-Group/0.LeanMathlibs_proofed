import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ToricAdicChartOfOrthant
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitToricChart

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isNoetherianRing_of_toricAdicChart [IsNoetherianRing k] {p : ℕ} {A : Subalgebra k K} {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}
    {e : Fin r → Kˣ} {α β : Fin r → ℤ} (T : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A Q e α β) : IsNoetherianRing A :=
  T.noeth

theorem unitMonomial_mem_of_toricAdicChart {p : ℕ} {A : Subalgebra k K} {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}
    {e : Fin r → Kˣ} {α β : Fin r → ℤ} (T : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A Q e α β) {q : Fin r → ℤ} (hq : q ∈ Q) :
    unitMonomial e q ∈ A :=
  T.emem q hq

theorem unitMonomial_ne_zero {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : unitMonomial e a ≠ 0 := Units.ne_zero _

theorem unitMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a c : Fin r → ℤ) : unitMonomial e (a + c) = unitMonomial e a * unitMonomial e c := by
  simp [unitMonomial, zpow_add, Finset.prod_mul_distrib]

theorem unitMonomial_zero {r : ℕ} (e : Fin r → Kˣ) : unitMonomial e 0 = 1 := by simp [unitMonomial]

theorem unitMonomial_nsmul {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) (n : ℕ) : unitMonomial e (n • a) = unitMonomial e a ^ n := by
  induction n with
  | zero => rw [zero_smul, pow_zero, unitMonomial_zero]
  | succ n ih => rw [succ_nsmul, unitMonomial_add, ih, pow_succ]

theorem unitMonomial_append_one {r₁ b : ℕ} (e : Fin (r₁ + b) → Kˣ) (a : Fin r₁ → ℤ) :
    unitMonomial e (Fin.append a 1) = unitMonomial (fun i => e (Fin.castAdd b i)) a * ∏ j : Fin b, ((e (Fin.natAdd r₁ j) : Kˣ) : K) := by
  simp [unitMonomial, Fin.prod_univ_add]

theorem unitMonomial_zero_append_one {r₁ b : ℕ} (e : Fin (r₁ + b) → Kˣ) :
    unitMonomial e (Fin.append (0 : Fin r₁ → ℤ) 1) = ∏ j : Fin b, ((e (Fin.natAdd r₁ j) : Kˣ) : K) := by
  simp [unitMonomial, Fin.prod_univ_add]

end
end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitToricChart
