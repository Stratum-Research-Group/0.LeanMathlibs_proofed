import Desingularization.SemistableReduction.SeriesFamilies.FlatPowerSeries
open MvPowerSeries

namespace Desingularization.SemistableReduction.BallFamilies.DenominatorsAlongUnitSection
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type} (A : Subalgebra k K)

noncomputable def coeSeries : MvPowerSeries σ A →+* MvPowerSeries σ K := MvPowerSeries.map A.val.toRingHom

theorem coeff_coeSeries (F : MvPowerSeries σ A) (d : σ →₀ ℕ) : coeff d (coeSeries A F) = ((coeff d F : A) : K) := by
  simp [coeSeries]

theorem coeSeries_injective : Function.Injective (coeSeries A (σ := σ)) := by
  intro F G h
  ext d
  simpa [coeff_coeSeries] using congrArg (coeff d) h

theorem hasCoeffsIn_coeSeries (F : MvPowerSeries σ A) : HasCoeffsIn (A : Set K) (coeSeries A F) := fun d => by
  rw [coeff_coeSeries]
  exact (coeff d F : A).2

def liftCoeffs (F : MvPowerSeries σ K) (h : HasCoeffsIn (A : Set K) F) : MvPowerSeries σ A := fun d => ⟨coeff d F, h d⟩

theorem coeSeries_liftCoeffs (F : MvPowerSeries σ K) (h : HasCoeffsIn (A : Set K) F) : coeSeries A (liftCoeffs A F h) = F := by
  ext d
  rw [coeff_coeSeries]
  rfl

noncomputable def restrictEndo (f : MvPowerSeries σ K →+* MvPowerSeries σ K)
    (hf : ∀ F, HasCoeffsIn (A : Set K) F → HasCoeffsIn (A : Set K) (f F)) : MvPowerSeries σ A →+* MvPowerSeries σ A where
  toFun F := liftCoeffs A (f (coeSeries A F)) (hf _ (hasCoeffsIn_coeSeries A F))
  map_one' := coeSeries_injective A (by rw [coeSeries_liftCoeffs]; simp)
  map_mul' F G := coeSeries_injective A (by simp only [coeSeries_liftCoeffs, map_mul])
  map_zero' := coeSeries_injective A (by rw [coeSeries_liftCoeffs]; simp)
  map_add' F G := coeSeries_injective A (by simp only [coeSeries_liftCoeffs, map_add])

theorem coeSeries_restrictEndo (f : MvPowerSeries σ K →+* MvPowerSeries σ K)
    (hf : ∀ F, HasCoeffsIn (A : Set K) F → HasCoeffsIn (A : Set K) (f F)) (F : MvPowerSeries σ A) :
    coeSeries A (restrictEndo A f hf F) = f (coeSeries A F) := coeSeries_liftCoeffs A _ _

noncomputable def toSeriesOverSubalgebra (B : Subalgebra k (MvPowerSeries σ K)) (hB : ∀ b ∈ B, HasCoeffsIn (A : Set K) b) :
    B →+* MvPowerSeries σ A where
  toFun b := liftCoeffs A b (hB b b.2)
  map_one' := coeSeries_injective A (by rw [coeSeries_liftCoeffs]; simp)
  map_mul' F G := coeSeries_injective A (by simp only [coeSeries_liftCoeffs, map_mul]; rfl)
  map_zero' := coeSeries_injective A (by rw [coeSeries_liftCoeffs]; simp)
  map_add' F G := coeSeries_injective A (by simp only [coeSeries_liftCoeffs, map_add]; rfl)

theorem coeSeries_toSeriesOverSubalgebra (B : Subalgebra k (MvPowerSeries σ K)) (hB : ∀ b ∈ B, HasCoeffsIn (A : Set K) b) (b : B) :
    coeSeries A (toSeriesOverSubalgebra A B hB b) = b := coeSeries_liftCoeffs A _ _

end Desingularization.SemistableReduction.BallFamilies.DenominatorsAlongUnitSection
