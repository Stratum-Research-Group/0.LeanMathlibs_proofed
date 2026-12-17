import Desingularization.SemistableReduction.SeriesFamilies.SeriesOverSubalgebra
open MvPowerSeries

namespace Desingularization.SemistableReduction.BallFamilies.DenominatorsAlongUnitSection
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

theorem coeSeries_C (A : Subalgebra k K) (a : A) : coeSeries A (C a : MvPowerSeries σ A) = C (a : K) := by
  simp [coeSeries]

theorem coeSeries_X (A : Subalgebra k K) (i : σ) : coeSeries A (X i : MvPowerSeries σ A) = X i := by
  simp [coeSeries]

theorem coeSeries_algebraMap (A : Subalgebra k K) (p : MvPolynomial σ A) :
    coeSeries A (algebraMap (MvPolynomial σ A) (MvPowerSeries σ A) p) = coeSeries A (p : MvPowerSeries σ A) := by
  rw [MvPowerSeries.algebraMap_apply', Algebra.algebraMap_self, MvPowerSeries.map_id]; rfl

theorem exists_flat_toSeries_of_etale (hS : DeformationExtensionProperties k) [Finite σ] (τ : SeriesAlgHom k K σ) (A : Subalgebra k K)
    (B : Subalgebra k (MvPowerSeries σ K)) (t : MvPolynomial σ A →+* B) (hτ : IsDeformation τ) (hN : IsNoetherianRing A)
    (hK : PreservesCoeffs τ A) (hV : IsStructureMapVia τ A B t) (ht : t.Etale) :
    ∃ j : B →+* MvPowerSeries σ A, j.Flat ∧ ∀ b : B, coeSeries A (j b) = b := by
  obtain ⟨θ, -, hX, hC, -, hS'⟩ := hS.til τ hτ
  obtain ⟨hB, hVX, hVC⟩ := hV
  have hK' : PreservesCoeffs τ ((A.toSubring.toAddSubgroup : AddSubgroup K) : Set K) := hK
  have h1 : ∀ F, HasCoeffsIn (A : Set K) F →
      HasCoeffsIn (A : Set K) ((θ : MvPowerSeries σ K →+* MvPowerSeries σ K) F) := fun F hF => (hS' _ hK' F).mpr hF
  have h2 : ∀ F, HasCoeffsIn (A : Set K) F →
      HasCoeffsIn (A : Set K) ((θ.symm : MvPowerSeries σ K →+* MvPowerSeries σ K) F) := fun F hF =>
    (hS' _ hK' (θ.symm F)).mp (by simpa using hF)
  let r1 := restrictEndo A _ h1
  let r2 := restrictEndo A _ h2
  let j' := r2.comp (toSeriesOverSubalgebra A B hB)
  have hcomp : j'.comp t = algebraMap (MvPolynomial σ A) (MvPowerSeries σ A) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      apply coeSeries_injective A
      rw [coeSeries_algebraMap]
      show coeSeries A (r2 (toSeriesOverSubalgebra A B hB (t _))) = _
      rw [coeSeries_restrictEndo, coeSeries_toSeriesOverSubalgebra, hVC a, MvPolynomial.coe_C, coeSeries_C, ← hC a]
      simp
    · intro i
      apply coeSeries_injective A
      rw [coeSeries_algebraMap]
      show coeSeries A (r2 (toSeriesOverSubalgebra A B hB (t _))) = _
      rw [coeSeries_restrictEndo, coeSeries_toSeriesOverSubalgebra, hVX i, MvPolynomial.coe_X, coeSeries_X]
      show θ.symm (X i) = X i
      rw [AlgEquiv.symm_apply_eq, hX]
  have : IsNoetherianRing A := hN
  have hj' : j'.Flat := DenominatorsAlongUnitSection.flat_of_etale_comp t j' ht (by
    rw [hcomp]; exact RingHom.flat_algebraMap_iff.mpr (flat_mvPowerSeries_of_isNoetherianRing σ A))
  have hbij : Function.Bijective r1 := by
    constructor
    · intro F G h
      have := congrArg (coeSeries A) h
      simp only [r1, coeSeries_restrictEndo] at this
      exact coeSeries_injective A (by simpa using this)
    · intro F
      refine ⟨r2 F, coeSeries_injective A ?_⟩
      simp [r1, r2, coeSeries_restrictEndo]
  refine ⟨r1.comp j', hj'.comp (RingHom.Flat.of_bijective hbij), fun b => ?_⟩
  simp [r1, j', r2, coeSeries_restrictEndo, coeSeries_toSeriesOverSubalgebra]

end Desingularization.SemistableReduction.BallFamilies.DenominatorsAlongUnitSection
