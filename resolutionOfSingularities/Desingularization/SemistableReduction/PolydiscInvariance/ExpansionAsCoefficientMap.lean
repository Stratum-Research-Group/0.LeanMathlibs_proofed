import Desingularization.SemistableReduction.PolydiscInvariance.CorrectionSeries
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.VisibilityDescendsToSpecialization
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ σ' : Type}

theorem rescale_C (a : σ → K) (c : K) : rescale a (C c : MvPowerSeries σ K) = C c := by
  classical
  ext n
  rw [coeff_rescale, coeff_C]
  split_ifs with h
  · subst h
    simp
  · simp

theorem rescale_X (a : σ → K) (i : σ) : rescale a (X i : MvPowerSeries σ K) = C (a i) * X i := by
  classical
  ext n
  rw [coeff_rescale, coeff_C_mul, coeff_X]
  split_ifs with h
  · subst h
    simp
  · simp

theorem apply_coord_eq_of_translatesCoords {q φ : SeriesAlgHom k K σ} {x : σ → K} {ε : σ → Bool} {u : K} (hTr : TranslatesCoords q x ε X 1)
    (hφ : ∀ f, φ f = rescaleSeries (fun _ => u) q f) (i : σ) :
    φ (x i) = if ε i then C (x i) * (1 + C u * X i) else C (x i) + C u * X i := by
  rw [hφ]
  show rescale (fun _ => u) (q (x i)) = _
  rw [hTr i]
  split_ifs <;> simp only [map_mul, map_add, map_one, rescale_C, rescale_X, one_mul]

theorem compExpand_eq_mapCoeffsRingHom (α : SeriesAlgHom k K σ') (φ : SeriesAlgHom k K σ) (f : K) :
    compExpand α φ f = mapCoeffsRingHom (σ' := σ) (α : K →+* MvPowerSeries σ' K) (φ f) := rfl

theorem compExpand_sumComm_eq_mapCoeffsSwapRingHom (α : SeriesAlgHom k K σ') (φ : SeriesAlgHom k K σ) (f : K) :
    (fun d => compExpand φ α f (Finsupp.equivMapDomain (Equiv.sumComm σ' σ) d)) =
      mapCoeffsSwapRingHom (σ := σ') (φ : K →+* MvPowerSeries σ K) (α f) := by
  ext d
  show compExpand φ α f _ = coeff d (mapCoeffsSwapRingHom (σ := σ') (φ : K →+* MvPowerSeries σ K) (α f))
  rw [coeff_mapCoeffsSwapRingHom]
  show coeff (splitMonomial (Finsupp.equivMapDomain (Equiv.sumComm σ' σ) d)).1
    (φ (coeff (splitMonomial (Finsupp.equivMapDomain (Equiv.sumComm σ' σ) d)).2 (α f))) = _
  rw [splitMonomial_equivMapDomain_sumComm]
  rfl

theorem hasCoeffsIn_X (R : Subalgebra k K) {ι : Type} (j : ι) : HasCoeffsIn (R : Set K) (X j : MvPowerSeries ι K) := by
  classical
  intro d
  rw [coeff_X]
  split_ifs
  · exact R.one_mem
  · exact R.zero_mem

theorem hasCoeffsIn_rename_inlEmbedding {R : Subalgebra k K} {A : MvPowerSeries σ' K} (hA : HasCoeffsIn (R : Set K) A) :
    HasCoeffsIn (R : Set K) (rename (inlEmbedding σ' σ) A) := by
  classical
  intro d
  rw [coeff_rename_inlEmbedding]
  split_ifs
  · exact hA _
  · exact R.zero_mem

end Desingularization.SemistableReduction.CubeTranslations.VisibilityDescendsToSpecialization
