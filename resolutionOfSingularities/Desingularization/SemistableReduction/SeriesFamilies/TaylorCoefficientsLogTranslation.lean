import Desingularization.SemistableReduction.SeriesFamilies.TaylorCoefficientIdeal
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.TaylorCoeffIdeal
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k : Type u} [Field k]
variable {K : Type u} [Field K] [Algebra k K]

theorem hasCoeffsIn_of_isLogTranslation (hTP : LogCharts.ExistsUniqueTaylorMapAtPoint k) {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (hpt : IsPoint R)
    (c : Desingularization.LogRegularModels.LogCoordinates R (π R)) (τ : K →ₐ[k] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K)
    (hm : ∀ f, constantCoeff (τ f) = f) (ht : IsLogTranslation c 1 τ) : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f) := by
  obtain ⟨τ', hm', ht', hk'⟩ := (hTP K π R hpt c).1 1
  have : τ = τ' := (hTP K π R hpt c).2 τ τ' hm hm' (fun i => (ht.1 i).trans (ht'.1 i).symm)
    (fun i => (ht.2.1 i).trans (ht'.2.1 i).symm) (fun i => (ht.2.2 i).trans (ht'.2.2 i).symm)
  subst this
  exact hk' R.one_mem

theorem lowDegreeCoeffs_subset_spanIn_of_subst (hB : LogChartBallPresentationProperties k) {σ σ' : Type} [Finite σ] {R : Subalgebra k K} {I : Set K} {n : ℕ}
    (τ : K → MvPowerSeries σ' K) (τ' : K → MvPowerSeries σ K) (cc : σ → MvPowerSeries σ' K)
    (hnc : HasZeroConstantCoeffIn (R : Set K) cc) (h : ∀ f ∈ I, τ f = subst cc (τ' f)) : lowDegreeCoeffs τ I n ⊆ Desingularization.LogRegularModels.spanIn R (lowDegreeCoeffs τ' I n) := by
  rintro _ ⟨f, hf, d, hd, rfl⟩
  rw [h f hf]
  exact spanIn_mono (by rintro g ⟨d', hd', rfl⟩; exact ⟨f, hf, d', hd'.trans hd, rfl⟩) (hB.deg cc (τ' f) hnc d)

theorem isTaylorMap_of_isLogTranslation {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (c : Desingularization.LogRegularModels.LogCoordinates R (π R))
    (τ : K →ₐ[k] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) (hm : ∀ f, constantCoeff (τ f) = f)
    (ht : IsLogTranslation c 1 τ) : LogCharts.IsTaylorMap (k := k) c.e c.y c.W 1 τ := ⟨hm, ht.1, ht.2.1, ht.2.2⟩

theorem lowDegreeCoeffs_subset_taylorCoeffs {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (c : Desingularization.LogRegularModels.LogCoordinates R (π R))
    (τ : K →ₐ[k] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) (hm : ∀ f, constantCoeff (τ f) = f)
    (ht : IsLogTranslation c 1 τ) {I : Set K} {n : ℕ} : lowDegreeCoeffs τ I n ⊆ taylorCoeffs π R I n := fun _ hx => ⟨c, τ, hm, ht, hx⟩

theorem taylorCoeffs_subset_spanIn_lowDegreeCoeffs (hTC : LogCharts.TaylorMapUniqueUpToReparametrization k) (hB : LogChartBallPresentationProperties k) {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (hpt : IsPoint R)
    (hπ : π R ⊆ R) (c : Desingularization.LogRegularModels.LogCoordinates R (π R)) (τ : K →ₐ[k] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K)
    (hm : ∀ f, constantCoeff (τ f) = f) (ht : IsLogTranslation c 1 τ) {I : Set K} {n : ℕ} :
    taylorCoeffs π R I n ⊆ Desingularization.LogRegularModels.spanIn R (lowDegreeCoeffs τ I n) := by
  rintro g ⟨c', τ', hm', ht', f, hf, d, hd, rfl⟩
  obtain ⟨cc, hcc, hsub⟩ := hTC K π R hpt hπ c' c τ' τ (isTaylorMap_of_isLogTranslation c' τ' hm' ht') (isTaylorMap_of_isLogTranslation c τ hm ht)
  exact lowDegreeCoeffs_subset_spanIn_of_subst hB τ' τ cc hcc.1 (fun f _ => hsub f) ⟨f, hf, d, hd, rfl⟩

theorem taylorCoeffIdeal_eq_spanIn_lowDegreeCoeffs (hTC : LogCharts.TaylorMapUniqueUpToReparametrization k) (hB : LogChartBallPresentationProperties k) {π J : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (hpt : IsPoint R)
    (hπ : π R ⊆ R) (c : Desingularization.LogRegularModels.LogCoordinates R (π R)) (τ : K →ₐ[k] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K)
    (hm : ∀ f, constantCoeff (τ f) = f) (ht : IsLogTranslation c 1 τ) {n : ℕ} :
    taylorCoeffIdeal π J n R = Desingularization.LogRegularModels.spanIn R (lowDegreeCoeffs τ (J R) n) :=
  Set.Subset.antisymm (spanIn_subset_of_subset_spanIn (taylorCoeffs_subset_spanIn_lowDegreeCoeffs hTC hB hpt hπ c τ hm ht)) (spanIn_mono (lowDegreeCoeffs_subset_taylorCoeffs c τ hm ht))

theorem taylorCoeffs_subset_of_subset (hTP : LogCharts.ExistsUniqueTaylorMapAtPoint k) {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (hpt : IsPoint R) {I : Set K}
    (hI : I ⊆ R) {n : ℕ} : taylorCoeffs π R I n ⊆ R := by
  rintro g ⟨c, τ, hm, ht, f, hf, d, hd, rfl⟩
  exact hasCoeffsIn_of_isLogTranslation hTP hpt c τ hm ht f (hI hf) d

theorem preservesCoeffs_spanIn_taylorCoeffs (hST : LogSubmersiveTaylorSubstitution k) (hK : CoeffPreservationProperties k) {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (hpt : IsPoint R)
    (hπ : π R ⊆ R) (hne : ∃ f ∈ π R, f ≠ 0) {I : Set K} {n : ℕ} (p : LocalPresentation k K) (hpR : PreservesCoeffs p.τ R)
    (hpI : PreservesCoeffs p.τ I) (hrad : ∀ f ∈ π R, HasCoeffsIn (Desingularization.LogRegularModels.radical R (π R)) (p.τ f)) :
    PreservesCoeffs p.τ (Desingularization.LogRegularModels.spanIn R (taylorCoeffs π R I n)) := by
  intro f hf
  refine hK.kspan p.τ hpR ?_ f hf
  rintro g ⟨c, τ, hm, ht, f, hfI, d, hd, rfl⟩
  have hc := (hST π R c τ hpt hπ hne hm ht ⟨Fin p.N, inferInstance, fun f => p.τ f⟩ p.τ (fun _ => rfl)
    p.id0 hpR hrad).2.1
  exact hasCoeffsIn_spanIn_of_seriesCommute p.τ τ hc hpI (fun x hx => mem_spanIn_of_mem (lowDegreeCoeffs_subset_taylorCoeffs c τ hm ht hx)) hfI hd
end Desingularization.SemistableReduction.BallFamilies.TaylorCoeffIdeal
