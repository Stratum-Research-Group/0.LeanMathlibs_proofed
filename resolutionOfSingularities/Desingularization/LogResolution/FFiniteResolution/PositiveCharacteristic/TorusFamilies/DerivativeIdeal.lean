import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.TaylorCoefficients
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.DerivativeIdeals
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k : Type u} [Field k]
variable {K : Type u} [Field K] [Algebra k K]

theorem hasCoeffsIn_of_isLogTaylorTranslation (hTP : LogCharts.TaylorMapExistsUniqueAtPoint k) {π : IdealSheaf k K} {R : Subalgebra k K} (hpt : IsPoint R)
    (c : LogCoordinates R (π R)) (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K)
    (hm : ∀ f, constantCoeff (τ f) = f) (ht : IsLogTaylorTranslation c 1 τ) : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f) := by
  obtain ⟨τ', hm', ht', hk'⟩ := (hTP K π R hpt c).1 1
  have : τ = τ' := (hTP K π R hpt c).2 τ τ' hm hm' (fun i => (ht.1 i).trans (ht'.1 i).symm)
    (fun i => (ht.2.1 i).trans (ht'.2.1 i).symm) (fun i => (ht.2.2 i).trans (ht'.2.2 i).symm)
  subst this
  exact hk' R.one_mem

theorem lowDegreeSeriesCoeffs_subset_spanIn_of_subst (hB : BallTranslationProperties k) {σ σ' : Type} [Finite σ] {R : Subalgebra k K} {I : Set K} {n : ℕ}
    (τ : K → MvPowerSeries σ' K) (τ' : K → MvPowerSeries σ K) (cc : σ → MvPowerSeries σ' K)
    (hnc : HasZeroConstantCoeffIn (R : Set K) cc) (h : ∀ f ∈ I, τ f = subst cc (τ' f)) : lowDegreeSeriesCoeffs τ I n ⊆ spanIn R (lowDegreeSeriesCoeffs τ' I n) := by
  rintro _ ⟨f, hf, d, hd, rfl⟩
  rw [h f hf]
  exact spanIn_mono (by rintro g ⟨d', hd', rfl⟩; exact ⟨f, hf, d', hd'.trans hd, rfl⟩) (hB.deg cc (τ' f) hnc d)

theorem isChartTaylor_of_isLogTaylorTranslation {π : IdealSheaf k K} {R : Subalgebra k K} (c : LogCoordinates R (π R))
    (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) (hm : ∀ f, constantCoeff (τ f) = f)
    (ht : IsLogTaylorTranslation c 1 τ) : LogCharts.IsTaylorMap (k := k) c.e c.y c.W 1 τ := ⟨hm, ht.1, ht.2.1, ht.2.2⟩

theorem lowDegreeSeriesCoeffs_subset_taylorCoeffs {π : IdealSheaf k K} {R : Subalgebra k K} (c : LogCoordinates R (π R))
    (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) (hm : ∀ f, constantCoeff (τ f) = f)
    (ht : IsLogTaylorTranslation c 1 τ) {I : Set K} {n : ℕ} : lowDegreeSeriesCoeffs τ I n ⊆ taylorCoeffs π R I n := fun _ hx => ⟨c, τ, hm, ht, hx⟩

theorem taylorCoeffs_subset_spanIn_lowDegreeSeriesCoeffs (hTC : LogCharts.TaylorMapsDifferByReparam k) (hB : BallTranslationProperties k) {π : IdealSheaf k K} {R : Subalgebra k K} (hpt : IsPoint R)
    (hπ : π R ⊆ R) (c : LogCoordinates R (π R)) (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K)
    (hm : ∀ f, constantCoeff (τ f) = f) (ht : IsLogTaylorTranslation c 1 τ) {I : Set K} {n : ℕ} :
    taylorCoeffs π R I n ⊆ spanIn R (lowDegreeSeriesCoeffs τ I n) := by
  rintro g ⟨c', τ', hm', ht', f, hf, d, hd, rfl⟩
  obtain ⟨cc, hcc, hsub⟩ := hTC K π R hpt hπ c' c τ' τ (isChartTaylor_of_isLogTaylorTranslation c' τ' hm' ht') (isChartTaylor_of_isLogTaylorTranslation c τ hm ht)
  exact lowDegreeSeriesCoeffs_subset_spanIn_of_subst hB τ' τ cc hcc.1 (fun f _ => hsub f) ⟨f, hf, d, hd, rfl⟩

theorem derivativeIdeal_eq_spanIn_lowDegreeSeriesCoeffs (hTC : LogCharts.TaylorMapsDifferByReparam k) (hB : BallTranslationProperties k) {π J : IdealSheaf k K} {R : Subalgebra k K} (hpt : IsPoint R)
    (hπ : π R ⊆ R) (c : LogCoordinates R (π R)) (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K)
    (hm : ∀ f, constantCoeff (τ f) = f) (ht : IsLogTaylorTranslation c 1 τ) {n : ℕ} :
    taylorCoeffIdeal π J n R = spanIn R (lowDegreeSeriesCoeffs τ (J R) n) :=
  Set.Subset.antisymm (spanIn_subset_of_subset_spanIn (taylorCoeffs_subset_spanIn_lowDegreeSeriesCoeffs hTC hB hpt hπ c τ hm ht)) (spanIn_mono (lowDegreeSeriesCoeffs_subset_taylorCoeffs c τ hm ht))

theorem taylorCoeffs_subset_of_subset (hTP : LogCharts.TaylorMapExistsUniqueAtPoint k) {π : IdealSheaf k K} {R : Subalgebra k K} (hpt : IsPoint R) {I : Set K}
    (hI : I ⊆ R) {n : ℕ} : taylorCoeffs π R I n ⊆ R := by
  rintro g ⟨c, τ, hm, ht, f, hf, d, hd, rfl⟩
  exact hasCoeffsIn_of_isLogTaylorTranslation hTP hpt c τ hm ht f (hI hf) d

theorem isPreserved_spanIn_taylorCoeffs (hST : TaylorSubstitutionOfLogSubmersive k) (hK : PreservationProperties k) {π : IdealSheaf k K} {R : Subalgebra k K} (hpt : IsPoint R)
    (hπ : π R ⊆ R) (hne : ∃ f ∈ π R, f ≠ 0) {I : Set K} {n : ℕ} (p : LocalPresentation k K) (hpR : Preserves p.τ R)
    (hpI : Preserves p.τ I) (hrad : ∀ f ∈ π R, HasCoeffsIn (radicalIn R (π R)) (p.τ f)) :
    Preserves p.τ (spanIn R (taylorCoeffs π R I n)) := by
  intro f hf
  refine hK.kspan p.τ hpR ?_ f hf
  rintro g ⟨c, τ, hm, ht, f, hfI, d, hd, rfl⟩
  have hc := (hST π R c τ hpt hπ hne hm ht ⟨Fin p.N, inferInstance, fun f => p.τ f⟩ p.τ (fun _ => rfl)
    p.id0 hpR hrad).2.1
  exact hasCoeffsIn_spanIn_of_seriesCommute p.τ τ hc hpI (fun x hx => subset_spanIn (lowDegreeSeriesCoeffs_subset_taylorCoeffs c τ hm ht hx)) hfI hd
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.DerivativeIdeals
