import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.TaylorCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.DifferentialIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]
variable {K : Type u} [Field K] [Algebra k K]

theorem hasCoeffsIn_taylor_of_mem (hTP : LogCharts.TaylorMapExistsUnique vk) {π : IdealSheaf vk K} {R : Subalgebra vk.integer K} (hpt : IsPoint R)
    (c : LogCoordinates R (π R)) (τ : K →ₐ[k] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K)
    (hm : ∀ f, constantCoeff (τ f) = f) (ht : IsLogTranslation c 1 τ) : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f) := by
  obtain ⟨τ', hm', ht', hk'⟩ := (hTP K π R hpt c).1 1
  have : τ = τ' := (hTP K π R hpt c).2 τ τ' hm hm' (fun i => (ht.1 i).trans (ht'.1 i).symm)
    (fun i => (ht.2.1 i).trans (ht'.2.1 i).symm) (fun i => (ht.2.2 i).trans (ht'.2.2 i).symm)
  subst this
  exact hk' R.one_mem

theorem lowDegreeCoeffs_subset_span_of_subst (hB : BallPresentationProperties vk) {σ σ' : Type} [Finite σ] {R : Subalgebra vk.integer K} {I : Set K} {n : ℕ}
    (τ : K → MvPowerSeries σ' K) (τ' : K → MvPowerSeries σ K) (cc : σ → MvPowerSeries σ' K)
    (hnc : HasCoeffsInWithoutConstant (R : Set K) cc) (h : ∀ f ∈ I, τ f = subst cc (τ' f)) : lowDegreeCoeffs τ I n ⊆ span R (lowDegreeCoeffs τ' I n) := by
  rintro _ ⟨f, hf, d, hd, rfl⟩
  rw [h f hf]
  exact span_mono (by rintro g ⟨d', hd', rfl⟩; exact ⟨f, hf, d', hd'.trans hd, rfl⟩) (hB.deg cc (τ' f) hnc d)

theorem isTaylorInCoordinates_of_isTaylor {π : IdealSheaf vk K} {R : Subalgebra vk.integer K} (c : LogCoordinates R (π R))
    (τ : K →ₐ[k] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) (hm : ∀ f, constantCoeff (τ f) = f)
    (ht : IsLogTranslation c 1 τ) : LogCharts.IsTaylorMap (k := k) c.e c.y c.W 1 τ := ⟨hm, ht.1, ht.2.1, ht.2.2⟩

theorem lowDegreeCoeffs_subset_taylorCoeffs {π : IdealSheaf vk K} {R : Subalgebra vk.integer K} (c : LogCoordinates R (π R))
    (τ : K →ₐ[k] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) (hm : ∀ f, constantCoeff (τ f) = f)
    (ht : IsLogTranslation c 1 τ) {I : Set K} {n : ℕ} : lowDegreeCoeffs τ I n ⊆ taylorCoeffs π R I n := fun _ hx => ⟨c, τ, hm, ht, hx⟩

theorem taylorCoeffs_subset_span_lowDegreeCoeffs (hTC : LogCharts.TaylorMapsDifferByReparam vk) (hB : BallPresentationProperties vk) {π : IdealSheaf vk K} {R : Subalgebra vk.integer K} (hpt : IsPoint R)
    (hπ : π R ⊆ R) (c : LogCoordinates R (π R)) (τ : K →ₐ[k] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K)
    (hm : ∀ f, constantCoeff (τ f) = f) (ht : IsLogTranslation c 1 τ) {I : Set K} {n : ℕ} :
    taylorCoeffs π R I n ⊆ span R (lowDegreeCoeffs τ I n) := by
  rintro g ⟨c', τ', hm', ht', f, hf, d, hd, rfl⟩
  obtain ⟨cc, hcc, hsub⟩ := hTC K π R hpt hπ c' c τ' τ (isTaylorInCoordinates_of_isTaylor c' τ' hm' ht') (isTaylorInCoordinates_of_isTaylor c τ hm ht)
  exact lowDegreeCoeffs_subset_span_of_subst hB τ' τ cc hcc.1 (fun f _ => hsub f) ⟨f, hf, d, hd, rfl⟩

theorem diffIdeal_eq_span_lowDegreeCoeffs (hTC : LogCharts.TaylorMapsDifferByReparam vk) (hB : BallPresentationProperties vk) {π J : IdealSheaf vk K} {R : Subalgebra vk.integer K} (hpt : IsPoint R)
    (hπ : π R ⊆ R) (c : LogCoordinates R (π R)) (τ : K →ₐ[k] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K)
    (hm : ∀ f, constantCoeff (τ f) = f) (ht : IsLogTranslation c 1 τ) {n : ℕ} :
    taylorCoeffIdeal π J n R = span R (lowDegreeCoeffs τ (J R) n) :=
  Set.Subset.antisymm (span_subset_of_subset_span (taylorCoeffs_subset_span_lowDegreeCoeffs hTC hB hpt hπ c τ hm ht)) (span_mono (lowDegreeCoeffs_subset_taylorCoeffs c τ hm ht))

theorem taylorCoeffs_subset_of_subset (hTP : LogCharts.TaylorMapExistsUnique vk) {π : IdealSheaf vk K} {R : Subalgebra vk.integer K} (hpt : IsPoint R) {I : Set K}
    (hI : I ⊆ R) {n : ℕ} : taylorCoeffs π R I n ⊆ R := by
  rintro g ⟨c, τ, hm, ht, f, hf, d, hd, rfl⟩
  exact hasCoeffsIn_taylor_of_mem hTP hpt c τ hm ht f (hI hf) d

theorem preservesCoeffs_span_taylorCoeffs (hST : LogSubmersiveTaylorSubstitution vk) (hK : CoeffPreservationProperties vk) {π : IdealSheaf vk K} {R : Subalgebra vk.integer K} (hpt : IsPoint R)
    (hπ : π R ⊆ R) (hne : ∃ f ∈ π R, f ≠ 0) {I : Set K} {n : ℕ} (p : LocalPresentation vk K) (hpR : MapsCoeffsInto p.τ R)
    (hpI : MapsCoeffsInto p.τ I) (hrad : ∀ f ∈ π R, HasCoeffsIn (radical R (π R)) (p.τ f)) :
    MapsCoeffsInto p.τ (span R (taylorCoeffs π R I n)) := by
  intro f hf
  refine hK.kspan p.τ hpR ?_ f hf
  rintro g ⟨c, τ, hm, ht, f, hfI, d, hd, rfl⟩
  have hc := (hST π R c τ hpt hπ hne hm ht ⟨Fin p.N, inferInstance, fun f => p.τ f⟩ p.τ (fun _ => rfl)
    p.id0 p.lev hpR hrad).2.1
  exact hasCoeffsIn_span_of_commutesUpToSubstitution p.τ τ hc hpI (fun x hx => mem_span_of_mem (lowDegreeCoeffs_subset_taylorCoeffs c τ hm ht hx)) hfI hd
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.DifferentialIdeals
