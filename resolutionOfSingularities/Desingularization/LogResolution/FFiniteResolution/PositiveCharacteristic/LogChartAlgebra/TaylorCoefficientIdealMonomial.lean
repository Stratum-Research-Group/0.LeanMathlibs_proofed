import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.TaylorCoefficientIdeal
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

namespace TaylorCoefficientIdeals
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem hasCoeffsIn_X (R : Subalgebra k K) {σ : Type} (a : σ) : HasCoeffsIn (R : Set K) (X a : MvPowerSeries σ K) := by
  classical
  intro d; rw [coeff_X]; split_ifs
  · exact R.one_mem
  · exact R.zero_mem

theorem hasCoeffsIn_X_mul_X (R : Subalgebra k K) {σ : Type} (a b : σ) :
    HasCoeffsIn (R : Set K) (X a * X b : MvPowerSeries σ K) := by
  classical
  intro d; rw [X_def, X_def, monomial_mul_monomial, coeff_monomial]; split_ifs
  · simpa using R.one_mem
  · exact R.zero_mem

theorem hasCoeffsIn_add (R : Subalgebra k K) {σ : Type} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F)
    (hG : HasCoeffsIn (R : Set K) G) : HasCoeffsIn (R : Set K) (F + G) := fun d => by
  rw [map_add]; exact R.add_mem (hF d) (hG d)

theorem hasCoeffsIn_formalGroupLaw (R : Subalgebra k K) {σ : Type} (ε : σ → Bool) (i : σ) :
    HasCoeffsIn (R : Set K) (formalGroupLaw (K := K) ε i) := by
  unfold formalGroupLaw
  refine hasCoeffsIn_add R (hasCoeffsIn_add R (hasCoeffsIn_X R _) (hasCoeffsIn_X R _)) ?_
  split_ifs
  · exact hasCoeffsIn_X_mul_X R _ _
  · intro d; rw [map_zero]; exact R.zero_mem

theorem coeffSpan_coeffSpan_subset (hSA : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesMapProperties k) (hTP : TaylorMapExistsUniqueAtPoint k) {π : IdealSheaf k K} {R : Subalgebra k K} (hpt : IsPoint R)
    (c : LogCoordinates R (π R)) (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) (hT : IsIntegralTaylorMap π R c τ)
    (J : Set K) : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.coeffSpan R τ (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.coeffSpan R τ J) ⊆ Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.coeffSpan R τ J := by
  rw [← hSA.DD_dbl τ τ hT.2.2]
  exact hSA.coeffSpan_subst_subset (c := formalGroupLaw isMultiplicativeCoord) (fun i => ⟨hasCoeffsIn_formalGroupLaw R _ i, constantCoeff_formalGroupLaw _ i⟩)
    (fun f => compExpansion_eq_subst_formalGroupLaw hTP hpt c τ hT.1 hT.2.1 f)

theorem coeffSpan_eq_of_isReparametrization (hSA : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesMapProperties k) (hPowerSeriesHomExtensionLaws : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesHomExtensionLaws k) {σ σ' : Type} [Fintype σ] [DecidableEq σ]
    [Fintype σ'] {R : Subalgebra k K} {τ : K → MvPowerSeries σ' K} {τ' : K → MvPowerSeries σ K}
    {cc : σ → MvPowerSeries σ' K} (hc : IsReparametrization R cc) (h : ∀ f, τ f = subst cc (τ' f)) (J : Set K) :
    Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.coeffSpan R τ J = Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.coeffSpan R τ' J := by
  obtain ⟨hnc, e, hdet⟩ := hc
  obtain ⟨c', hc', hinv⟩ := hPowerSeriesHomExtensionLaws.inv cc e.symm hnc hdet
  apply subset_antisymm
  · exact hSA.coeffSpan_subst_subset hnc h
  · exact hSA.coeffSpan_subst_subset hc' (fun f => by rw [h, hinv])

theorem exists_isIntegralTaylorMap (hTP : TaylorMapExistsUniqueAtPoint k) {π : IdealSheaf k K} {R : Subalgebra k K} (hpt : IsPoint R) (c : LogCoordinates R (π R)) :
    ∃ τ, IsIntegralTaylorMap π R c τ := by
  obtain ⟨τ, h0, ht, hk⟩ := (hTP K π R hpt c).1 1
  exact ⟨τ, h0, ht, hk R.one_mem⟩

theorem hasTaylorMap_of_isLogRegular (hTP : TaylorMapExistsUniqueAtPoint k) {π : IdealSheaf k K} {R : Subalgebra k K} (hpt : IsPoint R) (hg : IsLogRegular π R) :
    HasTaylorMap π R := by
  obtain ⟨c⟩ := hg
  obtain ⟨τ, hτ⟩ := exists_isIntegralTaylorMap hTP hpt c
  exact ⟨c, τ, hτ⟩

theorem taylorCoefficientIdeal_eq_coeffSpan_of_isLogTaylorTranslation (hSA : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesMapProperties k) (hPowerSeriesHomExtensionLaws : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesHomExtensionLaws k) (hTP : TaylorMapExistsUniqueAtPoint k) (hTC : TaylorMapsDifferByReparam k)
    {π I : IdealSheaf k K} {R : Subalgebra k K} (hpt : IsPoint R) (hπ : π R ⊆ R) (c' : LogCoordinates R (π R))
    (τ' : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin c'.r ⊕ Fin c'.c ⊕ Fin c'.d) K) (h0 : ∀ f, constantCoeff (τ' f) = f)
    (ht : IsLogTaylorTranslation c' 1 τ') : taylorCoefficientIdeal π I R = Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.coeffSpan R τ' (I R) := by
  obtain ⟨τ1, hτ1⟩ := exists_isIntegralTaylorMap hTP hpt c'
  obtain ⟨c, τ, hT, he⟩ := exists_taylorCoefficientIdeal_eq_coeffSpan (I := I) ⟨c', τ1, hτ1⟩
  rw [he]
  obtain ⟨cc, hcc, hf⟩ := hTC K π R hpt hπ c c' τ τ' ⟨hT.1, hT.2.1⟩ ⟨h0, ht⟩
  exact coeffSpan_eq_of_isReparametrization hSA hPowerSeriesHomExtensionLaws hcc hf (I R)

theorem isTaylorCoeffIdeal_taylorCoefficientIdeal {π I : IdealSheaf k K} {R : Subalgebra k K} (h : HasTaylorMap π R) : IsTaylorCoeffIdeal π I (taylorCoefficientIdeal π I) R := by
  obtain ⟨c, τ, hT, he⟩ := exists_taylorCoefficientIdeal_eq_coeffSpan (I := I) h
  exact ⟨c, τ, hT.1, hT.2.1, he⟩

theorem spanIn_spanIn (R : Subalgebra k K) (S : Set K) : spanIn R (spanIn R S) = spanIn R S := by
  unfold spanIn; rw [Submodule.span_eq]

theorem spanIn_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : spanIn R S ⊆ R := by
  intro x hx
  refine Submodule.span_induction (p := fun x _ => x ∈ R) (fun y hy => h hy) R.zero_mem
    (fun _ _ _ _ ha hb => R.add_mem ha hb) (fun a _ _ hx => ?_) hx
  rw [Algebra.smul_def]; exact R.mul_mem a.2 hx

theorem coeffSpan_subset {R : Subalgebra k K} {σ : Type} {τ : K → MvPowerSeries σ K} (hk : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f))
    {J : Set K} (hJ : J ⊆ R) : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.coeffSpan R τ J ⊆ R := by
  apply spanIn_subset
  rintro g ⟨f, hf, d, rfl⟩
  exact hk f (hJ hf) d

theorem isMonomialIdeal_taylorCoefficientIdeal (hSA : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesMapProperties k) (hTP : TaylorMapExistsUniqueAtPoint k) (hML : TaylorStableIdealMonomial k) (hMonomialsMemMono : MonomialsMemMono k) {π I : IdealSheaf k K}
    {R : Subalgebra k K} (hpt : IsPoint R) (hπ : π R ⊆ R) (hI : I R ⊆ R) (h : HasTaylorMap π R) :
    IsMonomialIdeal π (taylorCoefficientIdeal π I) R := by
  obtain ⟨c, τ, hT, he⟩ := exists_taylorCoefficientIdeal_eq_coeffSpan (I := I) h
  have hsub : taylorCoefficientIdeal π I R ⊆ R := he ▸ coeffSpan_subset hT.2.2 hI
  have hspan : spanIn R (taylorCoefficientIdeal π I R) = taylorCoefficientIdeal π I R := by rw [he]; exact spanIn_spanIn R _
  have hst : ∀ f ∈ taylorCoefficientIdeal π I R, HasCoeffsIn (taylorCoefficientIdeal π I R) (τ f) := by
    rw [he]
    intro f hf d
    exact coeffSpan_coeffSpan_subset hSA hTP hpt c τ hT (I R) (Submodule.subset_span ⟨f, hf, d, rfl⟩)
  have hM := hML K π R hpt c τ (taylorCoefficientIdeal π I R) hT.1 hT.2.1 hsub hspan hst
  unfold IsMonomialIdeal
  apply subset_antisymm
  · intro x hx
    rw [hM] at hx
    refine Submodule.span_mono ?_ hx
    rintro y ⟨hy, a, ha, rfl⟩
    exact ⟨hy, (hMonomialsMemMono K π R hpt hπ c a ha).1⟩
  · intro x hx
    rw [← hspan]
    exact Submodule.span_mono Set.inter_subset_left hx

theorem radicalIn_mono {R : Subalgebra k K} {S T : Set K} (h : S ⊆ T) : radicalIn R S ⊆ radicalIn R T := by
  rintro f ⟨hf, n, hn⟩
  exact ⟨hf, n, Submodule.span_mono h hn⟩

theorem subset_taylorCoefficientIdeal (hSA : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesMapProperties k) {π I : IdealSheaf k K} {R : Subalgebra k K} (h : HasTaylorMap π R) : I R ⊆ taylorCoefficientIdeal π I R := by
  obtain ⟨c, τ, hT, he⟩ := exists_taylorCoefficientIdeal_eq_coeffSpan (I := I) h
  rw [he]; exact hSA.subset_coeffSpan hT.1

end TaylorCoefficientIdeals
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
