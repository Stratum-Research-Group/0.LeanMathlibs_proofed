import Desingularization.SemistableReduction.LogChartAlgebra.TaylorCoeffSpan
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

namespace TaylorCoeffSpans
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

theorem coeffSpan_coeffSpan_subset (hSA : Desingularization.SemistableReduction.BallFamilies.CoeffSpanProperties k) (hTP : ExistsUniqueTaylorMapAtPoint k) {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (hpt : IsPoint R)
    (c : Desingularization.LogRegularModels.LogCoordinates R (π R)) (τ : K →ₐ[k] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) (hT : IsIntegralTaylorMap π R c τ)
    (J : Set K) : Desingularization.SemistableReduction.BallFamilies.coeffSpan R τ (Desingularization.SemistableReduction.BallFamilies.coeffSpan R τ J) ⊆ Desingularization.SemistableReduction.BallFamilies.coeffSpan R τ J := by
  rw [← hSA.DD_dbl τ τ hT.2.2]
  exact hSA.coeffSpan_subst_subset (c := formalGroupLaw isMultiplicativeCoord) (fun i => ⟨hasCoeffsIn_formalGroupLaw R _ i, constantCoeff_formalGroupLaw _ i⟩)
    (fun f => compExpand_eq_subst_formalGroupLaw hTP hpt c τ hT.1 hT.2.1 f)

theorem coeffSpan_eq_of_isReparametrization (hSA : Desingularization.SemistableReduction.BallFamilies.CoeffSpanProperties k) (hDeformationExtension : Desingularization.SemistableReduction.BallFamilies.DeformationExtensionProperties k) {σ σ' : Type} [Fintype σ] [DecidableEq σ]
    [Fintype σ'] {R : Subalgebra k K} {τ : K → MvPowerSeries σ' K} {τ' : K → MvPowerSeries σ K}
    {cc : σ → MvPowerSeries σ' K} (hc : IsReparametrization R cc) (h : ∀ f, τ f = subst cc (τ' f)) (J : Set K) :
    Desingularization.SemistableReduction.BallFamilies.coeffSpan R τ J = Desingularization.SemistableReduction.BallFamilies.coeffSpan R τ' J := by
  obtain ⟨hnc, e, hdet⟩ := hc
  obtain ⟨c', hc', hinv⟩ := hDeformationExtension.inv cc e.symm hnc hdet
  apply subset_antisymm
  · exact hSA.coeffSpan_subst_subset hnc h
  · exact hSA.coeffSpan_subst_subset hc' (fun f => by rw [h, hinv])

theorem exists_isIntegralTaylorMap (hTP : ExistsUniqueTaylorMapAtPoint k) {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (hpt : IsPoint R) (c : Desingularization.LogRegularModels.LogCoordinates R (π R)) :
    ∃ τ, IsIntegralTaylorMap π R c τ := by
  obtain ⟨τ, h0, ht, hk⟩ := (hTP K π R hpt c).1 1
  exact ⟨τ, h0, ht, hk R.one_mem⟩

theorem hasTaylorMap_of_isPoint (hTP : ExistsUniqueTaylorMapAtPoint k) {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (hpt : IsPoint R) (hg : Desingularization.LogRegularModels.IsLogRegular π R) :
    HasTaylorMap π R := by
  obtain ⟨c⟩ := hg
  obtain ⟨τ, hτ⟩ := exists_isIntegralTaylorMap hTP hpt c
  exact ⟨c, τ, hτ⟩

theorem taylorCoeffSpan_eq_coeffSpan_of_isLogTranslation (hSA : Desingularization.SemistableReduction.BallFamilies.CoeffSpanProperties k) (hDeformationExtension : Desingularization.SemistableReduction.BallFamilies.DeformationExtensionProperties k) (hTP : ExistsUniqueTaylorMapAtPoint k) (hTC : TaylorMapUniqueUpToReparametrization k)
    {π I : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (hpt : IsPoint R) (hπ : π R ⊆ R) (c' : Desingularization.LogRegularModels.LogCoordinates R (π R))
    (τ' : K →ₐ[k] MvPowerSeries (Fin c'.r ⊕ Fin c'.c ⊕ Fin c'.d) K) (h0 : ∀ f, constantCoeff (τ' f) = f)
    (ht : IsLogTranslation c' 1 τ') : taylorCoeffSpan π I R = Desingularization.SemistableReduction.BallFamilies.coeffSpan R τ' (I R) := by
  obtain ⟨τ1, hτ1⟩ := exists_isIntegralTaylorMap hTP hpt c'
  obtain ⟨c, τ, hT, he⟩ := exists_taylorCoeffSpan_eq_coeffSpan (I := I) ⟨c', τ1, hτ1⟩
  rw [he]
  obtain ⟨cc, hcc, hf⟩ := hTC K π R hpt hπ c c' τ τ' ⟨hT.1, hT.2.1⟩ ⟨h0, ht⟩
  exact coeffSpan_eq_of_isReparametrization hSA hDeformationExtension hcc hf (I R)

theorem isTaylorCoeffIdeal_taylorCoeffSpan {π I : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : HasTaylorMap π R) : IsTaylorCoeffIdeal π I (taylorCoeffSpan π I) R := by
  obtain ⟨c, τ, hT, he⟩ := exists_taylorCoeffSpan_eq_coeffSpan (I := I) h
  exact ⟨c, τ, hT.1, hT.2.1, he⟩

theorem spanIn_spanIn (R : Subalgebra k K) (S : Set K) : Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.spanIn R S) = Desingularization.LogRegularModels.spanIn R S := by
  unfold Desingularization.LogRegularModels.spanIn; rw [Submodule.span_eq]

theorem spanIn_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : Desingularization.LogRegularModels.spanIn R S ⊆ R := by
  intro x hx
  refine Submodule.span_induction (p := fun x _ => x ∈ R) (fun y hy => h hy) R.zero_mem
    (fun _ _ _ _ ha hb => R.add_mem ha hb) (fun a _ _ hx => ?_) hx
  rw [Algebra.smul_def]; exact R.mul_mem a.2 hx

theorem coeffSpan_subset {R : Subalgebra k K} {σ : Type} {τ : K → MvPowerSeries σ K} (hk : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f))
    {J : Set K} (hJ : J ⊆ R) : Desingularization.SemistableReduction.BallFamilies.coeffSpan R τ J ⊆ R := by
  apply spanIn_subset
  rintro g ⟨f, hf, d, rfl⟩
  exact hk f (hJ hf) d

theorem isMonomialIdeal_taylorCoeffSpan (hSA : Desingularization.SemistableReduction.BallFamilies.CoeffSpanProperties k) (hTP : ExistsUniqueTaylorMapAtPoint k) (hML : TaylorStableIdealMonomial k) (hMonoidMonomialsAreMonomial : MonoidMonomialsAreMonomial k) {π I : Desingularization.LogRegularModels.IdealSheaf k K}
    {R : Subalgebra k K} (hpt : IsPoint R) (hπ : π R ⊆ R) (hI : I R ⊆ R) (h : HasTaylorMap π R) :
    Desingularization.LogRegularModels.IsMonomialIdeal π (taylorCoeffSpan π I) R := by
  obtain ⟨c, τ, hT, he⟩ := exists_taylorCoeffSpan_eq_coeffSpan (I := I) h
  have hsub : taylorCoeffSpan π I R ⊆ R := he ▸ coeffSpan_subset hT.2.2 hI
  have hspan : Desingularization.LogRegularModels.spanIn R (taylorCoeffSpan π I R) = taylorCoeffSpan π I R := by rw [he]; exact spanIn_spanIn R _
  have hst : ∀ f ∈ taylorCoeffSpan π I R, HasCoeffsIn (taylorCoeffSpan π I R) (τ f) := by
    rw [he]
    intro f hf d
    exact coeffSpan_coeffSpan_subset hSA hTP hpt c τ hT (I R) (Submodule.subset_span ⟨f, hf, d, rfl⟩)
  have hM := hML K π R hpt c τ (taylorCoeffSpan π I R) hT.1 hT.2.1 hsub hspan hst
  unfold Desingularization.LogRegularModels.IsMonomialIdeal
  apply subset_antisymm
  · intro x hx
    rw [hM] at hx
    refine Submodule.span_mono ?_ hx
    rintro y ⟨hy, a, ha, rfl⟩
    exact ⟨hy, (hMonoidMonomialsAreMonomial K π R hpt hπ c a ha).1⟩
  · intro x hx
    rw [← hspan]
    exact Submodule.span_mono Set.inter_subset_left hx

theorem rad_mono {R : Subalgebra k K} {S T : Set K} (h : S ⊆ T) : Desingularization.LogRegularModels.radical R S ⊆ Desingularization.LogRegularModels.radical R T := by
  rintro f ⟨hf, n, hn⟩
  exact ⟨hf, n, Submodule.span_mono h hn⟩

theorem subset_taylorCoeffSpan (hSA : Desingularization.SemistableReduction.BallFamilies.CoeffSpanProperties k) {π I : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : HasTaylorMap π R) : I R ⊆ taylorCoeffSpan π I R := by
  obtain ⟨c, τ, hT, he⟩ := exists_taylorCoeffSpan_eq_coeffSpan (I := I) h
  rw [he]; exact hSA.subset_coeffSpan hT.1

end TaylorCoeffSpans
end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
