import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.IdealSheafSections.PrincipalizationDomination
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.NormalizedBlowupModel
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u
namespace BlowupDomination

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S S' : Scheme.{u}} [IsIntegral S] [IsIntegral S']
  (M : FunctionFieldModel S k K) (f : S' ⟶ S) (U0 : S.Opens) (hU0 : Dense (U0 : Set S)) [IsIso (f ∣_ U0)] [IsProper f]

theorem pointSpace_subset_blowup (hDU : DominatedPointUnique k) (hPL : PointIsLocal k) (I : S.IdealSheafData) (hf : Desingularization.Blowup.IsBlowupAlongIdealSheaf f I) :
    (modelOfIsIsoOnDense M f U0 hU0).pointSpace ⊆ blowup M.pointSpace (M.idealOfSheaf I) := by
  rintro _ ⟨x', rfl⟩
  obtain ⟨t, htJ, ht0, hteq⟩ := exists_spanIn_idealOfSheaf_eq_singleton M f U0 hU0 hDU hPL I hf x'
  have hJ : M.idealOfSheaf I (M.point (f.base x')) ⊆ spanIn ((modelOfIsIsoOnDense M f U0 hU0).point x') {t} := fun z hz => by
    rw [← hteq]; exact Submodule.subset_span hz
  have hTR' := adjoin_div_le (dominates_modelOfIsIsoOnDense_point M f U0 hU0 x').1 ht0 hJ
  have hlocR' := isLocalSubalgebra_point (modelOfIsIsoOnDense M f U0 hU0) hPL x'
  obtain ⟨R0, ⟨hR0, hdom0⟩, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.existsUnique_mem_spec_dominates hlocR' hTR'
  have hPointLeAdjoin : M.point (f.base x') ≤ Algebra.adjoin k ((M.point (f.base x') : Set K) ∪
      (fun g => g / t) '' M.idealOfSheaf I (M.point (f.base x'))) := fun z hz => Algebra.subset_adjoin (Or.inl hz)
  have hd0 : Dominates R0 (M.point (f.base x')) := dominates_of_mem_spec_of_dominates hPointLeAdjoin hR0 hdom0 (dominates_modelOfIsIsoOnDense_point M f U0 hU0 x')
  have : IsLocalRing R0 := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.isLocalSubalgebra_iff_isLocalRing.1 (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.mem_spec_iff.1 hR0).1
  have hJ0 : spanIn R0 (M.idealOfSheaf I (M.point (f.base x'))) = spanIn R0 {t} :=
    spanIn_eq_singleton_of_subset (subset_spanIn_singleton_of_adjoin_le ht0 (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.le_of_mem_spec hR0)) htJ
  have htR0 : t ∈ R0 := hd0.1 (idealOfSheaf_point_subset_point M hDU hPL I _ htJ)
  obtain ⟨y', hfy, hdy⟩ := exists_dominates_of_spanIn_eq_singleton M f U0 hU0 hDU hPL I hf _ R0 hd0 t htR0 ht0 hJ0
  have hxy : x' = y' := hDU K S' (modelOfIsIsoOnDense M f U0 hU0) ((modelOfIsIsoOnDense M f U0 hU0).point x') x' y'
    (hPL K S' (modelOfIsIsoOnDense M f U0 hU0) x') (PullbackPrincipality.dominates_refl _) (PullbackPrincipality.dominates_trans hdy hdom0)
  subst hxy
  have hR0eq : R0 = (modelOfIsIsoOnDense M f U0 hU0).point x' := le_antisymm hdom0.1 hdy.1
  exact ⟨M.point (f.base x'), ⟨f.base x', rfl⟩, t, htJ, ht0, hR0eq ▸ hR0, dominates_modelOfIsIsoOnDense_point M f U0 hU0 x'⟩

theorem blowup_subset_pointSpace (hDU : DominatedPointUnique k) (hPL : PointIsLocal k) (I : S.IdealSheafData) (hf : Desingularization.Blowup.IsBlowupAlongIdealSheaf f I) :
    blowup M.pointSpace (M.idealOfSheaf I) ⊆ (modelOfIsIsoOnDense M f U0 hU0).pointSpace := by
  rintro R' ⟨_, ⟨x, rfl⟩, t, htJ, ht0, hspec, hdR⟩
  have : IsLocalRing R' := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.isLocalSubalgebra_iff_isLocalRing.1 (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.mem_spec_iff.1 hspec).1
  have hJR' := subset_spanIn_singleton_of_adjoin_le ht0 (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.le_of_mem_spec hspec)
  have hsp := spanIn_eq_singleton_of_subset hJR' htJ
  obtain ⟨y', hfy, hdy⟩ := exists_dominates_of_spanIn_eq_singleton M f U0 hU0 hDU hPL I hf x R' hdR t
    (hdR.1 (idealOfSheaf_point_subset_point M hDU hPL I x htJ)) ht0 hsp
  subst hfy
  obtain ⟨t', ht'J, -, ht'eq⟩ := exists_spanIn_idealOfSheaf_eq_singleton M f U0 hU0 hDU hPL I hf y'
  have hJQ : M.idealOfSheaf I (M.point (f.base y')) ⊆ spanIn ((modelOfIsIsoOnDense M f U0 hU0).point y') {t'} := fun z hz => by
    rw [← ht'eq]; exact Submodule.subset_span hz
  have hQ := isLocalSubalgebra_point (modelOfIsIsoOnDense M f U0 hU0) hPL y'
  have hJQt := subset_spanIn_singleton_of_dominates hQ hdy ht'J htJ ht0 hJQ hJR'
  have hTQ := adjoin_div_le (dominates_modelOfIsIsoOnDense_point M f U0 hU0 y').1 ht0 hJQt
  exact ⟨y', (eq_of_mem_spec_of_le_of_dominates hspec hTQ hdy hQ).symm⟩

theorem point_eq_of_one_mem_idealOfSheaf (hDU : DominatedPointUnique k) (hPL : PointIsLocal k) (I : S.IdealSheafData) (hf : Desingularization.Blowup.IsBlowupAlongIdealSheaf f I) (x' : S')
    (h1 : (1 : K) ∈ M.idealOfSheaf I (M.point (f.base x'))) : (modelOfIsIsoOnDense M f U0 hU0).point x' = M.point (f.base x') := by
  have : IsLocalRing (M.point (f.base x')) := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.isLocalSubalgebra_iff_isLocalRing.1 (isLocalSubalgebra_point M hPL _)
  have hJ : M.idealOfSheaf I (M.point (f.base x')) ⊆ spanIn (M.point (f.base x')) {1} := by
    intro z hz
    have hz' := idealOfSheaf_point_subset_point M hDU hPL I _ hz
    have e : z = (⟨z, hz'⟩ : M.point (f.base x')) • (1 : K) := by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]
    rw [e]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  obtain ⟨y', hfy, hdy⟩ := exists_dominates_of_spanIn_eq_singleton M f U0 hU0 hDU hPL I hf _ _ (PullbackPrincipality.dominates_refl _) 1 (one_mem _)
    one_ne_zero (spanIn_eq_singleton_of_subset hJ h1)
  have hxy : x' = y' := hDU K S' (modelOfIsIsoOnDense M f U0 hU0) ((modelOfIsIsoOnDense M f U0 hU0).point x') x' y'
    (hPL K S' (modelOfIsIsoOnDense M f U0 hU0) x') (PullbackPrincipality.dominates_refl _) (PullbackPrincipality.dominates_trans hdy (dominates_modelOfIsIsoOnDense_point M f U0 hU0 x'))
  subst hxy
  exact le_antisymm hdy.1 (dominates_modelOfIsIsoOnDense_point M f U0 hU0 x').1

omit [IsIntegral S'] [IsIso (f ∣_ U0)] [IsProper f] in
theorem isIso_restrict_of_one_mem_idealOfSheaf (hDU : DominatedPointUnique k) (hPL : PointIsLocal k) (I : S.IdealSheafData) (hf : Desingularization.Blowup.IsBlowupAlongIdealSheaf f I)
    (V : S.Opens) (hV : ∀ x ∈ V, (1 : K) ∈ M.idealOfSheaf I (M.point x)) : IsIso (f ∣_ V) := by
  have h1 := hf.restrict V
  rw [Desingularization.Blowup.comap_eq_top_of_notMem_support V.ι I (fun x => by
    show x.1 ∉ I.support
    exact not_mem_support_of_one_mem_idealOfSheaf M hDU hPL I x.1 (hV x.1 x.2))] at h1
  exact h1.isIso_of_top
end
end BlowupDomination
end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.NormalizedBlowupModel
