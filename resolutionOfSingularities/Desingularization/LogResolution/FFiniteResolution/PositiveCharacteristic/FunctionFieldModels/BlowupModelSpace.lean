import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.BlowupModelDominatesPrincipal
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
namespace BlowupModels

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S S' : Scheme.{u}} [IsIntegral S] [IsIntegral S']
  (M : FunctionFieldModel S k K) (f : S' ⟶ S) (U0 : S.Opens) (hU0 : Dense (U0 : Set S)) [IsIso (f ∣_ U0)] [IsProper f]

theorem blowupModel_space_subset_blowup (hDU : ModelPointDominatedUnique k) (hPL : ModelPointIsLocal k) (I : S.IdealSheafData) (hf : Desingularization.Blowup.IsBlowupAlongIdealSheaf f I) :
    (blowupModel M f U0 hU0).space ⊆ blowup M.space (M.idealOfSheaf I) := by
  rintro _ ⟨x', rfl⟩
  obtain ⟨t, htJ, ht0, hteq⟩ := exists_spanIn_idealOfSheaf_eq_singleton M f U0 hU0 hDU hPL I hf x'
  have hJ : M.idealOfSheaf I (M.stalkSubalgebra (f.base x')) ⊆ spanIn ((blowupModel M f U0 hU0).stalkSubalgebra x') {t} := fun z hz => by
    rw [← hteq]; exact Submodule.subset_span hz
  have hTR' := adjoin_div_le (dominates_blowupModel_stalkSubalgebra M f U0 hU0 x').1 ht0 hJ
  have hlocR' := isLocalSubalgebra_stalkSubalgebra (blowupModel M f U0 hU0) hPL x'
  obtain ⟨R0, ⟨hR0, hdom0⟩, -⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.existsUnique_mem_spec_dominates hlocR' hTR'
  have hStalkLeAdjoin : M.stalkSubalgebra (f.base x') ≤ Algebra.adjoin k ((M.stalkSubalgebra (f.base x') : Set K) ∪
      (fun g => g / t) '' M.idealOfSheaf I (M.stalkSubalgebra (f.base x'))) := fun z hz => Algebra.subset_adjoin (Or.inl hz)
  have hd0 : Dominates R0 (M.stalkSubalgebra (f.base x')) := dominates_of_mem_spec_of_dominates hStalkLeAdjoin hR0 hdom0 (dominates_blowupModel_stalkSubalgebra M f U0 hU0 x')
  have : IsLocalRing R0 := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.isLocalSubalgebra_iff_isLocalRing.1 (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.mem_spec_iff.1 hR0).1
  have hJ0 : spanIn R0 (M.idealOfSheaf I (M.stalkSubalgebra (f.base x'))) = spanIn R0 {t} :=
    spanIn_eq_singleton_of_subset (subset_spanIn_singleton_of_adjoin_le ht0 (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.le_of_mem_spec hR0)) htJ
  have htR0 : t ∈ R0 := hd0.1 (idealOfSheaf_subset_stalkSubalgebra M hDU hPL I _ htJ)
  obtain ⟨y', hfy, hdy⟩ := exists_dominates_blowupModel_of_spanIn_eq_singleton M f U0 hU0 hDU hPL I hf _ R0 hd0 t htR0 ht0 hJ0
  have hxy : x' = y' := hDU K S' (blowupModel M f U0 hU0) ((blowupModel M f U0 hU0).stalkSubalgebra x') x' y'
    (hPL K S' (blowupModel M f U0 hU0) x') (NormalizedBlowupModels.dominates_refl _) (NormalizedBlowupModels.dominates_trans hdy hdom0)
  subst hxy
  have hR0eq : R0 = (blowupModel M f U0 hU0).stalkSubalgebra x' := le_antisymm hdom0.1 hdy.1
  exact ⟨M.stalkSubalgebra (f.base x'), ⟨f.base x', rfl⟩, t, htJ, ht0, hR0eq ▸ hR0, dominates_blowupModel_stalkSubalgebra M f U0 hU0 x'⟩

theorem blowup_subset_blowupModel_space (hDU : ModelPointDominatedUnique k) (hPL : ModelPointIsLocal k) (I : S.IdealSheafData) (hf : Desingularization.Blowup.IsBlowupAlongIdealSheaf f I) :
    blowup M.space (M.idealOfSheaf I) ⊆ (blowupModel M f U0 hU0).space := by
  rintro R' ⟨_, ⟨x, rfl⟩, t, htJ, ht0, hspec, hdR⟩
  have : IsLocalRing R' := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.isLocalSubalgebra_iff_isLocalRing.1 (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.mem_spec_iff.1 hspec).1
  have hJR' := subset_spanIn_singleton_of_adjoin_le ht0 (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.le_of_mem_spec hspec)
  have hsp := spanIn_eq_singleton_of_subset hJR' htJ
  obtain ⟨y', hfy, hdy⟩ := exists_dominates_blowupModel_of_spanIn_eq_singleton M f U0 hU0 hDU hPL I hf x R' hdR t
    (hdR.1 (idealOfSheaf_subset_stalkSubalgebra M hDU hPL I x htJ)) ht0 hsp
  subst hfy
  obtain ⟨t', ht'J, -, ht'eq⟩ := exists_spanIn_idealOfSheaf_eq_singleton M f U0 hU0 hDU hPL I hf y'
  have hJQ : M.idealOfSheaf I (M.stalkSubalgebra (f.base y')) ⊆ spanIn ((blowupModel M f U0 hU0).stalkSubalgebra y') {t'} := fun z hz => by
    rw [← ht'eq]; exact Submodule.subset_span hz
  have hQ := isLocalSubalgebra_stalkSubalgebra (blowupModel M f U0 hU0) hPL y'
  have hJQt := subset_spanIn_singleton_of_dominates hQ hdy ht'J htJ ht0 hJQ hJR'
  have hTQ := adjoin_div_le (dominates_blowupModel_stalkSubalgebra M f U0 hU0 y').1 ht0 hJQt
  exact ⟨y', (eq_of_mem_spec_of_le_of_dominates hspec hTQ hdy hQ).symm⟩

theorem blowupModel_stalkSubalgebra_eq_of_one_mem (hDU : ModelPointDominatedUnique k) (hPL : ModelPointIsLocal k) (I : S.IdealSheafData) (hf : Desingularization.Blowup.IsBlowupAlongIdealSheaf f I) (x' : S')
    (h1 : (1 : K) ∈ M.idealOfSheaf I (M.stalkSubalgebra (f.base x'))) : (blowupModel M f U0 hU0).stalkSubalgebra x' = M.stalkSubalgebra (f.base x') := by
  have : IsLocalRing (M.stalkSubalgebra (f.base x')) := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.isLocalSubalgebra_iff_isLocalRing.1 (isLocalSubalgebra_stalkSubalgebra M hPL _)
  have hJ : M.idealOfSheaf I (M.stalkSubalgebra (f.base x')) ⊆ spanIn (M.stalkSubalgebra (f.base x')) {1} := by
    intro z hz
    have hz' := idealOfSheaf_subset_stalkSubalgebra M hDU hPL I _ hz
    have e : z = (⟨z, hz'⟩ : M.stalkSubalgebra (f.base x')) • (1 : K) := by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]
    rw [e]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  obtain ⟨y', hfy, hdy⟩ := exists_dominates_blowupModel_of_spanIn_eq_singleton M f U0 hU0 hDU hPL I hf _ _ (NormalizedBlowupModels.dominates_refl _) 1 (one_mem _)
    one_ne_zero (spanIn_eq_singleton_of_subset hJ h1)
  have hxy : x' = y' := hDU K S' (blowupModel M f U0 hU0) ((blowupModel M f U0 hU0).stalkSubalgebra x') x' y'
    (hPL K S' (blowupModel M f U0 hU0) x') (NormalizedBlowupModels.dominates_refl _) (NormalizedBlowupModels.dominates_trans hdy (dominates_blowupModel_stalkSubalgebra M f U0 hU0 x'))
  subst hxy
  exact le_antisymm hdy.1 (dominates_blowupModel_stalkSubalgebra M f U0 hU0 x').1

omit [IsIntegral S'] [IsIso (f ∣_ U0)] [IsProper f] in
theorem isIso_restrict_of_one_mem_idealOfSheaf (hDU : ModelPointDominatedUnique k) (hPL : ModelPointIsLocal k) (I : S.IdealSheafData) (hf : Desingularization.Blowup.IsBlowupAlongIdealSheaf f I)
    (V : S.Opens) (hV : ∀ x ∈ V, (1 : K) ∈ M.idealOfSheaf I (M.stalkSubalgebra x)) : IsIso (f ∣_ V) := by
  have h1 := hf.restrict V
  rw [Desingularization.Blowup.comap_eq_top_of_notMem_support V.ι I (fun x => by
    show x.1 ∉ I.support
    exact not_mem_support_of_one_mem_idealOfSheaf M hDU hPL I x.1 (hV x.1 x.2))] at h1
  exact h1.isIso_of_top
end
end BlowupModels
end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
