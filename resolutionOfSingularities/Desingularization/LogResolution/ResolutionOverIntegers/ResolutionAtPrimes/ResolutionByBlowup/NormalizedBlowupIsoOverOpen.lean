import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.ResolutionByBlowup.NormalizedBlowupIso
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.BlowupProperBirational
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ProperBirationalComposition
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.ResolutionByBlowup.LocallyNormalIntegralClosure
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.IrreducibleOpens

theorem irreducibleSpace_opens_toScheme {Y : Scheme.{u}} [IrreducibleSpace Y] (V : Y.Opens) (hV : (V : Set Y).Nonempty) :
    IrreducibleSpace V.toScheme := by
  have h1 : IsPreirreducible (V : Set Y) :=
    (IrreducibleSpace.isIrreducible_univ Y).isPreirreducible.open_subset V.2 (Set.subset_univ _)
  have h2 : IsPreirreducible (V.ι ⁻¹' (V : Set Y)) := h1.preimage V.ι.isOpenEmbedding
  rw [irreducibleSpace_def]
  refine ⟨?_, ?_⟩
  · obtain ⟨y, hy⟩ := hV
    exact ⟨⟨y, hy⟩, trivial⟩
  · have e : V.ι ⁻¹' (V : Set Y) = Set.univ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_univ, iff_true]
      rw [← Scheme.Opens.range_ι]
      exact ⟨x, rfl⟩
    rw [e] at h2
    exact h2

theorem irreducibleSpace_of_isIso_restrict_of_dense {X Y : Scheme.{u}} [IrreducibleSpace Y] (f : X ⟶ Y) (V : Y.Opens)
    (hV : (V : Set Y).Nonempty) (hd : Dense (f ⁻¹ᵁ V : Set X)) [IsIso (f ∣_ V)] : IrreducibleSpace X := by
  have := irreducibleSpace_opens_toScheme V hV
  have h1 : IsIrreducible (Set.range (inv (f ∣_ V) ≫ (f ⁻¹ᵁ V).ι)) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ (Scheme.Hom.continuous _).continuousOn
  have h2 : Set.range (inv (f ∣_ V) ≫ (f ⁻¹ᵁ V).ι) = (f ⁻¹ᵁ V : Set X) := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      Set.range_eq_univ.mpr (inv (f ∣_ V)).surjective, Set.image_univ, Scheme.Opens.range_ι]
  rw [h2] at h1
  rw [irreducibleSpace_def]
  have h3 := h1.closure
  rwa [hd.closure_eq] at h3

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.IrreducibleOpens

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup

theorem normalizedBlowupIntegralIsoOverOpen : NormalizedBlowupIntegralIsoOverOpen.{u} := by
  intro X W J ν hXi hXn hJ hν
  obtain ⟨hWn, X', b, c, hb, hcb, hcf, V, hVd, hVpd, hVi⟩ := hν
  obtain ⟨hX'i, hX'n, hbp⟩ := Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.blowupIntegralProperBirational b J hb hJ
  have := hX'i
  have hVne : (V : Set X').Nonempty := hVd.nonempty
  have hcp : Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.IsProperBirational c := ⟨inferInstance, V, hVne, hVi⟩
  have hν' := Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.properBirationalComp b c inferInstance hbp hcp
  rw [hcb] at hν'
  obtain ⟨hνp, U, hU, hUi⟩ := hν'
  have : IsReduced W := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.BlowupCharts.isReduced_of_isLocallyNormal hWn
  have : IrreducibleSpace W := IrreducibleOpens.irreducibleSpace_of_isIso_restrict_of_dense c V hVne hVpd
  exact ⟨isIntegral_of_irreducibleSpace_of_isReduced W, inferInstance, inferInstance, U, hU, hUi⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup
