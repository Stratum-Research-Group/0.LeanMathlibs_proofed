import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.NormalizedBlowupResolution.NormalizedBlowupResolutionConditions
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.NormalizedBlowupResolution
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
universe u

namespace NormalizationMaps
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] [QuasiSeparatedSpace S]
  (M : FunctionFieldModel S k K) (hNF : NormalizationFinite k)

theorem mem_normalization_of_mem_sectionsSubalgebra_preimage {U : S.Opens} (hU : IsAffineOpen U) (hη : genericPoint S ∈ U) {z : K}
    (hz : z ∈ SectionSubalgebras.sectionsSubalgebra (NormalizationModels.normalizationModel M hNF) (NormalizationModels.normalizationMap S ⁻¹ᵁ U) (NormalizationModels.genericPoint_normalization_mem_preimage hη)) :
    z ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization (SectionSubalgebras.sectionsSubalgebra M U hη) := by
  obtain ⟨b, rfl⟩ := hz
  have hi := NormalizationModels.isIntegral_sectionsToField_normalizationModel M hNF hη hU b
  letI := (NormalizationModels.sectionsToField M hη).toAlgebra
  letI : Algebra Γ(S, U) (SectionSubalgebras.sectionsSubalgebra M U hη) :=
    ((NormalizationModels.sectionsToField M hη).codRestrict (SectionSubalgebras.sectionsSubalgebra M U hη).toSubring
      fun a => show NormalizationModels.sectionsToField M hη a ∈ (SectionSubalgebras.sectionsSubalgebra M U hη).toSubring from ⟨a, rfl⟩).toAlgebra
  have : IsScalarTower Γ(S, U) (SectionSubalgebras.sectionsSubalgebra M U hη) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.mem_normalization.2 hi.tower_top

end NormalizationMaps

theorem idealOfPushforwardEqSpanOnAffine_of_sectionsSpan (k : Type u) [Field k] (hIA : IdealOfSheafEqSpanSectionsOnAffine k) : IdealOfPushforwardEqSpanOnAffine k := by
  intro K _ _ S _ _ M hNF Jb hV hJb U hU hη E hEA hEn hJE x hx
  have := NormalizationModels.isFinite_normalizationMap M hNF
  have hW : IsAffineOpen (NormalizationModels.normalizationMap S ⁻¹ᵁ U) := hU.preimage _
  have key : ∀ g : Γ(S, U), g ∈ ((SectionSubalgebras.idealSheaf (NormalizationModels.normalizationModel M hNF) hV hJb).map (NormalizationModels.normalizationMap S)).ideal ⟨U, hU⟩ ↔
      ∀ x' (_ : x' ∈ NormalizationModels.normalizationMap S ⁻¹ᵁ U), SectionSubalgebras.sectionsToField M U hη g ∈ Jb ((NormalizationModels.normalizationModel M hNF).stalkSubalgebra x') := by
    intro g
    rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom, Ideal.mem_comap]
    show (∀ x' (hx' : x' ∈ NormalizationModels.normalizationMap S ⁻¹ᵁ U), SectionSubalgebras.stalkToField (NormalizationModels.normalizationModel M hNF) x'
      (((NormalizationModels.normalization S).presheaf.germ _ x' hx').hom (((NormalizationModels.normalizationMap S).app U).hom g)) ∈ Jb ((NormalizationModels.normalizationModel M hNF).stalkSubalgebra x')) ↔ _
    refine forall_congr' fun x' => forall_congr' fun hx' => ?_
    rw [SectionSubalgebras.stalkToField_germ]
    have e : SectionSubalgebras.sectionsToField (NormalizationModels.normalizationModel M hNF) (NormalizationModels.normalizationMap S ⁻¹ᵁ U) (SectionSubalgebras.genericPoint_mem_of_mem hx') (((NormalizationModels.normalizationMap S).app U).hom g) =
        SectionSubalgebras.sectionsToField M U hη g := NormalizationModels.sectionsToField_normalizationModel_app M hNF hη g
    rw [e]
  rw [hIA S M _ ⟨U, hU⟩ hη x hx]
  show ((Submodule.span (M.stalkSubalgebra x) _ : Submodule (M.stalkSubalgebra x) K) : Set K) = (Submodule.span (M.stalkSubalgebra x) E : Set K)
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨g, hg, rfl⟩
    have h1 : SectionSubalgebras.sectionsToField M U hη g ∈ Submodule.span (SectionSubalgebras.sectionsSubalgebra (NormalizationModels.normalizationModel M hNF) (NormalizationModels.normalizationMap S ⁻¹ᵁ U) (NormalizationModels.genericPoint_normalization_mem_preimage hη)) E := by
      apply SectionSubalgebras.mem_span_sectionsSubalgebra_of_forall_mem_spanIn (NormalizationModels.normalizationModel M hNF) hW
      intro x' hx'
      rw [← hJE x' hx']
      exact (key g).1 hg x' hx'
    have h2 : ∀ w ∈ Submodule.span (SectionSubalgebras.sectionsSubalgebra (NormalizationModels.normalizationModel M hNF) (NormalizationModels.normalizationMap S ⁻¹ᵁ U) (NormalizationModels.genericPoint_normalization_mem_preimage hη)) E,
        ∀ h ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization (SectionSubalgebras.sectionsSubalgebra M U hη), h * w ∈ Submodule.span (M.stalkSubalgebra x) E := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem e he => exact fun h hh => Submodule.subset_span (hEn h hh e he)
      | zero => exact fun h _ => by rw [mul_zero]; exact zero_mem _
      | add w₁ w₂ _ _ ih₁ ih₂ => exact fun h hh => by rw [mul_add]; exact add_mem (ih₁ h hh) (ih₂ h hh)
      | smul s w _ ih =>
        intro h hh
        show h * ((s : K) * w) ∈ _
        rw [← mul_assoc]
        exact ih _ (mul_mem hh (NormalizationMaps.mem_normalization_of_mem_sectionsSubalgebra_preimage M hNF hU hη s.2))
    simpa using h2 _ h1 1 (one_mem _)
  · rw [Submodule.span_le]
    intro e he
    obtain ⟨g, rfl⟩ := hEA he
    refine Submodule.subset_span ⟨g, (key g).2 fun x' hx' => ?_, rfl⟩
    rw [hJE x' hx']
    exact Submodule.subset_span he

end Desingularization.LogResolution.FFiniteRings.PDegree.NormalizedBlowupResolution
