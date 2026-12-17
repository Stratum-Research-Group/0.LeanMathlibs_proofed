import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.RegularStalkImage
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.DominatedPointDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.NormalizedBlowupBlowupModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.NormalizedBlowupPropositions
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.CoherentIdealSheaf
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts
universe u
namespace LocalGenerators

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

theorem genericPoint_mem {U : S.Opens} {x : S} (hx : x ∈ U) : genericPoint S ∈ U :=
  ((genericPoint_spec S).mem_open_set_iff U.isOpen).mpr ⟨x, trivial, hx⟩

noncomputable def sectionsToField (U : S.Opens) (h : genericPoint S ∈ U) : Γ(S, U) →+* K :=
  M.φ.comp (S.presheaf.germ U (genericPoint S) h).hom

theorem stalkToField_germ (U : S.Opens) (x : S) (hx : x ∈ U) (a : Γ(S, U)) :
    stalkToField M x ((S.presheaf.germ U x hx).hom a) = sectionsToField M U (genericPoint_mem hx) a := by
  simp only [stalkToField, sectionsToField, RingHom.comp_apply]
  exact congrArg M.φ (stalkToFunctionField_germ x U hx a)

theorem sectionsToField_injective (U : S.Opens) (h : genericPoint S ∈ U) : Function.Injective (sectionsToField M U h) :=
  M.bij.1.comp (germ_injective_of_isIntegral S _ h)

theorem algebraMap_mem_range_sectionsToField (U : S.Opens) (h : genericPoint S ∈ U) (c : k) : algebraMap k K c ∈ (sectionsToField M U h).range := by
  rw [← M.kcomp c]
  refine ⟨(S.presheaf.map (homOfLE le_top : U ⟶ ⊤).op).hom
    (M.s.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c)), ?_⟩
  simp only [sectionsToField, RingHom.comp_apply]
  rw [TopCat.Presheaf.germ_res_apply]

noncomputable def sectionImageSubalgebra (U : S.Opens) (h : genericPoint S ∈ U) : Subalgebra k K :=
  { (sectionsToField M U h).range with algebraMap_mem' := algebraMap_mem_range_sectionsToField M U h }

theorem mem_sectionImageSubalgebra_iff {U : S.Opens} {h : genericPoint S ∈ U} {z : K} : z ∈ sectionImageSubalgebra M U h ↔ ∃ a, sectionsToField M U h a = z := Iff.rfl

theorem mem_point_iff {x : S} {z : K} : z ∈ M.point x ↔ ∃ t, stalkToField M x t = z := by
  rw [point_eq_stalkImage]; exact Iff.rfl

theorem isUnitIn_point_stalkToField_iff (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms k) (x : S) (t : S.presheaf.stalk x) :
    IsUnitIn (M.point x) (stalkToField M x t) ↔ IsUnit t := by
  have h1 := hB.isU_iff (R := M.point x) (stalkEquivPoint M x t)
  have h2 : ((stalkEquivPoint M x t : M.point x) : K) = stalkToField M x t := rfl
  rw [h2] at h1
  rw [h1]
  exact isUnit_map_iff (stalkEquivPoint M x) t

instance instIsLocalRingPoint (x : S) : IsLocalRing (M.point x) :=
  (stalkEquivPoint M x).isLocalRing

theorem sectionImageSubalgebra_le_point (U : S.Opens) (x : S) (hx : x ∈ U) : sectionImageSubalgebra M U (genericPoint_mem hx) ≤ M.point x := by
  intro z hz
  obtain ⟨a, rfl⟩ := (mem_sectionImageSubalgebra_iff M).1 hz
  exact (mem_point_iff M).2 ⟨_, stalkToField_germ M U x hx a⟩

theorem point_mem_spec_and_isUnitIn_iff_of_isLocalization (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms k) (U : S.Opens) (x : S) (hx : x ∈ U) (P : Ideal Γ(S, U)) [P.IsPrime]
    (hL : @IsLocalization.AtPrime _ _ (S.presheaf.stalk x) _
      (S.presheaf.algebra_section_stalk (U := U) ⟨x, hx⟩) P _) :
    M.point x ∈ spec (sectionImageSubalgebra M U (genericPoint_mem hx)) ∧ ∀ a, IsUnitIn (M.point x) (sectionsToField M U (genericPoint_mem hx) a) ↔ a ∉ P := by
  let _ := S.presheaf.algebra_section_stalk (U := U) ⟨x, hx⟩
  have hU : ∀ a, IsUnitIn (M.point x) (sectionsToField M U (genericPoint_mem hx) a) ↔ a ∉ P := by
    intro a
    rw [← stalkToField_germ M U x hx a, isUnitIn_point_stalkToField_iff M hB]
    exact (IsLocalization.AtPrime.isUnit_to_map_iff (S := S.presheaf.stalk x) P a)
  refine ⟨hB.spec_iff.2 ⟨hB.loc_iff.2 inferInstance, sectionImageSubalgebra_le_point M U x hx, ?_⟩, hU⟩
  intro z hz
  obtain ⟨t, rfl⟩ := (mem_point_iff M).1 hz
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.mk'_surjective P.primeCompl t
  have hsU := (hU s).2 s.2
  refine ⟨sectionsToField M U (genericPoint_mem hx) a, (mem_sectionImageSubalgebra_iff M).2 ⟨a, rfl⟩, sectionsToField M U (genericPoint_mem hx) s, (mem_sectionImageSubalgebra_iff M).2 ⟨s, rfl⟩, hsU, ?_⟩
  have hne : sectionsToField M U (genericPoint_mem hx) s ≠ 0 := hsU.2.1
  rw [eq_div_iff hne, ← hs, ← stalkToField_germ, ← stalkToField_germ, ← map_mul]
  congr 1
  exact IsLocalization.mk'_spec _ a s

end LocalGenerators
end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.CoherentIdealSheaf
