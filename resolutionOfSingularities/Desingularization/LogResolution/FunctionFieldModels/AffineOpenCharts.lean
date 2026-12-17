import Desingularization.LogResolution.FunctionFieldModels.ChartSpectrum
import Desingularization.LogResolution.FunctionFieldModels.FunctionFieldModelProperties
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.SchemeModels
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels
universe u
namespace VarietyCharts

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

theorem isFractionRing_stalkImage {x : S} {U : S.Opens} (hU : IsAffineOpen U) (hx : x ∈ U) :
    IsFractionRing (M.stalkImage x) K := by
  have hF := generatesField_chart M hU (genericPoint_mem_of_mem hx)
  have hle := chart_le_stalkImage M U x hx
  have : FaithfulSMul (M.stalkImage x) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 Subtype.val_injective
  refine IsFractionRing.of_field (M.stalkImage x) K ?_
  intro z
  obtain ⟨a, ha, b, hb, -, rfl⟩ := hF z
  exact ⟨⟨a, hle ha⟩, ⟨b, hle hb⟩, rfl⟩

noncomputable def baseFieldToSections (U : S.Opens) : k →+* Γ(S, U) :=
  (M.s.appLE ⊤ U (by simp)).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom

theorem sectionsToField_baseFieldToSections (U : S.Opens) (h : genericPoint S ∈ U) (c : k) : sectionsToField M U h (baseFieldToSections M U c) = algebraMap k K c := by
  rw [← M.kcomp c]
  simp only [baseFieldToSections, sectionsToField, RingHom.comp_apply, Scheme.Hom.appLE]
  rw [CommRingCat.comp_apply, TopCat.Presheaf.germ_res_apply]
  rfl

theorem chart_fg {U : S.Opens} (hU : IsAffineOpen U) (h : genericPoint S ∈ U) : (chart M U h).FG := by
  have H := HasRingHomProperty.appLE (P := @LocallyOfFiniteType) M.s M.ft ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ (by simp)
  have hft : (baseFieldToSections M U).FiniteType :=
    RingHom.FiniteType.comp H (RingHom.FiniteType.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv).2)
  let _ : Algebra k Γ(S, U) := (baseFieldToSections M U).toAlgebra
  have : Algebra.FiniteType k Γ(S, U) := hft
  let ψk : Γ(S, U) →ₐ[k] K := { sectionsToField M U h with commutes' := sectionsToField_baseFieldToSections M U h }
  have hA : chart M U h = ψk.range := by
    ext z; exact Iff.rfl
  rw [hA, ← Algebra.map_top]
  exact Algebra.FiniteType.out.map ψk

theorem exists_isAffineOpen_mem (x : S) : ∃ U : S.Opens, IsAffineOpen U ∧ x ∈ U := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨U, hU, hxU⟩

noncomputable def affineOpenNbhd (x : S) : S.Opens := (exists_isAffineOpen_mem x).choose
theorem isAffineOpen_affineOpenNbhd (x : S) : IsAffineOpen (affineOpenNbhd x) := (exists_isAffineOpen_mem x).choose_spec.1
theorem mem_affineOpenNbhd (x : S) : x ∈ affineOpenNbhd x := (exists_isAffineOpen_mem x).choose_spec.2
end VarietyCharts
end Desingularization.LogResolution.SchemeModels
