import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.IdealSheafSections.SectionImageSubalgebraSpec
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ValuationRingDominatedPoint
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.CoherentIdealSheaf
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts
universe u
namespace LocalGenerators

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

theorem isFractionRing_point {x : S} {U : S.Opens} (hU : IsAffineOpen U) (hx : x ∈ U) :
    IsFractionRing (M.point x) K := by
  have hF := isFractionField_sectionImageSubalgebra M hU (genericPoint_mem hx)
  have hle := sectionImageSubalgebra_le_point M U x hx
  have : FaithfulSMul (M.point x) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 Subtype.val_injective
  refine IsFractionRing.of_field (M.point x) K ?_
  intro z
  obtain ⟨a, ha, b, hb, -, rfl⟩ := hF z
  exact ⟨⟨a, hle ha⟩, ⟨b, hle hb⟩, rfl⟩

theorem mem_sectionImageSubalgebra_of_isIntegral (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms k) (hN : ∀ x, IsIntegrallyClosed (M.point x)) {U : S.Opens}
    (hU : IsAffineOpen U) (h : genericPoint S ∈ U) (z : K) (hz : IsIntegral (sectionImageSubalgebra M U h) z) : z ∈ sectionImageSubalgebra M U h := by
  rw [hB.mem_local]
  intro R hR
  obtain ⟨x, hx, rfl⟩ := exists_point_eq_of_mem_spec M hB hU h R hR
  have hle : sectionImageSubalgebra M U h ≤ M.point x := sectionImageSubalgebra_le_point M U x hx
  have hz' : IsIntegral (M.point x) z :=
    hB.normal_val.2 (fun O hO hO' => hB.normal_val.1 hz O hO (hle.trans hO'))
  have := isFractionRing_point M hU hx
  obtain ⟨w, hw⟩ := (IsIntegrallyClosed.isIntegral_iff (R := M.point x) (K := K)).1 hz'
  rw [← hw]
  exact w.2

noncomputable def baseToSections (U : S.Opens) : k →+* Γ(S, U) :=
  (M.s.appLE ⊤ U (by simp)).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom

theorem sectionsToField_baseToSections (U : S.Opens) (h : genericPoint S ∈ U) (c : k) : sectionsToField M U h (baseToSections M U c) = algebraMap k K c := by
  rw [← M.kcomp c]
  simp only [baseToSections, sectionsToField, RingHom.comp_apply, Scheme.Hom.appLE]
  rw [CommRingCat.comp_apply, TopCat.Presheaf.germ_res_apply]
  rfl

theorem fg_sectionImageSubalgebra {U : S.Opens} (hU : IsAffineOpen U) (h : genericPoint S ∈ U) : (sectionImageSubalgebra M U h).FG := by
  have H := HasRingHomProperty.appLE (P := @LocallyOfFiniteType) M.s M.ft ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ (by simp)
  have hft : (baseToSections M U).FiniteType :=
    RingHom.FiniteType.comp H (RingHom.FiniteType.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv).2)
  let _ : Algebra k Γ(S, U) := (baseToSections M U).toAlgebra
  have : Algebra.FiniteType k Γ(S, U) := hft
  let ψk : Γ(S, U) →ₐ[k] K := { sectionsToField M U h with commutes' := sectionsToField_baseToSections M U h }
  have hA : sectionImageSubalgebra M U h = ψk.range := by
    ext z; exact Iff.rfl
  rw [hA, ← Algebra.map_top]
  exact Algebra.FiniteType.out.map ψk

theorem isNormalAffineChart_sectionImageSubalgebra (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms k) (hN : ∀ x, IsIntegrallyClosed (M.point x)) {U : S.Opens}
    (hU : IsAffineOpen U) (h : genericPoint S ∈ U) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (sectionImageSubalgebra M U h) :=
  ⟨fg_sectionImageSubalgebra M hU h, isFractionField_sectionImageSubalgebra M hU h, mem_sectionImageSubalgebra_of_isIntegral M hB hN hU h⟩

theorem exists_isAffineOpen_mem (x : S) : ∃ U : S.Opens, IsAffineOpen U ∧ x ∈ U := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨U, hU, hxU⟩

noncomputable def affineOpenNhd (x : S) : S.Opens := (exists_isAffineOpen_mem x).choose
theorem isAffineOpen_affineOpenNhd (x : S) : IsAffineOpen (affineOpenNhd x) := (exists_isAffineOpen_mem x).choose_spec.1
theorem mem_affineOpenNhd (x : S) : x ∈ affineOpenNhd x := (exists_isAffineOpen_mem x).choose_spec.2
end LocalGenerators

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.CoherentIdealSheaf
