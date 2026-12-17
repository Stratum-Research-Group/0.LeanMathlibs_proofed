import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ChartSpectrum
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ValuationRingDominatedPoint
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
namespace AffineCharts

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

theorem isFractionRing_point {x : S} {U : S.Opens} (hU : IsAffineOpen U) (hx : x ∈ U) :
    IsFractionRing (M.point x) K := by
  have hF := isFractionField_chart M hU (genericPoint_mem_of_mem hx)
  have hle := chart_le_point M U x hx
  have : FaithfulSMul (M.point x) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 Subtype.val_injective
  refine IsFractionRing.of_field (M.point x) K ?_
  intro z
  obtain ⟨a, ha, b, hb, -, rfl⟩ := hF z
  exact ⟨⟨a, hle ha⟩, ⟨b, hle hb⟩, rfl⟩

theorem mem_chart_of_isIntegral (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hN : ∀ x, IsIntegrallyClosed (M.point x)) {U : S.Opens}
    (hU : IsAffineOpen U) (h : genericPoint S ∈ U) (z : K) (hz : IsIntegral (chart M U h) z) : z ∈ chart M U h := by
  rw [hB.mem_local]
  intro R hR
  obtain ⟨x, hx, rfl⟩ := exists_mem_eq_point_of_mem_spec_chart M hB hU h R hR
  have hle : chart M U h ≤ M.point x := chart_le_point M U x hx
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

theorem fg_chart {U : S.Opens} (hU : IsAffineOpen U) (h : genericPoint S ∈ U) : (chart M U h).FG := by
  have H := HasRingHomProperty.appLE (P := @LocallyOfFiniteType) M.s M.ft ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ (by simp)
  have hft : (baseToSections M U).FiniteType :=
    RingHom.FiniteType.comp H (RingHom.FiniteType.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv).2)
  let _ : Algebra k Γ(S, U) := (baseToSections M U).toAlgebra
  have : Algebra.FiniteType k Γ(S, U) := hft
  let ψk : Γ(S, U) →ₐ[k] K := { sectionsToField M U h with commutes' := sectionsToField_baseToSections M U h }
  have hA : chart M U h = ψk.range := by
    ext z; exact Iff.rfl
  rw [hA, ← Algebra.map_top]
  exact Algebra.FiniteType.out.map ψk

theorem isNormalAffineChart_chart (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hN : ∀ x, IsIntegrallyClosed (M.point x)) {U : S.Opens}
    (hU : IsAffineOpen U) (h : genericPoint S ∈ U) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (chart M U h) :=
  ⟨fg_chart M hU h, isFractionField_chart M hU h, mem_chart_of_isIntegral M hB hN hU h⟩

theorem exists_isAffineOpen_mem (x : S) : ∃ U : S.Opens, IsAffineOpen U ∧ x ∈ U := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨U, hU, hxU⟩

noncomputable def affineNeighborhood (x : S) : S.Opens := (exists_isAffineOpen_mem x).choose
theorem isAffineOpen_affineNeighborhood (x : S) : IsAffineOpen (affineNeighborhood x) := (exists_isAffineOpen_mem x).choose_spec.1
theorem mem_affineNeighborhood (x : S) : x ∈ affineNeighborhood x := (exists_isAffineOpen_mem x).choose_spec.2
end AffineCharts

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves
