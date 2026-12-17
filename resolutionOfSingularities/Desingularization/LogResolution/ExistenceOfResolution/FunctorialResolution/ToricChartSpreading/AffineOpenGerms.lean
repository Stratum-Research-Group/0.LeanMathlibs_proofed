import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.BasicOpenGerms
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IdealSheafCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.AffineOpenGerms
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

section
universe u

section
variable {p : ℕ} [Fact p.Prime] {X : Scheme.{u}}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.structureRingHom (g : X ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) (U : X.Opens) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* Γ(X, U) :=
  (g.appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))).inv.hom

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.structureRingHom_finiteType (g : X ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) [LocallyOfFiniteType g] {U : X.Opens}
    (hU : IsAffineOpen U) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.structureRingHom g U).FiniteType := by
  have hA : (g.appLE ⊤ U le_top).hom.FiniteType :=
    HasRingHomProperty.appLE (P := @LocallyOfFiniteType) g inferInstance
      ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ le_top
  have hB : (Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))).inv.hom.FiniteType :=
    RingHom.FiniteType.of_surjective _
      (Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))).symm.commRingCatIsoToRingEquiv.surjective
  exact hA.comp hB

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.isNoetherianRing_sections_of_finiteType (g : X ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) [LocallyOfFiniteType g] {U : X.Opens}
    (hU : IsAffineOpen U) : IsNoetherianRing Γ(X, U) := by
  letI := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.structureRingHom g U).toAlgebra
  have : Algebra.FiniteType (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Γ(X, U) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.structureRingHom_finiteType g hU
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.isNoetherianRing_intLocalizationAtPrime.{u} p
  exact Algebra.FiniteType.isNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Γ(X, U)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.exists_affine_open_germ_injective (g : X ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) [LocallyOfFiniteType g] (z : X) :
    ∃ U : X.Opens, IsAffineOpen U ∧ ∃ hz : z ∈ U, Function.Injective (X.presheaf.germ U z hz).hom := by
  obtain ⟨U0, hU0, hz0, -⟩ := exists_isAffineOpen_mem_and_subset (x := z) (U := ⊤) trivial
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.isNoetherianRing_sections_of_finiteType g hU0
  obtain ⟨h, hzh, hk⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.exists_basicOpen_annihilating_germ_kernel hU0 hz0
  exact ⟨X.basicOpen h, hU0.basicOpen h, hzh, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.germ_basicOpen_injective hU0 h hzh hk⟩

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.AffineOpenGerms
