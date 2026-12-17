import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.IdealComap
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelIdealLemmas.DominationAndRadicals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.CentresUnderLocalization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.ChartCentres
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.ChartSections
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialLocalizationAtPrime
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialMaximalIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ChartOfOpen
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.DominationReflTrans
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IdealSheafPullback
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StalkImageRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ValuationRingDominatedPoint
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartMembership.GermMembership
open AlgebraicGeometry CategoryTheory

universe u

section

section
variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartMembership.mem_chart_of_germ {X : Scheme.{u}} {Uc : X.Opens} [IsIntegral Uc] {Kf : Type u} [Field Kf]
    [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] [FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel Uc (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf)
    (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X p) (hoi : IsOpenImmersion χ.c) (hsub : χ.c ''ᵁ ⊤ ≤ Uc)
    (hgen : genericPoint Uc ∈ Uc.ι ⁻¹ᵁ (χ.c ''ᵁ ⊤)) (y : Uc)
    (hR : ∀ x, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.germToField M χ hoi hgen x ∈ M.point y) : y ∈ Uc.ι ⁻¹ᵁ (χ.c ''ᵁ ⊤) := by
  have := hoi
  have : IsLocalRing ((Uc : Scheme.{u}).presheaf.stalk y) := (Uc : Scheme.{u}).isLocalRing y
  have : IsLocalRing (M.point y) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.stalkEquivImage M y).isLocalRing
  have hW : IsAffineOpen (Uc.ι ⁻¹ᵁ (χ.c ''ᵁ ⊤)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.isAffineOpen_preimage_chart χ hsub
  set A := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.chartOfOpen M (Uc.ι ⁻¹ᵁ (χ.c ''ᵁ ⊤)) hgen with hAdef
  have hAR : A ≤ M.point y := by
    intro z hz
    obtain ⟨a, rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.mem_chartOfOpen_iff M).1 hz
    obtain ⟨s, hs⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.exists_chart_section_eq M χ hsub hgen a
    rw [hs]; exact hR s
  let q : Ideal A := (IsLocalRing.maximalIdeal (M.point y)).comap (Subalgebra.inclusion hAR)
  have hq : q.IsPrime := Ideal.comap_isPrime _ _
  have hqm : ∀ a : A, a ∈ q ↔ ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (M.point y) (a : Kf) := by
    intro a
    show Subalgebra.inclusion hAR a ∈ IsLocalRing.maximalIdeal _ ↔ _
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isUnitIn_coe_iff]
    rfl
  have hU : ∀ b : A, b ∉ q → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (M.point y) (b : Kf) := fun b hb => by
    by_contra h; exact hb ((hqm b).2 h)
  have hle : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A q ≤ M.point y := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnitFace.localizationAt_le_of_inv_mem hq hAR (fun b hb => (hU b hb).2.2)
  have hdom : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates (M.point y) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A q) := by
    refine ⟨hle, ?_⟩
    rintro x ⟨hx, hnu⟩
    obtain ⟨a, b, ha, hb, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.nonUnitsIn_subset_primeOverNonprimeFractions hq ⟨hx, hnu⟩
    have hbU := hU b hb
    refine ⟨hle hx, fun hu => (hqm a).1 ha ?_⟩
    have hb0 : (b : Kf) ≠ 0 := hbU.2.1
    have ha0 : (a : Kf) ≠ 0 := by
      intro h0; apply hu.2.1; rw [h0, zero_div]
    refine ⟨hAR a.2, ha0, ?_⟩
    have e : ((a : Kf))⁻¹ = ((a : Kf) / b)⁻¹ * (b : Kf)⁻¹ := by
      field_simp
    rw [e]; exact (M.point y).mul_mem hu.2.2 hbU.2.2
  obtain ⟨z, hzW, hz⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.exists_mem_eq_point_of_mem_spec M hW hgen (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A q) ⟨q, hq, rfl⟩
  obtain ⟨O, hO, hOy⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.LocalPoints.exists_valuation_dominates (M.point y)
  have hOz : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates O (M.point z) := by
    rw [← hz]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.LocalPoints.dominates_trans hOy hdom
  have e := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.valuationRingDominatesUniquePoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf Uc M y z O hO hOy hOz
  rw [e]; exact hzW

end
end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartMembership.GermMembership
