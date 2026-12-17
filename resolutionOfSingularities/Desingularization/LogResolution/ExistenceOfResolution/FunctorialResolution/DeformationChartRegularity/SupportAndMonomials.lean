import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationChartRegularity.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.LocalRingHomSurjective
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.SpecMapOpenImmersion
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.GlobalIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationChartRegularity.SupportAndMonomials
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationChartRegularity.isOpenImmersion_of_off_support {V B W WB : Scheme.{u}} (ρ : V ⟶ B) (πV : V.IdealSheafData)
    (πB : B.IdealSheafData) (hπ : πV = πB.comap ρ) (U : B.Opens) (hU : (U : Set B) = (πB.support : Set B)ᶜ)
    [IsIso (ρ ∣_ U)] (c : W ⟶ V) (cB : WB ⟶ B) [IsOpenImmersion c] [IsOpenImmersion cB] (g : W ⟶ WB)
    (hcomm : g ≫ cB = c ≫ ρ) (hoff : ∀ x, c x ∉ πV.support) : IsOpenImmersion g := by
  have hr : Set.range c ⊆ Set.range (ρ ⁻¹ᵁ U).ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    show ρ (c x) ∈ (U : Set B)
    rw [hU]
    intro hm
    apply hoff x
    rw [hπ, Scheme.IdealSheafData.support_comap]
    exact hm
  have hc' : IsOpenImmersion.lift (ρ ⁻¹ᵁ U).ι c hr ≫ (ρ ⁻¹ᵁ U).ι = c :=
    IsOpenImmersion.lift_fac _ _ _
  have : IsOpenImmersion (IsOpenImmersion.lift (ρ ⁻¹ᵁ U).ι c hr ≫ (ρ ⁻¹ᵁ U).ι) := by
    rw [hc']; infer_instance
  have : IsOpenImmersion (IsOpenImmersion.lift (ρ ⁻¹ᵁ U).ι c hr) :=
    IsOpenImmersion.of_comp _ (ρ ⁻¹ᵁ U).ι
  have hcomp : c ≫ ρ = IsOpenImmersion.lift (ρ ⁻¹ᵁ U).ι c hr ≫ (ρ ∣_ U) ≫ U.ι := by
    rw [morphismRestrict_ι, ← Category.assoc, hc']
  have : IsOpenImmersion (c ≫ ρ) := by rw [hcomp]; infer_instance
  have : IsOpenImmersion (g ≫ cB) := by rw [hcomm]; infer_instance
  exact IsOpenImmersion.of_comp _ cB

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationChartRegularity.mem_support_iff_monomial_mem {p : ℕ} [Fact p.Prime] {V : Scheme.{u}} (π : V.IdealSheafData) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p)
    (hsp : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (π.comap χ.c) =
      (Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)} : Set _))
    (z : Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))) :
    χ.c z ∈ π.support ↔ Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i) ∈ z.asIdeal := by
  have e : z ∈ (π.comap χ.c).support ↔ χ.c z ∈ π.support := by
    rw [Scheme.IdealSheafData.support_comap]; rfl
  rw [← e, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.mem_support_iff_globalIdeal_le]
  have hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdeal (π.comap χ.c) =
      Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)} := by
    ext r
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.mem_globalIdealOfSpec_iff, hsp]
    rfl
  rw [hI, Ideal.span_singleton_le_iff_mem]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationChartRegularity.SupportAndMonomials
