import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.LiftOfFractionHom
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.GlobalIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.SpecMapOpenImmersion
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.notMem_support_of_isUnit_monomial {p : ℕ} [Fact p.Prime] {V : Scheme.{u}} (π : V.IdealSheafData) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p)
    (hsp : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (π.comap χ.c) =
      (Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)} : Set _))
    (hZ : IsUnit (Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)))
    (x : Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))) : χ.c x ∉ π.support := by
  intro hx
  have h1 : x ∈ (π.comap χ.c).support := by
    rw [Scheme.IdealSheafData.support_comap]
    exact hx
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.mem_support_iff_globalIdeal_le] at h1
  have h2 : Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i) ∈
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdeal (π.comap χ.c) := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.mem_globalIdealOfSpec_iff, hsp]
    exact Ideal.subset_span (Set.mem_singleton _)
  apply x.asIdeal.ne_top_iff_one.1 x.isPrime.ne_top
  obtain ⟨w, hw⟩ := hZ
  have h3 := x.asIdeal.mul_mem_right (↑w⁻¹ : χ.S ⧸ Ideal.span {χ.C.equation p}) (h1 h2)
  rwa [← hw, Units.mul_inv] at h3

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.isOpenImmersion_specMap_of_off_center {p : ℕ} [Fact p.Prime] {V B : Scheme.{u}} (ρ : V ⟶ B) (πV : V.IdealSheafData)
    (πB : B.IdealSheafData) (hπ : πV = πB.comap ρ) (U : B.Opens) (hU : (U : Set B) = (πB.support : Set B)ᶜ)
    [IsIso (ρ ∣_ U)] (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (χB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart B p) [IsOpenImmersion χ.c] [IsOpenImmersion χB.c]
    (f : (χB.S ⧸ Ideal.span {χB.C.equation p}) →+* (χ.S ⧸ Ideal.span {χ.C.equation p}))
    (hcomm : Spec.map (CommRingCat.ofHom f) ≫ χB.c = χ.c ≫ ρ)
    (hoff : ∀ x, χ.c x ∉ πV.support) : IsOpenImmersion (Spec.map (CommRingCat.ofHom f)) := by
  have hr : Set.range χ.c ⊆ Set.range (ρ ⁻¹ᵁ U).ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    show ρ (χ.c x) ∈ (U : Set B)
    rw [hU]
    intro hm
    apply hoff x
    rw [hπ, Scheme.IdealSheafData.support_comap]
    exact hm
  have hc' : IsOpenImmersion.lift (ρ ⁻¹ᵁ U).ι χ.c hr ≫ (ρ ⁻¹ᵁ U).ι = χ.c :=
    IsOpenImmersion.lift_fac _ _ _
  haveI : IsOpenImmersion (IsOpenImmersion.lift (ρ ⁻¹ᵁ U).ι χ.c hr ≫ (ρ ⁻¹ᵁ U).ι) := by
    rw [hc']
    infer_instance
  haveI : IsOpenImmersion (IsOpenImmersion.lift (ρ ⁻¹ᵁ U).ι χ.c hr) :=
    IsOpenImmersion.of_comp _ (ρ ⁻¹ᵁ U).ι
  have hcomp : χ.c ≫ ρ = IsOpenImmersion.lift (ρ ⁻¹ᵁ U).ι χ.c hr ≫ (ρ ∣_ U) ≫ U.ι := by
    rw [morphismRestrict_ι, ← Category.assoc, hc']
  haveI : IsOpenImmersion (χ.c ≫ ρ) := by
    rw [hcomp]
    infer_instance
  haveI : IsOpenImmersion (Spec.map (CommRingCat.ofHom f) ≫ χB.c) := by
    rw [hcomm]
    infer_instance
  exact IsOpenImmersion.of_comp _ χB.c

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.SpecMapOpenImmersion
