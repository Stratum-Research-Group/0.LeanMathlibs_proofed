import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.LocalRingHomSurjective
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.GlobalIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.OpenImmersionOffCenter
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.isOpenImmersion_of_off_center {V B : Scheme.{u}} (ρ : V ⟶ B) (πV : V.IdealSheafData)
    (πB : B.IdealSheafData) (hπ : πV = πB.comap ρ) (U : B.Opens) (hU : (U : Set B) = (πB.support : Set B)ᶜ)
    [IsIso (ρ ∣_ U)] {Y YB : Scheme.{u}} (c : Y ⟶ V) (cB : YB ⟶ B) [IsOpenImmersion c] [IsOpenImmersion cB]
    (g : Y ⟶ YB) (hcomm : g ≫ cB = c ≫ ρ) (hoff : ∀ y, c y ∉ πV.support) : IsOpenImmersion g := by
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
  haveI : IsOpenImmersion (IsOpenImmersion.lift (ρ ⁻¹ᵁ U).ι c hr ≫ (ρ ⁻¹ᵁ U).ι) := by
    rw [hc']; infer_instance
  haveI : IsOpenImmersion (IsOpenImmersion.lift (ρ ⁻¹ᵁ U).ι c hr) :=
    IsOpenImmersion.of_comp _ (ρ ⁻¹ᵁ U).ι
  have hcomp : c ≫ ρ = IsOpenImmersion.lift (ρ ⁻¹ᵁ U).ι c hr ≫ (ρ ∣_ U) ≫ U.ι := by
    rw [morphismRestrict_ι, ← Category.assoc, hc']
  haveI : IsOpenImmersion (c ≫ ρ) := by rw [hcomp]; infer_instance
  haveI : IsOpenImmersion (g ≫ cB) := by rw [hcomm]; infer_instance
  exact IsOpenImmersion.of_comp _ cB

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.monomial_ne_zero_of_span_eq {p : ℕ} [Fact p.Prime] {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) [IsOpenImmersion χ.c]
    [IsDomain (χ.S ⧸ Ideal.span {χ.C.equation p})]
    (hsp : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (X.π.comap χ.c) =
      (Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)} : Set _)) :
    Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i) ≠ 0 := by
  intro h0
  have hnd := X.crs.2.2.2.2.2.2.1
  have hsub : Set.range χ.c ⊆ (X.π.support : Set X.V) := by
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ (X.π.comap χ.c).support := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.mem_support_iff_globalIdeal_le]
      intro r hr
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.mem_globalIdealOfSpec_iff, hsp, h0, Set.singleton_zero, Ideal.span_zero] at hr
      rw [(Submodule.mem_bot _).1 hr]
      exact Ideal.zero_mem _
    rw [Scheme.IdealSheafData.support_comap] at hx
    exact hx
  have hopen : IsOpen (Set.range χ.c) := χ.c.isOpenEmbedding.isOpen_range
  have hint : Set.range χ.c ⊆ interior (closure (X.π.support : Set X.V)) :=
    interior_maximal (hsub.trans subset_closure) hopen
  rw [show interior (closure (X.π.support : Set X.V)) = ∅ from hnd] at hint
  exact hint ⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (χ.S ⧸ Ideal.span {χ.C.equation p})), rfl⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.OpenImmersionOffCenter
