import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.Defs
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.SectionFractions
open AlgebraicGeometry CategoryTheory

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {X : Scheme.{u}} {Uc : X.Opens} [IsIntegral Uc] {Kf : Type u} [Field Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf]
variable (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel Uc (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionFraction_restrict (U U' : X.Opens) (h : U' ≤ U) (hgen : genericPoint Uc ∈ Uc.ι ⁻¹ᵁ U)
    (hgen' : genericPoint Uc ∈ Uc.ι ⁻¹ᵁ U') (f : Γ(X, U)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M U' hgen' ((X.presheaf.map (homOfLE h).op).hom f) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M U hgen f := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField
  congr 1
  have e := congrArg (fun q => q.hom f) (Uc.ι.naturality (homOfLE h).op)
  simp only [CommRingCat.comp_apply] at e
  erw [e]
  exact TopCat.Presheaf.germ_res_apply _ _ _ _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionFraction_injective (U : X.Opens) (hUc : U ≤ Uc) (hgen : genericPoint Uc ∈ Uc.ι ⁻¹ᵁ U) :
    Function.Injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M U hgen) := by
  intro a b hab
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField at hab
  have h1 := M.bij.1 hab
  have h2 := germ_injective_of_isIntegral (X := (Uc : Scheme.{u})) (U := Uc.ι ⁻¹ᵁ U) _ hgen h1
  have hle : Uc.ι ''ᵁ Uc.ι ⁻¹ᵁ U = U := by
    ext x; simp only [Scheme.Hom.coe_image, Scheme.Hom.coe_preimage, Set.image_preimage_eq_inter_range,
      Scheme.Opens.range_ι]
    exact ⟨fun h => h.1, fun h => ⟨h, hUc h⟩⟩
  rw [Scheme.Opens.ι_app] at h2
  have hiso : IsIso (homOfLE (x := Uc.ι ''ᵁ Uc.ι ⁻¹ᵁ U) (Set.image_preimage_subset _ _)).op :=
    ⟨⟨(homOfLE hle.ge).op, rfl, rfl⟩⟩
  exact (ConcreteCategory.bijective_of_isIso (X.presheaf.map (homOfLE _).op)).1 h2

variable {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {ξ : WittVector p O}
  (g : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {ξ})) ⟶ X)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionValue_restrict (U U' : X.Opens) (h : U' ≤ U) (hU : g ⁻¹ᵁ U = ⊤) (hU' : g ⁻¹ᵁ U' = ⊤) (f : Γ(X, U)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue Vp g U' hU' ((X.presheaf.map (homOfLE h).op).hom f) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue Vp g U hU f := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue
  congr 2
  have e := congrArg (fun q => q.hom f) (g.naturality (homOfLE h).op)
  simp only [CommRingCat.comp_apply] at e
  erw [e]
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionValue_mul (U : X.Opens) (hU : g ⁻¹ᵁ U = ⊤) (a b : Γ(X, U)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue Vp g U hU (a * b) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue Vp g U hU a * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue Vp g U hU b := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionValue_add (U : X.Opens) (hU : g ⁻¹ᵁ U = ⊤) (a b : Γ(X, U)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue Vp g U hU (a + b) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue Vp g U hU a + _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue Vp g U hU b := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionValue_one (U : X.Opens) (hU : g ⁻¹ᵁ U = ⊤) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue Vp g U hU 1 = 1 := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionValue_intCast (U : X.Opens) (hU : g ⁻¹ᵁ U = ⊤) (n : ℤ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue Vp g U hU n = n := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionFraction_mul (U : X.Opens) (hgen : genericPoint Uc ∈ Uc.ι ⁻¹ᵁ U) (a b : Γ(X, U)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M U hgen (a * b) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M U hgen a * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M U hgen b := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionFraction_add (U : X.Opens) (hgen : genericPoint Uc ∈ Uc.ι ⁻¹ᵁ U) (a b : Γ(X, U)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M U hgen (a + b) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M U hgen a + _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M U hgen b := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionFraction_one (U : X.Opens) (hgen : genericPoint Uc ∈ Uc.ι ⁻¹ᵁ U) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M U hgen 1 = 1 := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionFraction_intCast (U : X.Opens) (hgen : genericPoint Uc ∈ Uc.ι ⁻¹ᵁ U) (n : ℤ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M U hgen n = n := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField]

end
end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.SectionFractions
