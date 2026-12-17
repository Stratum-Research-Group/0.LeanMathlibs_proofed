import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.SectionFractions
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.FractionsOfSections
open AlgebraicGeometry CategoryTheory

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {X : Scheme.{u}} {Uc : X.Opens} [IsIntegral Uc] {Kf : Type u} [Field Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf]
variable (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel Uc (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf)
variable (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O}
  (g : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {ξ})) ⟶ X)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.IsFractionOfSections (m : Kf) : Prop :=
  ∃ (U : X.Opens) (_ : U ≤ Uc) (hU : g ⁻¹ᵁ U = ⊤) (hgen : genericPoint Uc ∈ Uc.ι ⁻¹ᵁ U) (a b : Γ(X, U)),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue Vp g U hU b ≠ 0 ∧ m * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M U hgen b = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M U hgen a

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionValue_cross_mul {m : Kf} {U U' : X.Opens} (hUc : U ≤ Uc) (hU : g ⁻¹ᵁ U = ⊤) (hU' : g ⁻¹ᵁ U' = ⊤)
    (hgen : genericPoint Uc ∈ Uc.ι ⁻¹ᵁ U) (hgen' : genericPoint Uc ∈ Uc.ι ⁻¹ᵁ U')
    (a b : Γ(X, U)) (a' b' : Γ(X, U')) (h : m * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M U hgen b = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M U hgen a)
    (h' : m * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M U' hgen' b' = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M U' hgen' a') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue Vp g U hU a * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue Vp g U' hU' b' = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue Vp g U' hU' a' * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue Vp g U hU b := by
  have hW : g ⁻¹ᵁ (U ⊓ U') = ⊤ := by
    show g ⁻¹ᵁ U ⊓ g ⁻¹ᵁ U' = ⊤
    rw [hU, hU', top_inf_eq]
  have hgW : genericPoint Uc ∈ Uc.ι ⁻¹ᵁ (U ⊓ U') := ⟨hgen, hgen'⟩
  have key : (X.presheaf.map (homOfLE (inf_le_left : U ⊓ U' ≤ U)).op).hom a *
      (X.presheaf.map (homOfLE (inf_le_right : U ⊓ U' ≤ U')).op).hom b' =
      (X.presheaf.map (homOfLE (inf_le_right : U ⊓ U' ≤ U')).op).hom a' *
      (X.presheaf.map (homOfLE (inf_le_left : U ⊓ U' ≤ U)).op).hom b := by
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionFraction_injective M _ (inf_le_left.trans hUc) hgW
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionFraction_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionFraction_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionFraction_restrict M U (U ⊓ U') inf_le_left hgen hgW,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionFraction_restrict M U' (U ⊓ U') inf_le_right hgen' hgW, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionFraction_restrict M U' (U ⊓ U') inf_le_right hgen' hgW,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionFraction_restrict M U (U ⊓ U') inf_le_left hgen hgW, ← h, ← h']
    ring
  have := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue Vp g _ hW) key
  rwa [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionValue_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionValue_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionValue_restrict g U (U ⊓ U') inf_le_left hU hW,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionValue_restrict g U' (U ⊓ U') inf_le_right hU' hW, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionValue_restrict g U' (U ⊓ U') inf_le_right hU' hW,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionValue_restrict g U (U ⊓ U') inf_le_left hU hW] at this

variable [IsDomain (WittVector p O ⧸ Ideal.span {ξ})]

open Classical in
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.evalFraction (m : Kf) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp ξ :=
  if hm : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.IsFractionOfSections M Vp g m then
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue Vp g _ hm.choose_spec.choose_spec.choose (hm.choose_spec.choose_spec.choose_spec.choose_spec.choose) /
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue Vp g _ hm.choose_spec.choose_spec.choose
        (hm.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose)
  else 0

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.evalFraction_eq_div {m : Kf} {U : X.Opens} (hUc : U ≤ Uc) (hU : g ⁻¹ᵁ U = ⊤) (hgen : genericPoint Uc ∈ Uc.ι ⁻¹ᵁ U)
    (a b : Γ(X, U)) (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue Vp g U hU b ≠ 0) (h : m * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M U hgen b = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M U hgen a) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.evalFraction M Vp g m = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue Vp g U hU a / _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue Vp g U hU b := by
  have hm : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.IsFractionOfSections M Vp g m := ⟨U, hUc, hU, hgen, a, b, hb, h⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.evalFraction, dif_pos hm]
  obtain ⟨hb', h'⟩ := hm.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  rw [div_eq_div_iff hb' hb]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionValue_cross_mul M Vp g hm.choose_spec.choose _ hU _ hgen _ _ a b h' h

variable {Vp M g}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.isFractionOfSections_mul {m m' : Kf} (hm : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.IsFractionOfSections M Vp g m) (hm' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.IsFractionOfSections M Vp g m') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.IsFractionOfSections M Vp g (m * m') ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.evalFraction M Vp g (m * m') = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.evalFraction M Vp g m * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.evalFraction M Vp g m' := by
  obtain ⟨U, hUc, hU, hgen, a, b, hb, h⟩ := hm
  obtain ⟨U', hUc', hU', hgen', a', b', hb', h'⟩ := hm'
  have hW : g ⁻¹ᵁ (U ⊓ U') = ⊤ := by
    show g ⁻¹ᵁ U ⊓ g ⁻¹ᵁ U' = ⊤
    rw [hU, hU', top_inf_eq]
  have hgW : genericPoint Uc ∈ Uc.ι ⁻¹ᵁ (U ⊓ U') := ⟨hgen, hgen'⟩
  have hWc : U ⊓ U' ≤ Uc := inf_le_left.trans hUc
  set r := X.presheaf.map (homOfLE (inf_le_left : U ⊓ U' ≤ U)).op
  set r' := X.presheaf.map (homOfLE (inf_le_right : U ⊓ U' ≤ U')).op
  have hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue Vp g _ hW (r.hom b * r'.hom b') ≠ 0 := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionValue_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionValue_restrict g U _ _ hU hW, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionValue_restrict g U' _ _ hU' hW]
    exact mul_ne_zero hb hb'
  have hE : m * m' * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M _ hgW (r.hom b * r'.hom b') = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M _ hgW (r.hom a * r'.hom a') := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionFraction_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionFraction_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionFraction_restrict M U _ _ hgen hgW, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionFraction_restrict M U' _ _ hgen' hgW,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionFraction_restrict M U _ _ hgen hgW, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionFraction_restrict M U' _ _ hgen' hgW, ← h, ← h']
    ring
  refine ⟨⟨_, hWc, hW, hgW, _, _, hB, hE⟩, ?_⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.evalFraction_eq_div M Vp g hWc hW hgW _ _ hB hE, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.evalFraction_eq_div M Vp g hUc hU hgen a b hb h,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.evalFraction_eq_div M Vp g hUc' hU' hgen' a' b' hb' h', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionValue_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionValue_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionValue_restrict g U _ _ hU hW,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionValue_restrict g U' _ _ hU' hW, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionValue_restrict g U _ _ hU hW, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionValue_restrict g U' _ _ hU' hW, div_mul_div_comm]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.isFractionOfSections_add {m m' : Kf} (hm : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.IsFractionOfSections M Vp g m) (hm' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.IsFractionOfSections M Vp g m') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.IsFractionOfSections M Vp g (m + m') ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.evalFraction M Vp g (m + m') = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.evalFraction M Vp g m + _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.evalFraction M Vp g m' := by
  obtain ⟨U, hUc, hU, hgen, a, b, hb, h⟩ := hm
  obtain ⟨U', hUc', hU', hgen', a', b', hb', h'⟩ := hm'
  have hW : g ⁻¹ᵁ (U ⊓ U') = ⊤ := by
    show g ⁻¹ᵁ U ⊓ g ⁻¹ᵁ U' = ⊤
    rw [hU, hU', top_inf_eq]
  have hgW : genericPoint Uc ∈ Uc.ι ⁻¹ᵁ (U ⊓ U') := ⟨hgen, hgen'⟩
  have hWc : U ⊓ U' ≤ Uc := inf_le_left.trans hUc
  set r := X.presheaf.map (homOfLE (inf_le_left : U ⊓ U' ≤ U)).op
  set r' := X.presheaf.map (homOfLE (inf_le_right : U ⊓ U' ≤ U')).op
  have hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue Vp g _ hW (r.hom b * r'.hom b') ≠ 0 := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionValue_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionValue_restrict g U _ _ hU hW, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionValue_restrict g U' _ _ hU' hW]
    exact mul_ne_zero hb hb'
  have hE : (m + m') * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M _ hgW (r.hom b * r'.hom b') =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M _ hgW (r.hom a * r'.hom b' + r'.hom a' * r.hom b) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionFraction_add, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionFraction_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionFraction_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionFraction_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionFraction_restrict M U _ _ hgen hgW, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionFraction_restrict M U' _ _ hgen' hgW,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionFraction_restrict M U _ _ hgen hgW, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionFraction_restrict M U' _ _ hgen' hgW, ← h, ← h']
    ring
  refine ⟨⟨_, hWc, hW, hgW, _, _, hB, hE⟩, ?_⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.evalFraction_eq_div M Vp g hWc hW hgW _ _ hB hE, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.evalFraction_eq_div M Vp g hUc hU hgen a b hb h,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.evalFraction_eq_div M Vp g hUc' hU' hgen' a' b' hb' h', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionValue_add, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionValue_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionValue_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionValue_mul,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionValue_restrict g U _ _ hU hW, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionValue_restrict g U' _ _ hU' hW, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionValue_restrict g U' _ _ hU' hW, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionValue_restrict g U _ _ hU hW,
    div_add_div _ _ hb hb']
  congr 1
  ring

end
end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.FractionsOfSections
