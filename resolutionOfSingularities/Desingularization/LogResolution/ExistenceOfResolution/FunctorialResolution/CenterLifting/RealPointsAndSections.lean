import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.FractionsAtGenericPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.LiftsToOpens
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.StalksToIntegers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.Defs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.RealPointsAndSections
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {Kf : Type u} [Field Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (WittVector p O)] {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.section_stalk_functionField {X : Scheme.{u}} {Uc : X.Opens} [IsIntegral Uc] (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel Uc (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf)
    (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) [IsLocalRing (WittVector p O ⧸ Ideal.span {P.ξ})]
    (gU : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {P.ξ})) ⟶ (Uc : Scheme.{u}))
    (U : X.Opens) (hxU : Uc.ι.base (gU.base (IsLocalRing.closedPoint (WittVector p O ⧸ Ideal.span {P.ξ}))) ∈ U)
    (hgen : genericPoint Uc ∈ Uc.ι ⁻¹ᵁ U) (f : Γ(X, U)) :
    M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField _).hom ((Uc.ι.stalkMap _).hom ((X.presheaf.germ U _ hxU).hom f))) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M U hgen f := by
  have hxU' : gU.base (IsLocalRing.closedPoint (WittVector p O ⧸ Ideal.span {P.ξ})) ∈ Uc.ι ⁻¹ᵁ U := hxU
  rw [Scheme.Hom.germ_stalkMap_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField, ← CommRingCat.comp_apply]
  have e := TopCat.Presheaf.germ_stalkSpecializes (Uc : Scheme.{u}).presheaf hxU'
    ((genericPoint_spec (Uc : Scheme.{u})).specializes (Set.mem_univ _))
  rw [e]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.section_stalk_value {X : Scheme.{u}} {Uc : X.Opens} [IsIntegral Uc] (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel Uc (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf)
    (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) [IsLocalRing (WittVector p O ⧸ Ideal.span {P.ξ})]
    (gU : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {P.ξ})) ⟶ (Uc : Scheme.{u}))
    (U : X.Opens) (hU : (gU ≫ Uc.ι) ⁻¹ᵁ U = ⊤)
    (hxU : Uc.ι.base (gU.base (IsLocalRing.closedPoint (WittVector p O ⧸ Ideal.span {P.ξ}))) ∈ U) (f : Γ(X, U)) :
    algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp P.ξ) ((Scheme.stalkClosedPointTo gU).hom
      ((Uc.ι.stalkMap _).hom ((X.presheaf.germ U _ hxU).hom f))) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue Vp (gU ≫ Uc.ι) U hU f := by
  have hV := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.sectionValue_eq Vp (gU ≫ Uc.ι) U hU f
  rw [Scheme.stalkClosedPointTo_comp] at hV
  rw [hV]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.exists_stalk_of_section {X : Scheme.{u}} {Uc : X.Opens} [IsIntegral Uc] (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel Uc (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf)
    (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) [IsLocalRing (WittVector p O ⧸ Ideal.span {P.ξ})]
    (gU : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {P.ξ})) ⟶ (Uc : Scheme.{u}))
    (U : X.Opens) (hU : (gU ≫ Uc.ι) ⁻¹ᵁ U = ⊤) (hgen : genericPoint Uc ∈ Uc.ι ⁻¹ᵁ U)
    (f : Γ(X, U)) :
    ∃ t : (Uc : Scheme.{u}).presheaf.stalk (gU.base (IsLocalRing.closedPoint (WittVector p O ⧸ Ideal.span {P.ξ}))),
      M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField _).hom t) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M U hgen f ∧
      algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp P.ξ) ((Scheme.stalkClosedPointTo gU).hom t) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue Vp (gU ≫ Uc.ι) U hU f := by
  have hxU : Uc.ι.base (gU.base (IsLocalRing.closedPoint (WittVector p O ⧸ Ideal.span {P.ξ}))) ∈ U :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.mem_of_preimage_eq_top (gU ≫ Uc.ι) hU _
  exact ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.section_stalk_functionField M P gU U hxU hgen f, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.section_stalk_value M P gU U hU hxU f⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.fractionsAt_of_isRealPoint {X : Scheme.{u}} {Uc : X.Opens} [IsIntegral Uc] (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel Uc (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf)
    (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) [IsLocalRing (WittVector p O ⧸ Ideal.span {P.ξ})]
    (gU : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {P.ξ})) ⟶ (Uc : Scheme.{u}))
    (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.IsRealizedPoint M P (gU ≫ Uc.ι)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.FractionsAt M P gU := by
  intro m hm
  obtain ⟨U, hUle, hU, hgen, a, b, hb, hab⟩ := hR.2 m hm
  obtain ⟨ta, ea, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.exists_stalk_of_section M P gU U hU hgen a
  obtain ⟨tb, eb, vb⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.exists_stalk_of_section M P gU U hU hgen b
  refine ⟨ta, tb, fun h0 => hb ?_, ?_⟩
  · rw [← vb, h0, map_zero]
  · rw [ea, eb]; exact hab

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.isRealPoint_of_dominatesAt_fractionsAt {X : Scheme.{u}} {Uc : X.Opens} [IsIntegral Uc] (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel Uc (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf)
    (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) [IsLocalRing (WittVector p O ⧸ Ideal.span {P.ξ})]
    (gU : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {P.ξ})) ⟶ (Uc : Scheme.{u}))
    (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.DominatesAt M P gU) (hF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.FractionsAt M P gU) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.IsRealizedPoint M P (gU ≫ Uc.ι) := by
  refine ⟨fun U hUle hU hgen f => ?_, fun m hm => ?_⟩
  · have hxU := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.mem_of_preimage_eq_top (gU ≫ Uc.ι) hU (IsLocalRing.closedPoint _)
    obtain ⟨hmt, he⟩ := hD ((Uc.ι.stalkMap _).hom ((X.presheaf.germ U _ hxU).hom f))
    have eK := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.section_stalk_functionField M P gU U hxU hgen f
    refine ⟨eK ▸ hmt, ?_⟩
    exact (congrArg P.η (Subtype.ext eK.symm)).trans (he.trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.section_stalk_value M P gU U hU hxU f))
  · obtain ⟨a, c, hc, hmac⟩ := hF m hm
    obtain ⟨a', ha'⟩ : ∃ a', (Uc.ι.stalkMap (gU.base (IsLocalRing.closedPoint (WittVector p O ⧸ Ideal.span {P.ξ})))).hom a' = a :=
      ⟨(inv (Uc.ι.stalkMap (gU.base (IsLocalRing.closedPoint (WittVector p O ⧸ Ideal.span {P.ξ}))))).hom a, by rw [← CommRingCat.comp_apply, IsIso.inv_hom_id]; rfl⟩
    obtain ⟨c', hc'⟩ : ∃ c', (Uc.ι.stalkMap (gU.base (IsLocalRing.closedPoint (WittVector p O ⧸ Ideal.span {P.ξ})))).hom c' = c :=
      ⟨(inv (Uc.ι.stalkMap (gU.base (IsLocalRing.closedPoint (WittVector p O ⧸ Ideal.span {P.ξ}))))).hom c, by rw [← CommRingCat.comp_apply, IsIso.inv_hom_id]; rfl⟩
    obtain ⟨U1, hx1, a0, ha0⟩ := X.presheaf.exists_germ_eq a'
    obtain ⟨U2, hx2, c0, hc0⟩ := X.presheaf.exists_germ_eq c'
    have hxU : Uc.ι.base (gU.base (IsLocalRing.closedPoint (WittVector p O ⧸ Ideal.span {P.ξ}))) ∈ U1 ⊓ U2 ⊓ Uc :=
      ⟨⟨hx1, hx2⟩, (gU.base (IsLocalRing.closedPoint (WittVector p O ⧸ Ideal.span {P.ξ}))).2⟩
    let A : Γ(X, U1 ⊓ U2 ⊓ Uc) := (X.presheaf.map (homOfLE (inf_le_left.trans inf_le_left)).op).hom a0
    let C : Γ(X, U1 ⊓ U2 ⊓ Uc) := (X.presheaf.map (homOfLE (inf_le_left.trans inf_le_right)).op).hom c0
    have hA : (Uc.ι.stalkMap (gU.base (IsLocalRing.closedPoint (WittVector p O ⧸ Ideal.span {P.ξ})))).hom ((X.presheaf.germ _ _ hxU).hom A) = a := by
      rw [← ha', ← ha0, ← CommRingCat.comp_apply (X.presheaf.map _), X.presheaf.germ_res]
    have hC : (Uc.ι.stalkMap (gU.base (IsLocalRing.closedPoint (WittVector p O ⧸ Ideal.span {P.ξ})))).hom ((X.presheaf.germ _ _ hxU).hom C) = c := by
      rw [← hc', ← hc0, ← CommRingCat.comp_apply (X.presheaf.map _), X.presheaf.germ_res]
    have hU : (gU ≫ Uc.ι) ⁻¹ᵁ (U1 ⊓ U2 ⊓ Uc) = ⊤ := Scheme.preimage_eq_top_of_closedPoint_mem _ hxU
    have hxU' : gU.base (IsLocalRing.closedPoint (WittVector p O ⧸ Ideal.span {P.ξ})) ∈ Uc.ι ⁻¹ᵁ (U1 ⊓ U2 ⊓ Uc) := hxU
    have hgen : genericPoint Uc ∈ Uc.ι ⁻¹ᵁ (U1 ⊓ U2 ⊓ Uc) :=
      ((genericPoint_spec Uc).mem_open_set_iff (Uc.ι ⁻¹ᵁ (U1 ⊓ U2 ⊓ Uc)).isOpen).mpr ⟨_, trivial, hxU'⟩
    refine ⟨U1 ⊓ U2 ⊓ Uc, inf_le_right, hU, hgen, A, C, ?_, ?_⟩
    · rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.section_stalk_value M P gU _ hU hxU C, hC]
      intro h0
      exact hc ((map_eq_zero_iff _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.algebraMap_injective P)).mp h0)
    · rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.section_stalk_functionField M P gU _ hxU hgen A, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.section_stalk_functionField M P gU _ hxU hgen C, hA, hC]
      exact hmac

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.RealPointsAndSections
