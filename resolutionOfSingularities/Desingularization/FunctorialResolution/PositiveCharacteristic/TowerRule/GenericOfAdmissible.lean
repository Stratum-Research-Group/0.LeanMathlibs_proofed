import Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsGerms
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.GenericSpans
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.RegularityAlongSmooth.StalksAndLocalizations
import Desingularization.FunctorialResolution.SmoothDescent.DescentConditions
import Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.LocalCenterChoices
import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.AffineBlowupUniversal
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Blowup.BlowupIntegral
import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.Blowup.BlowupProperties
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.GenericOfAdmissible
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section

variable {k : Type u} [Field k] {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.proper_projection (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (i : ℕ) : IsProper ((R.tower V).p i) := by
  obtain ⟨_, _, _, h⟩ := R.tower_admissible V
  exact (h i).2.2.2.1

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.isClosed_color (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (i n : ℕ) : IsClosed ((R.tower V).B i n) := by
  obtain ⟨_, _, _, h⟩ := R.tower_admissible V
  exact (h i).2.2.2.2.2.2.2.1 n

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.isLocallyNoetherian_stage (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (i : ℕ) : IsLocallyNoetherian ((R.tower V).Y i) := by
  have := R.proper_projection V i
  have := V.variety.lft
  exact LocallyOfFiniteType.isLocallyNoetherian ((R.tower V).p i ≫ V.variety.s)

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.isLocallyNoetherian_localScheme (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (ξ : V.variety.X) : IsLocallyNoetherian (R.localStage V ξ) := by
  have := R.proper_projection V j
  have := V.variety.lft
  have : IsLocallyNoetherian V.variety.X := LocallyOfFiniteType.isLocallyNoetherian V.variety.s
  show IsLocallyNoetherian (pullback ((R.tower V).p j) (V.variety.X.fromSpecStalk ξ))
  infer_instance

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.isLocallyNoetherian_datumBlowup {V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} {ξ : V.variety.X} (D : R.LocalBlowupDatum V ξ) : IsLocallyNoetherian D.blowupScheme := by
  have := R.isLocallyNoetherian_localScheme V ξ
  have : LocallyOfFiniteType D.proj := _root_.Desingularization.Blowup.locallyOfFiniteType_of_isBlowupAlongIdealSheaf D.isBlowup
  exact LocallyOfFiniteType.isLocallyNoetherian D.proj

end

section

variable {k : Type u} [Field k] {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)

theorem _root_.Desingularization.FunctorialResolution.SmoothDescent.generic_of_admissible (hGS : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsSmoothInvariant.{u}) (hGL : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsStalkInvariant.{u}) : _root_.Desingularization.FunctorialResolution.SmoothDescent.GoodPointsGenericAt R := by
  intro V W a w ξ haw hξ D hok
  have hwS : w ∈ R.unresolvedLocus W := by
    rw [R.sing_eq_preimage hGS a]
    show a.morphism w ∈ R.unresolvedLocus V
    rw [haw]
    exact hξ.1
  refine ⟨hwS, fun x hx hxw ↦ ?_⟩
  by_contra hne
  obtain ⟨z, hz, rfl⟩ := hx
  obtain ⟨q, hq⟩ : (R.tower W).p j z ∈ Set.range (W.variety.X.fromSpecStalk w) := by
    rw [Scheme.range_fromSpecStalk]
    exact hxw
  obtain ⟨z', h1, h2⟩ := Scheme.Pullback.exists_preimage_pullback (f := (R.tower W).p j)
    (g := W.variety.X.fromSpecStalk w) z q hq.symm
  have hnot : z' ∉ D.center.support := by
    intro hs
    have hc : z' ∈ R.localStageToSpecStalk W w ⁻¹' {IsLocalRing.closedPoint (W.variety.X.presheaf.stalk w)} := hok.1 ▸ hs
    apply hne
    rw [← hq, ← h2]
    show W.variety.X.fromSpecStalk w (R.localStageToSpecStalk W w z') = w
    rw [show R.localStageToSpecStalk W w z' = _ from hc, Scheme.fromSpecStalk_closedPoint]
  obtain ⟨b, hb, hiso⟩ := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exists_isIso_stalkMap_of_isBlowup D.proj D.center D.isBlowup z' hnot
  have := R.isLocallyNoetherian_stage W j
  have := R.isLocallyNoetherian_localScheme W w
  have := R.isLocallyNoetherian_datumBlowup D
  let C : ℕ ⊕ ℕ → Set ((R.tower W).Y j) := Sum.elim ((R.tower W).B j) (fun _ => ∅)
  have hbS : b ∉ D.proj ⁻¹' (D.center.support : Set (R.localStage W w)) := by
    show D.proj b ∉ (D.center.support : Set (R.localStage W w))
    rw [hb]; exact hnot
  have hclS : IsClosed (D.proj ⁻¹' (D.center.support : Set (R.localStage W w))) :=
    D.center.support.isClosed.preimage D.proj.continuous
  have hgerm : ∀ b' : D.blowupScheme, b' ⤳ b → ∀ n, b' ∈ R.localColors D n ↔ b' ∈ D.proj ⁻¹' (R.localStageToStage W w ⁻¹' C n) := by
    intro b' hb' n
    have hb'S : b' ∉ D.proj ⁻¹' (D.center.support : Set (R.localStage W w)) := fun h => hbS (hb'.mem_closed hclS h)
    cases n with
    | inl n =>
      show b' ∈ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.strictTransformSet D.proj _ (R.localStageToStage W w ⁻¹' (R.tower W).B j n) ↔ b' ∈ D.proj ⁻¹' (R.localStageToStage W w ⁻¹' (R.tower W).B j n)
      have hcl : IsClosed (D.proj ⁻¹' (R.localStageToStage W w ⁻¹' (R.tower W).B j n)) :=
        ((R.isClosed_color W j n).preimage (R.localStageToStage W w).continuous).preimage D.proj.continuous
      constructor
      · intro h; exact closure_minimal Set.sdiff_subset hcl h
      · intro h; exact subset_closure ⟨h, hb'S⟩
    | inr m =>
      show b' ∈ D.exceptional m ↔ b' ∈ D.proj ⁻¹' (R.localStageToStage W w ⁻¹' ∅)
      simp only [Set.preimage_empty, Set.mem_empty_iff_false, iff_false]
      intro h
      apply hb'S
      rw [← hok.2.2.2.1]
      exact Set.mem_iUnion.mpr ⟨m, h⟩
  have g1 := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.isNormalCrossingsAt_congr_generizations _ _ _ b hgerm (hok.2.2.2.2 b)
  rw [Scheme.IdealSheafData.comap_comp] at g1
  have g2 := (hGL _ _ D.proj b hiso (fun n => R.localStageToStage W w ⁻¹' C n) _).mp g1
  rw [hb, Scheme.IdealSheafData.comap_comp] at g2
  have hiso2 : IsIso ((R.localStageToStage W w).stalkMap z') := _root_.Desingularization.FunctorialResolution.RegularityAlongSmooth.localization_stalk_iso _ _ _ _ _
  have g3 := (hGL _ _ (R.localStageToStage W w) z' hiso2 C _).mp g2
  have g4 := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.isNormalCrossingsAt_of_sumElim_empty _ _ _ g3
  rw [show R.localStageToStage W w z' = z from h1] at g4
  exact hz g4

end

section

theorem _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.generic_of_admissible_of_invariance (hGS : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsSmoothInvariant.{u}) (hGL : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsStalkInvariant.{u}) : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.GoodPointsGeneric.{u} :=
  fun _ _ _ _ _ _ _ _ R => _root_.Desingularization.FunctorialResolution.SmoothDescent.generic_of_admissible R hGS hGL

end

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.GenericOfAdmissible
