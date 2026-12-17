import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.StableRadicalClosure
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.GoodLocus.VanishingIdealOfGoodLocusComplement
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.GoodLocus.CloseUpBlowupGoodUnitLocus
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.GoodLocus.GoodBelowUnitRadius
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.NormalizedBlowupSpreadsOut
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.PrincipalProductIdeal
open scoped NNReal
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.FamilyLocalUniformization.SingularLocusIdeals Desingularization.NormalCrossings Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame
universe u

section
variable (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk)
include p

theorem exists_spreadingOut_isStableIdeal_vanishingIdealComplGoodLocus (hVarS : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties g.vE) (hIdlS : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties g.vE) (hStrictlyStableRadClosure : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.StrictlyStablePropertiesCoherentRadicalClosure g.vE)
    {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K} {B₀ : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelChainFrame L} {φ₁ 𝔨 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K} (hin : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelRefinementInput A L B₀ φ₁ 𝔨) :
    ∃ sp : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L A.variety, sp.IsLogRegularOffSpecialFiber ∧ B₀.F.X = sp.𝒳 ∧ Desingularization.LogRegularModels.IsCoherentIdeal sp.𝒳 L.uniformizerIdeal ∧ Desingularization.LogRegularModels.IsOpenSubspace (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusSpace sp) sp.𝒳 ∧ B₀.toTowerFrame.IsStableIdeal (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.vanishingIdealComplGoodLocus sp) ∧
      (∀ S ∈ sp.𝒳, (1 : L.formField) ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.vanishingIdealComplGoodLocus sp S ↔ S ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusSpace sp) ∧ B₀.F.G.IsCoveredByInvariantCharts (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusSpace sp) := by
  have hE := Desingularization.SemistableReduction.strong_embedded_local_uniformization kk p 0
  have hVar := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk
  have hSt := (Desingularization.SemistableReduction.FamilyLocalUniformization.BlowupFamilies.SemistableHypotheses.StabilityPropertyDerivation.strictStabilityProperties kk p 0 hE) B₀.toTowerFrame
  obtain ⟨sp, 𝔰, hHor, h𝔰, -, hdn, hX0⟩ := hin.m0.sp
  have hX : B₀.F.X = sp.𝒳 := hX0.trans (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.normalizedBlowup_model_eq_of_isIdealForm_one h𝔰 hdn)
  have hπ : Desingularization.LogRegularModels.IsCoherentIdeal sp.𝒳 L.uniformizerIdeal := by
    have h := B₀.F.idl
    rw [hX, B₀.hπ] at h
    exact h
  have hop := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isOpenSubspace_goodLocusSpace sp hπ hin.ref.lev.1
  have hne : (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusSpace sp).Nonempty := ⟨⊤, hVar.top sp.var, Or.inl ⟨trivial, L.formUniformizer_ne_zero_of_form, trivial⟩⟩
  have hc := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms kk).compl sp.var hop hne
  have hI : Desingularization.LogRegularModels.IsCoherentIdeal B₀.F.X (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.vanishingIdealComplGoodLocus sp) := by rw [hX]; exact hc.1
  have hsst := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isStrictlyStable_vanishingIdealComplGoodLocus p kk g hVarS hIdlS hStrictlyStableRadClosure hin sp hX
  have hcos : Desingularization.LogRegularModels.IsCosupportedIn B₀.F.X (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.vanishingIdealComplGoodLocus sp) B₀.F.π := by
    intro S hS x hx
    rw [B₀.hπ] at hx
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
    have hpS : L.formUniformizer ∈ S := sp.pin S (hX ▸ hS)
    have hxS : r • L.formUniformizer ∈ S := S.mul_mem r.2 hpS
    refine ⟨hxS, 1, Submodule.subset_span ?_⟩
    rw [pow_one]
    refine ⟨hxS, fun S' hS' hle hbad => ⟨hle hxS, fun hu => hbad ⟨hS', Or.inl ⟨hle hpS, L.formUniformizer_ne_zero_of_form, ?_⟩⟩⟩⟩
    have hsm : r • L.formUniformizer = (r : L.formField) * L.formUniformizer := rfl
    have hr0 : (r : L.formField) ≠ 0 := fun h0 => hu.2.1 (by rw [hsm, h0, zero_mul])
    have he : L.formUniformizer⁻¹ = (r : L.formField) * (r • L.formUniformizer)⁻¹ := by
      rw [hsm, mul_inv, ← mul_assoc, mul_inv_cancel₀ hr0, one_mul]
    rw [he]
    exact S'.mul_mem (hle r.2) hu.2.2
  have hinvI : B₀.F.G.IsInvariantIdeal B₀.F.X (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.vanishingIdealComplGoodLocus sp) := (hSt.2.2.2.2.2.2.2.2.2 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.vanishingIdealComplGoodLocus sp) hI hsst).1
  have hinvS := ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms kk).unit_open (Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.FrameTransport.isOpenSubspace_self hVar B₀.F.var) hI).2.2 B₀.F.G B₀.F.inv hinvI
  have hset : {R ∈ B₀.F.X | (1 : L.formField) ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.vanishingIdealComplGoodLocus sp R} = Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusSpace sp := by
    ext S
    constructor
    · rintro ⟨hS, h1⟩
      exact (hc.2.1 S (hX ▸ hS)).1 h1
    · intro hS
      exact ⟨hX ▸ hS.1, (hc.2.1 S hS.1).2 hS⟩
  rw [hset] at hinvS
  exact ⟨sp, hHor, hX, hπ, hop, hSt.1 _ hI hcos hsst, hc.2.1, hinvS⟩

theorem existsGoodLocusSpread_of_varietyProperties (hVarS : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties g.vE) (hIdlS : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties g.vE) (hStrictlyStableRadClosure : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.StrictlyStablePropertiesCoherentRadicalClosure g.vE) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsGoodLocusSpread g := by
  intro A L B₀ φ₁ 𝔨 hin
  obtain ⟨sp, hHor, hX, hπ, hop, -, -, hinv⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_spreadingOut_isStableIdeal_vanishingIdealComplGoodLocus p kk g hVarS hIdlS hStrictlyStableRadClosure hin
  exact ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusSpread sp hπ hin.ref.lev.1, fun S hS hu => hHor S hS.1 hu, by rw [hX]; exact hop, hinv,
    fun S hS hu => ⟨hX ▸ hS, Or.inl hu⟩, fun R hR h => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_goodLocusOfFrame_of_comapSubalgebra_mem_goodLocusSpace sp hR h⟩

theorem existsStableIdealCuttingGoodSpread_of_varietyProperties (hVarS : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties g.vE) (hIdlS : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties g.vE) (hStrictlyStableRadClosure : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.StrictlyStablePropertiesCoherentRadicalClosure g.vE) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsStableIdealCuttingGoodSpread g := by
  intro A L B₀ φ₁ 𝔨 hin sG hsG
  obtain ⟨sp, -, hX, -, -, hSt, hu, -⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_spreadingOut_isStableIdeal_vanishingIdealComplGoodLocus p kk g hVarS hIdlS hStrictlyStableRadClosure hin
  have hEq : sG.𝒳 = Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusSpace sp := by
    ext S
    constructor
    · intro hS
      refine ⟨hX ▸ hsG.op.1 hS, ?_⟩
      by_cases hv : L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S
      · obtain ⟨R, hR, -, rfl⟩ := sG.vert S hS hv
        exact Or.inr ⟨R, hR, rfl⟩
      · left
        by_contra hn
        exact hv ⟨sG.pin S hS, hn⟩
    · rintro ⟨hS, hu' | ⟨R, hR, rfl⟩⟩
      · exact hsG.full S (hX ▸ hS) hu'
      · exact sG.sub R hR
  exact ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.vanishingIdealComplGoodLocus sp, hSt, fun S hS => by rw [hEq]; exact hu S (hX ▸ hS)⟩

theorem existsLevelModelWithGoodSetOfPremises_of_unitRadiusOfVerticalOverGood (hVarS : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties g.vE) (hIdlS : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties g.vE) (hStrictlyStableRadClosure : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.StrictlyStablePropertiesCoherentRadicalClosure g.vE)
    (h4 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.UnitRadiusOfVerticalOverGood g) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLevelModelWithGoodSetOfPremises g :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsLevelModelWithGoodSetOfPremises_of_goodUpOfGoodUnitLocus g Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.normalizedBlowupSpreadsOutOfSpaceIsOfLevel (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsLevelLocalizedChainSameTorus_of_charP p kk) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsGoodLocusSpread_of_varietyProperties p kk g hVarS hIdlS hStrictlyStableRadClosure) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsLevelFormIdeal_of_isAlgClosed kk g) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsStableIdealCuttingGoodSpread_of_varietyProperties p kk g hVarS hIdlS hStrictlyStableRadClosure)
    (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsCloseUpBlowupWithGoodUnitLocus_of_isAlgClosed_of_charP p kk g) h4 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsPrincipalBlowupSetting_of_isAlgClosed_of_charP p kk) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodUnitLocusBlowupOfPrincipal_of_perfectBaseField g) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodBelowOfUnitRadius_of_valuedGround g) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodUpOfGoodUnitLocus_of_perfectBaseField g)

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
