import Desingularization.SemistableReduction.SemistableReductionOfLocalUniformization
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.NormalizedBlowupChart
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.IdealOfIdealForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.FormModelPoints
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.FormModelOfChartCover
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LogCoordDescent
import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.BaseChangeComponents

open AlgebraicGeometry CategoryTheory
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero

def ExistsFormCoveringVariety : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk] (g : RankOneBase kk) [CharZero g.Eb] (K : Type u) [Field K]
    [Algebra g.Eb K] (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K), IsFunctionField g K → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X → ∃ L : FunctionFieldForm g K, IsCoveredByFormCharts L X

def DiscreteSubfieldIntegersResidueCharZero : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk] (g : RankOneBase kk) [CharZero g.Eb] (L : DiscreteSubfield g),
    ∃ (O : Type u) (_ : CommRing O) (_ : IsDomain O) (_ : IsDiscreteValuationRing O) (_ : O ≃+* L.valuation.integer),
      CharZero (IsLocalRing.ResidueField O)

def ExistsFlatSchemeOfVariety : Prop :=
  ∀ (k : Type u) [Field k] (vk : Valuation k ℝ≥0) (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (κ : O ≃+* vk.integer) (Ks : Type u) [Field Ks] [Algebra k Ks] (𝒳 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace vk Ks),
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety 𝒳 →
    ∃ (X₀ : Scheme.{u}) (_ : IsIntegral X₀) (f : X₀ ⟶ Spec (CommRingCat.of O)) (M : ValuedFunctionFieldModel X₀ vk Ks),
      M.stalkSpace = 𝒳 ∧ (∀ y : O, M.baseFunction f y = algebraMap k Ks (κ y : k)) ∧
      IsSeparated f ∧ LocallyOfFiniteType f ∧ QuasiCompact f ∧ Flat f

def SmoothGenericFiberOfFormModel : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk] (g : RankOneBase kk) [CharZero g.Eb]
    (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K) (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (s : FormModel L X),
    IsFunctionField g K → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X → (∀ R ∈ X, ¬ IsVertical g R → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (groundConstantIdealOnBase g K) R) →
    ∀ (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (κ : O ≃+* L.valuation.integer)
      (X₀ : Scheme.{u}) [IsIntegral X₀] (f : X₀ ⟶ Spec (CommRingCat.of O)) (M : ValuedFunctionFieldModel X₀ L.valuation L.FormField),
      M.stalkSpace = s.𝒳 → (∀ y : O, M.baseFunction f y = algebraMap L.E L.FormField (κ y : L.E)) → IsSeparated f → LocallyOfFiniteType f →
      Smooth (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O)))))

def ExistsLogCoordinateBlowupAfterKummerBaseChange : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk] (g : RankOneBase kk) [CharZero g.Eb], Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE →
  ∀ (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K) (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (s : FormModel L X),
    IsFunctionField g K → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X → (∀ R ∈ X, ¬ IsVertical g R → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (groundConstantIdealOnBase g K) R) →
  ∀ (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (κ : O ≃+* L.valuation.integer)
    (X₀ : Scheme.{u}) [IsIntegral X₀] (f : X₀ ⟶ Spec (CommRingCat.of O)) (M : ValuedFunctionFieldModel X₀ L.valuation L.FormField),
    M.stalkSpace = s.𝒳 → (∀ y : O, M.baseFunction f y = algebraMap L.E L.FormField (κ y : L.E)) → Desingularization.SemistableModelConstruction.ToricModels.IsFlatModelWithSmoothGenericFiber f →
  ∀ (B : TopologicalSpace.Closeds X₀) (J : X₀.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X₀),
    (B : Set X₀) = Desingularization.SemistableModelConstruction.ToricModels.specialFiber f → Desingularization.IsStrictLogResolution B J π →
  ∀ (m : ℕ) (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O'] (ϖ : O) (ϖ' : O')
    (V' : Scheme.{u}) (ν : V' ⟶ Limits.pullback (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap O O')))),
    Desingularization.SemistableModelConstruction.ToricModels.IsToricKummerModel f π m O' ϖ ϖ' V' ν →
    ∃ (L' : FunctionFieldForm g K) (s' : FormModel L' X) (𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L'.valuation L'.FormField),
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf s'.𝒳 𝔍 ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn s'.𝒳 𝔍 L'.uniformizerIdeal ∧
      (∀ S' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup s'.𝒳 𝔍, ∀ (y : L'.FormField) (n : ℕ), y ∈ S' → y ^ n ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S' {L'.uniformizerForm} → 0 < n →
        y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S' {L'.uniformizerForm}) ∧
      ∀ S' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup s'.𝒳 𝔍, L'.uniformizerForm ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S' → ∃ C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates S' (L'.uniformizerIdeal S'), 0 < C.m

def NormalizedBlowupIsVariety : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk] (g : RankOneBase kk) [CharZero g.Eb] (K : Type u) [Field K]
    [Algebra g.Eb K] (L : FunctionFieldForm g K) (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K),
    IsFunctionField g K → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf X J → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn X J (groundConstantIdealOnBase g K) →
    FormModel L (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X J) → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X J)

def HorizontalPointsOfNormalizedBlowupMem : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K)
    (J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf X J → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn X J (groundConstantIdealOnBase g K) →
    ∀ R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X J, ¬ IsVertical g R' → R' ∈ X

def UniformizerNonunitOfVertical : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (R : Subalgebra g.vE.integer K), IsVertical g R → L.uniformizerForm ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.restrictSubalgebra R)

def NonunitsFormSubmodule : Prop :=
  ∀ (k : Type u) [Field k] (vk : Valuation k ℝ≥0) (K : Type u) [Field K] [Algebra k K] (W : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace vk K),
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety W → ∀ R ∈ W, ∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R

def LogCoordinatesLiftOfForm : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk] (g : RankOneBase kk) [CharZero g.Eb] (K : Type u) [Field K]
    [Algebra g.Eb K] (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K), IsFunctionField g K → IsVertical g R → IsPointDefinedOverForm L R →
    (∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) →
    ∀ C' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates (L.restrictSubalgebra R) (L.uniformizerIdeal (L.restrictSubalgebra R)), 0 < C'.m →
      ∃ C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R (groundConstantIdealOnBase g K R), SameLogCoord L C C'

theorem goodModel_of_scheme (hLev : ExistsFormCoveringVariety.{u}) (hO : DiscreteSubfieldIntegersResidueCharZero.{u}) (hSch : ExistsFlatSchemeOfVariety.{u}) (hSm : SmoothGenericFiberOfFormModel.{u})
    (hKS : ExistsLogCoordinateBlowupAfterKummerBaseChange.{u}) (hVar : NormalizedBlowupIsVariety.{u}) (hHor : HorizontalPointsOfNormalizedBlowupMem.{u}) (hVD : UniformizerNonunitOfVertical.{u}) (hNU : NonunitsFormSubmodule.{u})
    (hCU : LogCoordinatesLiftOfForm.{u}) : GoodNormalizedBlowupOfLocallyToricModel.{u} := by
  intro hG kk _ _ _ g _ rft K _ _ X hF hV hH
  obtain ⟨L, hL⟩ := hLev kk g K X hF hV
  obtain ⟨s⟩ := existsModelOfCoveredByFormCharts kk g K L X hV hL
  obtain ⟨O, _, _, _, κ, h0⟩ := hO kk g L.toDiscreteSubfieldOver
  obtain ⟨X₀, _, f, M, hsp, hfn, hsep, hlft, hqc, hfl⟩ := hSch L.E L.valuation O κ L.FormField s.𝒳 s.var
  have hsm := hSm kk g K L X s hF hV hH O κ X₀ f M hsp hfn hsep hlft
  have hin : Desingularization.SemistableModelConstruction.ToricModels.IsFlatModelWithSmoothGenericFiber f := ⟨hsep, hlft, hqc, hfl, hsm⟩
  obtain ⟨B, J, W, π, hB, hπ, m, O', _, _, _, _, ϖ, ϖ', V', ν, hK⟩ := hG O h0 X₀ f hin
  obtain ⟨L', s', 𝔍, hI, hC, hred, htor⟩ :=
    hKS kk g rft K L X s hF hV hH O κ X₀ f M hsp hfn hin B J W π hB hπ m O' ϖ ϖ' V' ν hK
  obtain ⟨J', hJ', hJc, hdn, -⟩ := existsIdealOfIdealForm kk g K L' X s' 𝔍 hV hI hC
  obtain ⟨s'', hs''⟩ := normalizedBlowup_isChartDefinedOverForm kk g K L' X s' J' 𝔍 hV hJ' hI hdn hred
  have hV' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X J') := hVar kk g K L' X J' hF hV hJ' hJc s''
  refine ⟨J', hJ', hJc, hV', fun R hR => ?_⟩
  by_cases hv : IsVertical g R
  · have hPt : IsPointDefinedOverForm L' R := (formModelPoints kk g K (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X J') L' s'' hV').1 R hR hv
    have hmem : L'.restrictSubalgebra R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup s'.𝒳 𝔍 := hs'' ▸ s''.sub R hR
    obtain ⟨C', hm⟩ := htor _ hmem (hVD kk g K L' R hv)
    obtain ⟨C, -⟩ := hCU kk g K L' R hF hv hPt (hNU g.Eb g.vE K _ hV' R hR) C' hm
    exact ⟨C⟩
  · exact hH R (hHor kk g K X J' hV hJ' hJc R hR hv) hv

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero
