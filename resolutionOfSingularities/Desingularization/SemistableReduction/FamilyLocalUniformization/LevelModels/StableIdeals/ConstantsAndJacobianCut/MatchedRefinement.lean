import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.MatchedSemistableRefinement
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FormsDirected
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

def LevelsEventuallyMatched {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (ξ : Subalgebra g.vE.integer A.K) (c : ℕ) (D : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ResidueFrameData A ξ c) (L₁ : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K),
    ∃ LT₁ : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g D.K', ∀ LT : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g D.K', LT₁ ≤ LT → ∃ L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K, L₁ ≤ L ∧ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsMatchedLevel L LT D.ρ

def ExistsSingleIdealOfTwoBlowupsAtLevel {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ (B : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (a₁ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE B.K), B.c.M = [] → B.IsStableIdeal a₁ → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup B.variety a₁) →
    Nonempty (Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g B.K) →
    Desingularization.SemistableReduction.LevelSubrings.ForAllLargeForms fun LT : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g B.K => ∀ 𝔨 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE B.K,
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup B.variety a₁) 𝔨 → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup B.variety a₁) 𝔨 (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g B.K) →
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup B.variety a₁) 𝔨) →
      (∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup B.variety a₁, 𝔨 R = LT.spanImage R {m | LT.incl m ∈ 𝔨 R ∧ m ∈ Desingularization.LogRegularModels.monomials LT.uniformizerIdeal (LT.comapSubalgebra R)}) →
      Desingularization.SemistableReduction.LevelSubrings.SpaceIsOfLevel LT (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup B.variety a₁) → Desingularization.SemistableReduction.LevelSubrings.IdealIsOfLevelOn LT (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup B.variety a₁) 𝔨 →
      Desingularization.SemistableReduction.LevelSubrings.SpaceIsOfLevel LT (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup B.variety a₁) 𝔨) →
      (∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup B.variety a₁) 𝔨, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R → Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver LT R ∧ Desingularization.SemistableReduction.LevelSubrings.IsSemistableAt LT.formUniformizer (LT.comapSubalgebra R)) →
      ∃ a : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE B.K, B.F.IsAdmissibleIdeal B.variety a ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn B.variety a (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g B.K) ∧
        Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup B.variety a) ∧ Desingularization.SemistableReduction.LevelSubrings.SpaceIsOfLevel LT B.variety ∧ Desingularization.SemistableReduction.LevelSubrings.IdealIsOfLevelOn LT B.variety a ∧ Desingularization.SemistableReduction.LevelSubrings.SpaceIsOfLevel LT (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup B.variety a) ∧
        ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup B.variety a, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R → R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup B.variety a₁) 𝔨

def PullbackPrincipalOfPrincipalBelow {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra g.Eb K] (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (I 𝔨 J' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X →
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X I) → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X I) 𝔨) →
    (∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X I, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsPrincipalAt (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback X J') R) →
    ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X I) 𝔨, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsPrincipalAt (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback X J') R

def PullbackPrincipalAtHorizontal {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra g.Eb K] (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (a J' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X →
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf X J' → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn X J' (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K) →
    ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X a, ¬ Desingularization.SemistableReduction.LevelSubrings.IsVertical g R → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsPrincipalAt (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback X J') R

def CosupportInUniformizerOfAdmissibleIdeal {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ (B : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE B.K), B.F.IsAdmissibleIdeal B.variety J → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn B.variety J (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g B.K)

theorem existsMatchedRefinement_of_principalHorizontal {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (hm : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelsEventuallyMatched g) (ho : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsSingleIdealOfTwoBlowupsAtLevel g) (hp : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PullbackPrincipalOfPrincipalBelow g) (hh : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PullbackPrincipalAtHorizontal g)
    (hc : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.CosupportInUniformizerOfAdmissibleIdeal g) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsMatchedSemistableRefinementOfPremises g := by
  intro _ hg _ _ _ _ A ξ c D a₁ J' hM h1 hJ hv hgp L₁
  obtain ⟨LT₁, hLT₁⟩ := hm A ξ c D L₁
  have hM' : D.toUniformizerFrame.c.M = [] := by
    have h := D.res.lifts
    rw [hM] at h
    exact List.forall₂_nil_left_iff.1 h
  obtain ⟨LT₂, hLT₂⟩ := ho D.toUniformizerFrame a₁ hM' h1 hv ⟨LT₁⟩
  obtain ⟨LT₃, h13, h23⟩ := (Desingularization.SemistableReduction.LevelSubrings.formsDirected kk g D.K').1 LT₁ LT₂
  obtain ⟨_, LT, 𝔨, ha, _, hk, _, hlm, hl, hss⟩ := hg 1 (fun _ => D.K') (fun _ => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup D.F'.X a₁) (fun _ => D.ff) (fun _ => hv)
    (fun _ R hR => (hgp R hR).1) (fun _ => LT₃)
  obtain ⟨L, hL, hmat⟩ := hLT₁ (LT 0) (le_trans h13 (ha 0))
  obtain ⟨a, hq, hcos, hvar, hlX, hlI, hlN, hvert⟩ := hLT₂ (LT 0) (le_trans h23 (ha 0)) (𝔨 0) (hk 0).1 (hk 0).2.1 (hk 0).2.2 (hlm 0)
    (hl 0).1 (hl 0).2.1 (hl 0).2.2 (hss 0)
  refine ⟨L, LT 0, a, hL, hmat, ⟨hq, hcos, hvar, hlX, hlI, hlN, fun R hR hV => hss 0 R (hvert R hR hV) hV⟩, fun R hR => ?_⟩
  by_cases hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R
  · exact hp D.K' D.F'.X a₁ (𝔨 0) J' D.F'.var hv (hk 0).2.2 (fun R₁ hR₁ => (hgp R₁ hR₁).2) R (hvert R hR hV)
  · exact hh D.K' D.F'.X a J' D.F'.var hJ.1.1 (hc D.toUniformizerFrame J' hJ.1) R hR hV

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
