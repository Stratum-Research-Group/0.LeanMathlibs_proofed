import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.LevelFrame
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.FieldOfDefinitionSeries
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.NormalizationFiniteness
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk}

def LevelFrame.VerticalPointsAreLevelForms {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K} (D : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelFrame A L) : Prop :=
  ∀ S ∈ D.F.X, (L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S ∨ (1 : L.formField) ∉ Desingularization.LogRegularModels.pullback D.F.X D.F.π S) →
    ∃ R ∈ A.variety, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R ∧ Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver L R ∧ S = L.comapSubalgebra R

def LiftsFamily {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K} (D : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelFrame A L) (m : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.PresentationFamily A.variety)
    (m' : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.ChartFamily D.F.X) : Prop :=
  ∀ S ∈ D.F.X, ∀ R₀ ∈ A.variety, Desingularization.LogRegularModels.Dominates S (L.comapSubalgebra R₀) →
    (∀ p' ∈ m'.presAt S, ∃ p ∈ m.presentationsAt R₀, Desingularization.SemistableReduction.LevelSubrings.IsLevelFormPresentation L p p') ∧ ∀ p ∈ m.presentationsAt R₀, ∃ p' ∈ m'.presAt S, Desingularization.SemistableReduction.LevelSubrings.IsLevelFormPresentation L p p'

def ExistsLevelFamilies (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE, Nonempty (Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K) →
    Desingularization.SemistableReduction.LevelSubrings.ForAllLargeForms fun L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K => Nonempty (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelFrame A L) →
      ∃ (D : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelFrame A L) (M : List (Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.ChartFamily D.F.X)), D.VerticalPointsAreLevelForms ∧ List.Forall₂ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LiftsFamily D) A.c.M M ∧
        ∀ m ∈ M, (∀ i, (m.p i).τ L.formUniformizer = C L.formUniformizer) ∧ m.IsStable D.F.X (Desingularization.LogRegularModels.pullback D.F.X D.F.π) ∧
          (∀ i, (m.p i).T = 0 ∨ ∀ R ∈ Desingularization.LogRegularModels.spec (m.A i), (m.p i).T ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback D.F.X D.F.π) R) ∧
          (∀ R ∈ D.F.X, (1 : L.formField) ∉ Desingularization.LogRegularModels.pullback D.F.X D.F.π R → R ∈ m.vt)

def RelativeUnitAtVerticalPoints (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE, Nonempty (Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K) →
    Desingularization.SemistableReduction.LevelSubrings.ForAllLargeForms fun L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K => ∀ (D : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelFrame A L) (M : List (Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.ChartFamily D.F.X)), D.VerticalPointsAreLevelForms →
      List.Forall₂ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LiftsFamily D) A.c.M M → ∀ m ∈ M, ∀ R ∈ D.F.X, L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits R → ∀ q ∈ m.presAt R,
        Desingularization.LogRegularModels.IsUnitIn R q.T → Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.IsRelativelyLogSubmersive (Desingularization.LogRegularModels.pullback D.F.X D.F.π) R L.formUniformizer (Desingularization.SemistableReduction.BallPresentations.composeList [D.t, q])
end

def LevelFormCommutes : Prop :=
  ∀ (kk : Type u) [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (K₀ : Subfield K)
    (R : Subalgebra g.vE.integer K) (p q : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE K) (p' q' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk L.formField),
    (K₀ : Set K) ⊆ Set.range L.incl → Desingularization.SemistableReduction.LevelSubrings.IsLevelFormPresentation L p p' → Desingularization.SemistableReduction.LevelSubrings.IsLevelFormPresentation L q q' → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.CommuteUpToSubstitutionOverSubfield K₀ R p q →
      Desingularization.SemistableReduction.BallPresentations.Commutes (L.comapSubalgebra R) p' q'

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk}

theorem expand_formUniformizer_eq_C {K : Type u} [Field K] [Algebra g.Eb K] {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE K}
    {p' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk L.formField} (h : Desingularization.SemistableReduction.LevelSubrings.IsLevelFormPresentation L p p') : p'.τ L.formUniformizer = C L.formUniformizer := by
  obtain ⟨hN, -, -, hτ⟩ := h
  have hpis : L.incl L.formUniformizer = algebraMap g.Eb K L.ϖ := (L.base L.ϖ L.mem).choose_spec
  have h0 : p.τ (L.incl L.formUniformizer) = C (L.incl L.formUniformizer) := by
    rw [hpis, p.τ.commutes, MvPowerSeries.algebraMap_apply]
  ext d
  apply L.incl.injective
  rw [hτ, h0, coeff_C, coeff_C]
  by_cases hd : d = 0
  · subst hd; simp
  · have h1 : Finsupp.equivMapDomain (finCongr hN) d ≠ 0 := by
      intro h2; apply hd; ext i; have := congrArg (fun e => e (finCongr hN i)) h2; simpa using this
    simp [hd, h1]

theorem exists_mem_rel_of_forall₂ {α β : Type*} {r : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ r l l') :
    ∀ b ∈ l', ∃ a ∈ l, r a b := by
  induction h with
  | nil => intro b hb; simp at hb
  | cons hab _ ih =>
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, h⟩ := ih b hb; exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

theorem pairwise_of_forall₂ {α β : Type*} {r : α → β → Prop} {P : α → α → Prop} {Q : β → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ r l l') (hP : l.Pairwise P) (hPQ : ∀ a b a' b', r a a' → r b b' → P a b → Q a' b') : l'.Pairwise Q := by
  induction h with
  | nil => exact List.Pairwise.nil
  | cons hab htl ih =>
    rw [List.pairwise_cons] at hP ⊢
    refine ⟨fun b' hb' => ?_, ih hP.2⟩
    obtain ⟨b, hb, hbb⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_mem_rel_of_forall₂ htl b' hb'
    exact hPQ _ _ _ _ hab hbb (hP.1 b hb)

theorem existsLevelChain_of_existsLevelFamilies (hF : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLevelFamilies g) (hU : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RelativeUnitAtVerticalPoints g) (hC : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelFormCommutes.{u}) (hB : Desingularization.SemistableReduction.LevelSubrings.RangeEmbeddingIsFiniteSubfieldCorrespondence.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLevelChain g := by
  intro A hne
  obtain ⟨K₀, hK₀, -, -, -, hcT, hcc⟩ := A.c.lev
  obtain ⟨L₀, hL₀⟩ := (hB kk g A.K).2 K₀ hK₀
  have hlev : Desingularization.SemistableReduction.LevelSubrings.ForAllLargeForms fun L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K => (K₀ : Set A.K) ⊆ Set.range L.incl := by
    refine ⟨L₀, fun L hL x hx => ?_⟩
    have h2 : L₀.incl.fieldRange ≤ L.incl.fieldRange := hL.2
    rw [hL₀] at h2
    exact RingHom.mem_fieldRange.1 (h2 hx)
  have hdir := (Desingularization.SemistableReduction.LevelSubrings.formsDirected.{u} kk g A.K).1
  obtain ⟨L₁, h⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForAllLargeForms.and hdir (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForAllLargeForms.and hdir (hF A hne) (hU A hne)) hlev
  refine ⟨L₁, fun L hL hD => ?_⟩
  obtain ⟨⟨hFL, hUL⟩, hK⟩ := h L hL
  obtain ⟨D, M, hV, hlift, hM⟩ := hFL hD
  have hdom : ∀ R : Subalgebra g.vE.integer A.K, Desingularization.LogRegularModels.Dominates (L.comapSubalgebra R) (L.comapSubalgebra R) := fun R => ⟨le_rfl, subset_rfl⟩
  let c : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain D.F D.F.X :=
    { tor := D.t, isTor := D.isTor, M := M
      πst := fun m hm => (hM m hm).2.1
      rad := fun m hm => (hM m hm).2.2.1
      commT := by
        intro m hm S hS h1 q hq
        obtain ⟨R, hR, -, -, rfl⟩ := hV S hS (Or.inr h1)
        obtain ⟨m₀, hm₀, hl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_mem_rel_of_forall₂ hlift m hm
        obtain ⟨q₀, hq₀, hd⟩ := (hl _ hS R hR (hdom R)).1 q hq
        exact hC kk g A.K L K₀ R _ _ _ _ hK D.tor hd (hcT m₀ hm₀ R hR q₀ hq₀)
      comm := by
        refine Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.pairwise_of_forall₂ hlift hcc fun m₀ m₁ m m' hl hl' hP S hS h1 p hp q hq => ?_
        obtain ⟨R, hR, -, -, rfl⟩ := hV S hS (Or.inr h1)
        obtain ⟨p₀, hp₀, hdp⟩ := (hl _ hS R hR (hdom R)).1 p hp
        obtain ⟨q₀, hq₀, hdq⟩ := (hl' _ hS R hR (hdom R)).1 q hq
        exact hC kk g A.K L K₀ R _ _ _ _ hK hdp hdq (hP R hR p₀ hp₀ q₀ hq₀)
      vt := fun m hm => (hM m hm).2.2.2 }
  have pp : Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.IsPrincipalUniformizer D.F := fun R _ => ⟨L.formUniformizer, by rw [D.hπ]; rfl⟩
  exact ⟨D, c, pp, rfl, ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.expand_formUniformizer_eq_C D.tor, fun m hm i => (hM m hm).1 i⟩, hUL D M hV hlift, hlift⟩
end

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
