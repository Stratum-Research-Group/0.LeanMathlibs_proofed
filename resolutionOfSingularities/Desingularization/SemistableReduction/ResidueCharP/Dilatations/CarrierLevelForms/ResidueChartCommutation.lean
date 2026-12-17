import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.BaseChangePoint
import Desingularization.SemistableReduction.FunctionFieldModels.CenterOfTrivialGrading
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem exists_mem_of_forall₂_of_mem_right {α β : Type*} {r : α → β → Prop} {l₁ : List α} {l₂ : List β} (h : List.Forall₂ r l₁ l₂) :
    ∀ b ∈ l₂, ∃ a ∈ l₁, r a b := by
  induction h with
  | nil => intro b hb; cases hb
  | cons hab _ ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨a, ha, hr⟩ := ih x hx
      exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩

theorem pairwise_of_forall₂ {α β : Type*} {r : α → β → Prop} {P : α → α → Prop} {Q : β → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ r l₁ l₂) : l₁.Pairwise P → (∀ a ∈ l₁, ∀ b ∈ l₁, ∀ a' b', r a a' → r b b' → P a b → Q a' b') → l₂.Pairwise Q := by
  induction h with
  | nil => intro _ _; exact List.Pairwise.nil
  | @cons a b l₁ l₂ hab h ih =>
    intro hP hPQ
    rw [List.pairwise_cons] at hP ⊢
    refine ⟨fun b' hb' => ?_, ih hP.2 fun x hx y hy => hPQ x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)⟩
    obtain ⟨a', ha', hr⟩ := exists_mem_of_forall₂_of_mem_right h b' hb'
    exact hPQ a (List.mem_cons_self ..) a' (List.mem_cons_of_mem _ ha') b b' hab hr (hP.1 a' ha')

theorem surjective_of_isResidueMapExtension {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K} {ξ : Subalgebra L.valuation.integer L.FormField} {K' : Type u} [Field K'] [Algebra kk K']
    {ρ : ξ →+* K'} {ρo : L.baseChangePoint ξ →+* K'} (hρ : Function.Surjective ρ) (h : IsResidueMapExtension L ξ ρ ρo) : Function.Surjective ρo := by
  intro y
  obtain ⟨f, rfl⟩ := hρ y
  exact ⟨⟨L.incl (f : L.FormField), baseChangeSubalgebra_le_baseChangePoint L ξ (inclusion_mem_baseChangeSubalgebra L ξ f)⟩, h.ext f _⟩

theorem commutes_of_commuteUpToSubstitution_of_induces {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K} {ξ : Subalgebra L.valuation.integer L.FormField} {K' : Type u} [Field K'] [Algebra kk K']
    {ρ : ξ →+* K'} {ρo : L.baseChangePoint ξ →+* K'} (hρ : IsResidueMap L ξ ρ) (hU : IsResidueMapExtension L ξ ρ ρo) {R₀ : Subalgebra g.vE.integer K} {R' : Subalgebra kk K'}
    (h0 : R₀ ≤ L.baseChangePoint ξ) (h1 : ∀ f : L.baseChangePoint ξ, (f : K) ∈ R₀ → ρo f ∈ R')
    {p q : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE K} {p' q' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk K'} (hp : InducesReducedPresentation ρ p p') (hq : InducesReducedPresentation ρ q q')
    (hc : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.CommuteUpToSubstitution R₀ p q) : Desingularization.SemistableReduction.BallPresentations.Commutes R' p' q' :=
  IsInducedPresentation.commutes (ι := (L.baseChangePoint ξ).val.toRingHom) (fun _ _ e => Subtype.ext e) (surjective_of_isResidueMapExtension hρ.surj hU) (R := R₀) (R' := R')
    (fun x hx => ⟨⟨x, h0 hx⟩, rfl⟩) (fun c hc => h1 c hc) (isInducedPresentation_baseChangePoint hU hp) (isInducedPresentation_baseChangePoint hU hq) hc

theorem commutes_of_residueCharts [Desingularization.PerfectBaseField kk] (hO : ExistsResidueMapAndCenter g) (hRC : ResidueChartSpec g) : ResidueMovesCommute g := by
  intro A L 𝔰 G Y ξ φ K' _ _ ρ F' tor' M' h hρ _ hti hM'
  obtain ⟨ρo, hU, hpt⟩ := hO A L 𝔰 G Y ξ φ K' ρ h hρ
  have huniq := (hRC A L 𝔰 G Y ξ φ K' ρ h hρ).1
  refine ⟨?_, ?_⟩
  · intro m' hm' R' hR' q' hq'
    obtain ⟨m, hm, hr⟩ := exists_mem_of_forall₂_of_mem_right hM' m' hm'
    obtain ⟨R, i, hb, hle, hi⟩ := hr.up R' hR' q' hq'
    obtain ⟨R₀, hR₀X, h0, h1, -, hsp⟩ := hpt R' R hb
    have hc := A.c.commT m hm R₀ hR₀X (m.p i) ⟨i, rfl, R₀, hsp m hm i hle, le_rfl, fun _ h => h⟩
    exact commutes_of_commuteUpToSubstitution_of_induces hρ hU h0 h1 hti hi hc
  · refine pairwise_of_forall₂ hM' A.c.comm ?_
    intro m₁ hm₁ m₂ hm₂ m₁' m₂' hr₁ hr₂ hc R' hR' p' hp' q' hq'
    obtain ⟨R₁, i₁, hb₁, hle₁, hi₁⟩ := hr₁.up R' hR' p' hp'
    obtain ⟨R₂, i₂, hb₂, hle₂, hi₂⟩ := hr₂.up R' hR' q' hq'
    have e := huniq R' R₁ R₂ (Desingularization.SemistableReduction.SchemeModels.ValuationCenters.isLocalSubalgebra_of_mem F'.var hR') hb₁ hb₂
    subst e
    obtain ⟨R₀, hR₀X, h0, h1, -, hsp⟩ := hpt R' R₁ hb₁
    have hc' := hc R₀ hR₀X (m₁.p i₁) ⟨i₁, rfl, R₀, hsp m₁ hm₁ i₁ hle₁, le_rfl, fun _ h => h⟩
      (m₂.p i₂) ⟨i₂, rfl, R₀, hsp m₂ hm₂ i₂ hle₂, le_rfl, fun _ h => h⟩
    exact commutes_of_commuteUpToSubstitution_of_induces hρ hU h0 h1 hi₁ hi₂ hc'

end Desingularization.SemistableReduction.LevelIdeals
