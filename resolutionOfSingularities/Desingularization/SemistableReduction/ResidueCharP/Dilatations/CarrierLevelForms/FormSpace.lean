import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ResidueFieldLift
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormsOverSubfield
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
open scoped BigOperators NNReal

namespace Desingularization.SemistableReduction.LevelIdeals
universe u

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem eventually_mem_fieldRange (hd : FieldFormsDirected.{u}) {K : Type u} [Field K] [Algebra g.Eb K] (hn : Nonempty (FunctionFieldForm g K)) (x : K) :
    EventuallyLarge fun L : FunctionFieldForm g K => x ∈ L.incl.fieldRange := by
  obtain ⟨L', -, y, hy⟩ := (hd kk g K).2.1 hn.some x
  exact ⟨L', fun L hL => hL.2 (RingHom.mem_fieldRange.2 ⟨y, hy⟩)⟩

theorem eventually_mem_subfield (hd : FieldFormsDirected.{u}) {K : Type u} [Field K] [Algebra g.Eb K] (hn : Nonempty (FunctionFieldForm g K)) (c : g.Eb) :
    EventuallyLarge fun L : FunctionFieldForm g K => c ∈ L.E := by
  obtain ⟨L', -, hc⟩ := (hd kk g K).2.2 hn.some c
  exact ⟨L', fun L hL => hL.1 hc⟩

theorem eventually_ge {K : Type u} [Field K] [Algebra g.Eb K] (L₀ : FunctionFieldForm g K) : EventuallyLarge fun L : FunctionFieldForm g K => L₀ ≤ L :=
  ⟨L₀, fun _ h => h⟩

theorem eventuallyLarge_mono {K : Type u} [Field K] [Algebra g.Eb K] {P Q : FunctionFieldForm g K → Prop} (h : EventuallyLarge P)
    (hPQ : ∀ L, P L → Q L) : EventuallyLarge Q := by
  obtain ⟨L₀, h₀⟩ := h
  exact ⟨L₀, fun L hL => hPQ L (h₀ L hL)⟩

theorem formSpace_spec (h4 : FormOfLocalizationEqOverSubfield.{u}) (hl : ExistsPrimeLyingOverOverSubfield.{u}) {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]
    (L : FunctionFieldFormOver g B K)
    {O : Subalgebra g.vE.integer K} (hO : IsChartDefinedOverForm L O) : L.formSpace (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec O) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (L.restrictSubalgebra O) := by
  ext S
  constructor
  · rintro ⟨R, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p.comap (L.restrictSubalgebraHom O), Ideal.comap_isPrime _ _, h4 kk g B K L O p hp hO⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨p, hp, rfl⟩ := hl kk g B K L O hO q hq
    exact ⟨_, ⟨p, hp, rfl⟩, h4 kk g B K L O p hp hO⟩

theorem formSpace_biUnion {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K] (L : FunctionFieldFormOver g B K)
    (s : Set (Subalgebra g.vE.integer K)) (F : Subalgebra g.vE.integer K → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) :
    L.formSpace (⋃ O ∈ s, F O) = ⋃ O ∈ s, L.formSpace (F O) := by
  unfold FunctionFieldFormOver.formSpace
  rw [Set.image_iUnion₂]

theorem spread_space_eq_formSpace {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldFormOver g B K}
    {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K}
    (s : FormModel L X) : s.𝒳 = L.formSpace X := by
  ext S
  constructor
  · intro hS
    obtain ⟨R, hR, rfl⟩ := s.loc S hS
    exact ⟨R, hR, rfl⟩
  · rintro ⟨R, hR, rfl⟩
    exact s.sub R hR

end

end Desingularization.SemistableReduction.LevelIdeals
