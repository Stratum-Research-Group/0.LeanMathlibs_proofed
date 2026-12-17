import Desingularization.SemistableReduction.ResidueCharP.Dilatations.LevelModelConditions
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.VerticalDilatation
import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.SemistableReductionImplications
import Desingularization.SemistableReduction.LevelModels.StableIdeals.StableIdealDescentOfLocalization
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

def goodLocus (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (φs : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField :=
  {S ∈ L.formSpace A.variety | (1 : L.FormField) ∈ φs S}

def IsStratum (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (φs : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (ξ : Subalgebra L.valuation.integer L.FormField) : Prop :=
  ξ ∈ goodLocus A L φs ∧ IsInClosedFiber L ξ ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span ξ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ ∩ monomialsAtPoint L ξ)

structure LevelGoodLocusData (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (φs : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) : Prop where
  mod : DefinesLevelModel A L φs
  lg : ∀ S ∈ goodLocus A L φs, IsLogChartPoint L (goodLocus A L φs) S
  hor : ∀ S ∈ L.formSpace A.variety, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S L.uniformizerForm → S ∈ goodLocus A L φs
  good : ∀ R ∈ A.variety, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates A.F.π R ↔ L.restrictSubalgebra R ∈ goodLocus A L φs
  fin : {ξ | IsStratum A L φs ξ}.Finite
  carr : CarriersHaveLevelForms A L

def ExistsLevelGoodLocus (g : RankOneBase kk) : Prop :=
  ∀ A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE, ∃ (L : FunctionFieldForm g A.K) (φs : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField), IsAdmissibleLevel A L ∧ LevelGoodLocusData A L φs

structure GoodLocusModel (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (φs 𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) : Prop where
  mod : DefinesLevelModel A L 𝔰
  one : ∀ S ∈ goodLocus A L φs, (1 : L.FormField) ∈ 𝔰 S
  pr : ∀ S ∈ levelModel A L 𝔰, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsPrincipalAt (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback (L.formSpace A.variety) φs) S

def LogSmoothBelow (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (D : Set (Subalgebra L.valuation.integer L.FormField)) : Prop :=
  ∀ ξ ∈ D, ∀ S ∈ levelModel A L 𝔰, S ≤ ξ → IsLogChartPoint L (levelModel A L 𝔰) S

def NormalizedBlowupIsGoodLocusModel (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (φs : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField), IsAdmissibleLevel A L → LevelGoodLocusData A L φs → GoodLocusModel A L φs φs

def ExtendLogSmoothBelowStratum (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (φs : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField), IsAdmissibleLevel A L → LevelGoodLocusData A L φs →
    ∀ (D : Set (Subalgebra L.valuation.integer L.FormField)) (ξ : Subalgebra L.valuation.integer L.FormField) (𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField),
      (∀ ξ' ∈ D, IsStratum A L φs ξ') → (∀ ξ' ∈ D, ∀ ξ'', IsStratum A L φs ξ'' → ξ'' ≤ ξ' → ξ'' ∈ D) →
      IsStratum A L φs ξ → ξ ∉ D → (∀ ξ'', IsStratum A L φs ξ'' → ξ'' ≤ ξ → ξ'' ≠ ξ → ξ'' ∈ D) →
      GoodLocusModel A L φs 𝔰 → LogSmoothBelow A L 𝔰 D → ∃ 𝔰', GoodLocusModel A L φs 𝔰' ∧ LogSmoothBelow A L 𝔰' (insert ξ D)

theorem exists_gModel_logSmoothBelow_of_downClosed_strata (h0 : NormalizedBlowupIsGoodLocusModel g) (h3 : ExtendLogSmoothBelowStratum g) (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (φs : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField)
    (hL : IsAdmissibleLevel A L) (hG : LevelGoodLocusData A L φs) :
    ∀ (n : ℕ) (D : Finset (Subalgebra L.valuation.integer L.FormField)), D.card = n → (∀ ξ' ∈ D, IsStratum A L φs ξ') →
      (∀ ξ' ∈ D, ∀ ξ'', IsStratum A L φs ξ'' → ξ'' ≤ ξ' → ξ'' ∈ D) →
      ∃ 𝔰, GoodLocusModel A L φs 𝔰 ∧ LogSmoothBelow A L 𝔰 (D : Set (Subalgebra L.valuation.integer L.FormField)) := by
  classical
  intro n
  induction n with
  | zero =>
    intro D hc _ _
    rw [Finset.card_eq_zero] at hc
    subst hc
    exact ⟨φs, h0 A L φs hL hG, fun ξ hξ => absurd hξ (by simp)⟩
  | succ n ih =>
    intro D hc hst hdn
    have hne : D.Nonempty := by
      rw [← Finset.card_pos, hc]; exact Nat.succ_pos n
    obtain ⟨ξ, hξ⟩ := D.exists_maximal hne
    have hξD : ξ ∈ D := hξ.prop
    have hmax : ∀ ξ' ∈ D, ξ ≤ ξ' → ξ' = ξ := fun ξ' h' hle => le_antisymm (hξ.le_of_ge h' hle) hle
    have hdown : ∀ ξ' ∈ D.erase ξ, ∀ ξ'', IsStratum A L φs ξ'' → ξ'' ≤ ξ' → ξ'' ∈ D.erase ξ := by
      intro ξ' h' ξ'' hs'' hle
      refine Finset.mem_erase.2 ⟨?_, hdn ξ' (Finset.mem_of_mem_erase h') ξ'' hs'' hle⟩
      rintro rfl
      exact (Finset.mem_erase.1 h').1 (hmax ξ' (Finset.mem_of_mem_erase h') hle)
    obtain ⟨𝔰, hs, hlg⟩ := ih (D.erase ξ) (by rw [Finset.card_erase_of_mem hξD, hc]; rfl)
      (fun ξ' h' => hst ξ' (Finset.mem_of_mem_erase h')) hdown
    obtain ⟨𝔰', hs', hlg'⟩ := h3 A L φs hL hG (↑(D.erase ξ)) ξ 𝔰
      (fun ξ' h' => hst ξ' (Finset.mem_of_mem_erase (Finset.mem_coe.1 h')))
      (fun ξ' h' ξ'' hs'' hle => Finset.mem_coe.2 (hdown ξ' (Finset.mem_coe.1 h') ξ'' hs'' hle))
      (hst ξ hξD) (fun h => (Finset.mem_erase.1 (Finset.mem_coe.1 h)).1 rfl)
      (fun ξ'' hs'' hle hne' => Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne', hdn ξ hξD ξ'' hs'' hle⟩)) hs hlg
    refine ⟨𝔰', hs', ?_⟩
    have e : (insert ξ (↑(D.erase ξ) : Set (Subalgebra L.valuation.integer L.FormField))) = ↑D := by
      rw [← Finset.coe_insert, Finset.insert_erase hξD]
    rw [e] at hlg'
    exact hlg'

end Desingularization.SemistableReduction.LevelIdeals
