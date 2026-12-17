import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ArtinReesIdeals
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.Dilatation

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

def PhiEqTopOfJZeroEqTop [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) : Prop :=
  ∀ (X : DilatationContext g) (D : MonomialData X.L), D.IsAdmissible X.ξ → X.Hypotheses D.monomialList → ∀ s d : ℕ, 1 ≤ s → ∀ R ∈ X.Y, R ≤ X.ξ → (1 : X.L.FormField) ∈ X.baseIdeal s d R → (1 : X.L.FormField) ∈ X.φ R

def HIdealEqSpanUnitMultipleOfPhiEqTop (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (G Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (ξ : Subalgebra L.valuation.integer L.FormField)
    (φ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField), VerticalSetting A L 𝔰 G Y ξ φ → ∀ x ∈ monomialsAtPoint L ξ, ∀ R ∈ Y, R ≤ ξ → (1 : L.FormField) ∈ φ R →
      ∃ m, monomialMultipleIdeal L ξ x R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {m} ∧ IsUnitIn ξ (m / x)

theorem memMulIdealOfJZeroEqTop_of_phiEqTop [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) (hC : PhiEqTopOfJZeroEqTop g) (hH : HIdealEqSpanUnitMultipleOfPhiEqTop g) : MemMulIdealOfJZeroEqTop g := by
  intro X D hD hX s d hs x hx R hR hRξ h1 f hf hfx
  obtain ⟨m, hm, hmu⟩ := hH X.A X.L X.𝔰 X.G X.Y X.ξ X.φ hX.set x (hD.monomialList_subset_monomialsAtPoint x hx) R hR hRξ (hC X D hD hX s d hs R hR hRξ h1)
  have hmm : m ∈ monomialMultipleIdeal X.L X.ξ x R := by rw [hm]; exact subset_span rfl
  have hf' := hf
  rw [hm] at hf'
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hf'
  rw [Subalgebra.smul_def, smul_eq_mul] at hfx ⊢
  have hr : (r : X.L.FormField) ∈ nonunitsIn X.ξ := by
    have e : (r : X.L.FormField) = (r : X.L.FormField) * m / x * (m / x)⁻¹ := by
      have := hmu.2.1
      have hx0 : x ≠ 0 := (hD.monomialList_subset_monomialsAtPoint x hx).2.1
      have hm0 : m ≠ 0 := fun h0 => hmu.2.1 (by rw [h0, zero_div])
      field_simp
    rw [e, mul_comm]
    exact mul_mem_nonunitsIn hX.isLocalSubalgebra_centerAlgebra hmu.2.2 hfx
  exact subset_span ⟨r, ⟨r.2, fun _ => hr⟩, m, hmm, rfl⟩

end Desingularization.SemistableReduction.LevelIdeals.Dilatation
