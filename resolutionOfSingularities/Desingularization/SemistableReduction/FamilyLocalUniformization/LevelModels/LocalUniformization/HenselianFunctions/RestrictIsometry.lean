import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.HenselizationSubalgebraBasePoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {M : ℕ}

theorem isometry_mem_henselizationSubalgebra_of_productChartRing {C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K} {b : Fin M → Ω} {B' : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω} (H : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra.HenselizationSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) B')
    (σ : Ω ≃ₐ[k] Ω) (hσ : ∀ z, ‖σ z‖ = ‖z‖) (hR : ∀ f ∈ C.R, σ f ∈ H.S) (hb : ∀ i, σ (b i) ∈ H.S) :
    ∀ y ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing C b), σ y ∈ H.S := by
  intro y hy
  have hy' : y ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (range b)) := by
    rw [← Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra.localHenselization_centerSubalgebra]; exact hy
  have hB : C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (range b) ≤ H.S.comap ((σ : Ω →ₐ[k] Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))) :=
    sup_le (fun f hf => hR f hf) (Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hb i))
  have := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.isometry_mem_localHenselization_of_map_mem H σ hσ (fun f hf => hB hf) hy'
  rw [← H.coe] at this; exact this

theorem isCentredPoint_isometry_comp {S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω} {r : ℕ} {x : Fin r → Ω} {π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω} (h : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint S x π)
    (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint S ![] (((j : Ω →ₐ[k] Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))).comp π) := by
  refine ⟨fun f => ?_, fun i => Fin.elim0 i⟩
  have e : (((j : Ω →ₐ[k] Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))).comp π) f = j (π f) := rfl
  rw [e, hj]; exact h.1 f

theorem isCentredPoint_comp_of_norm_preserving {S T : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω} {Pt : T →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω} (hPt : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint T ![] Pt) (σ : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] T)
    (hσ : ∀ f : S, ‖((σ f : T) : Ω)‖ = ‖(f : Ω)‖) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint S ![] (Pt.comp σ) := by
  refine ⟨fun f => ?_, fun i => Fin.elim0 i⟩
  have h := hPt.1 (σ f)
  refine ⟨h.1, fun hf => h.2 ?_⟩
  rw [hσ]; exact hf

noncomputable def restrictIsometry (S T : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) (σ : Ω ≃ₐ[k] Ω) (h : ∀ y ∈ S, σ y ∈ T) : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] T :=
  (((σ : Ω →ₐ[k] Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))).comp S.val).codRestrict T (fun y => h y y.2)

theorem coe_restrictIsometry_apply (S T : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) (σ : Ω ≃ₐ[k] Ω) (h : ∀ y ∈ S, σ y ∈ T) (y : S) :
    ((Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.restrictIsometry S T σ h y : T) : Ω) = σ y := rfl

def embedTupleParts (N e : ℕ) : Fin (N + N) → Fin ((N + e) + (N + e)) :=
  Fin.append (fun i => Fin.castAdd (N + e) (Fin.castAdd e i)) (fun i => Fin.natAdd (N + e) (Fin.castAdd e i))

theorem embedTupleParts_injective (N e : ℕ) : Function.Injective (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.embedTupleParts N e) := by
  intro i j h
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.embedTupleParts, Fin.append_left, Fin.append_right, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at h ⊢ <;> omega

theorem isGaussTuple_restrictToBase_append_castAdd (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) {e : ℕ} (a' a'' : Fin (N + e) → Ω)
    (hG : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) Y.Q.fieldRange.val (Fin.append a' a'') 1) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y) (Fin.append (fun i => a' (Fin.castAdd e i)) (fun i => a'' (Fin.castAdd e i))) 1 := by
  have h := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.isGaussTuple_comp_of_injective hG (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.embedTupleParts_injective N e)
  have e1 : Fin.append a' a'' ∘ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.embedTupleParts N e = Fin.append (fun i => a' (Fin.castAdd e i)) (fun i => a'' (Fin.castAdd e i)) := by
    funext i
    induction i using Fin.addCases <;> simp only [Function.comp_apply, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.embedTupleParts, Fin.append_left, Fin.append_right]
  have e2 : (1 : Fin ((N + e) + (N + e)) → ℝ≥0) ∘ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.embedTupleParts N e = 1 := by funext i; simp
  rw [e1, e2] at h
  exact Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.isGaussTuple_of_forall_mem (φ := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y) (M := Y.Q.fieldRange) (fun x => ⟨_, rfl⟩) h

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw
