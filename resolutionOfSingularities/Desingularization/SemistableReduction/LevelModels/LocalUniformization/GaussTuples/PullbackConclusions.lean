import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PushedValuationInduction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.MonomialDenominatorsAffineModel
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AdjoinExtensionFlowFamily
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleRestriction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AppendedGaussTuples
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace PushedValuationInduction
namespace AppendSingleton
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem range_append_singleton_eq_insert (u : Ω) {m : ℕ} (b : Fin m → Ω) :
    Set.range (Fin.append ![u] b) = insert u (Set.range b) := by
  rw [ApproximableElements.range_append, Matrix.range_cons_empty, Set.singleton_union]

theorem append_singleton_pos {ru : ℝ≥0} (hru : 0 < ru) {m : ℕ} {r : Fin m → ℝ≥0} (hr : ∀ i, 0 < r i) :
    ∀ i, 0 < Fin.append ![ru] r i := by
  intro i
  induction i using Fin.addCases with
  | left j => simpa [Fin.append_left] using hru
  | right j => simpa [Fin.append_left, Fin.append_right] using hr j

end AppendSingleton

section
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem conclusionsExceptAxesOfPullback_of_stabilityProperties (hFamExt : FamiliesExtendToGaussExtensions k Ω) (hStab : StabilityProperties k Ω) : ConclusionsExceptAxesOfPullback k Ω := by
  intro _ _ _ hBig K₀ j T N a n St hS p nA ℓA X Y Z M A A₂ Ψ hGaussTuple hA₂ hA₂c hC₁A hC₁B R₀ hR₀ hxm hSu hSb hSΨ hJ hTor L hL hLeq
  subst hL
  set K := adjoinParams K₀ T with hKdef
  have hGa : IsGaussTuple (normValuation Ω) K.val a 1 := hS.2.2.2.2.2.2
  have hEssFiniteType : Algebra.EssFiniteType k K := X.C₁.essFiniteType
  have hGub : IsGaussTuple (normValuation Ω) (adjoinParams K a).val (Fin.append ![Y.u] Z.b) (Fin.append ![Y.ru] Z.r) :=
    MonomialElements.isGaussTuple_of_le le_sup_right hGaussTuple
  have hpos := AppendSingleton.append_singleton_pos Y.ru_pos (fun i => (Z.r_mem i).1)
  obtain ⟨hGL, hExt, -⟩ := (hFamExt hBig K N a hEssFiniteType hGa).1 _ _ _ hpos hGub
  have hGL' : IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b).val a 1 := by rw [hLeq]; exact hGL
  have hrng := AppendSingleton.range_append_singleton_eq_insert Y.u Z.b
  have hA₂R : A₂ ≤ R₀.R := le_sup_left.trans hR₀.1
  have hC₂R : X.C₂.R ≤ R₀.R := fun f hf =>
    StabilizingGaussExtensionCorankZero.localizationAtCenter_subset_ring R₀ hA₂R (by rw [← hA₂c]; exact hf)
  have hA₂C : A₂ ≤ X.C₂.R := fun f hf => by
    show f ∈ (X.C₂.R : Set Ω); rw [hA₂c]; exact StabilizingGaussExtensionCorankZero.subset_localizationAtCenter A₂ hf
  have hLE : X.C₁.IsRefinedBy X.C₂ := (X.h₂ true).le
  have hmono : ∀ x, X.C₂.IsMonomial x → R₀.IsMonomial x := fun x hx => ValuationChart.IsMonomial.of_ring_le hC₂R hxm hx
  have hden : ∀ B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω, X.C₁.HasMonomialDenominatorsOver B →
      R₀.HasMonomialDenominatorsOver (B ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range (Fin.append ![Y.u] Z.b))) := by
    intro B hB
    rw [hrng]
    exact hasMonomialDenominatorsOver_sup_trans X.C₂ R₀ hR₀ hA₂C (hB.trans_isRefinedBy hLE) hmono
      (hB.1.trans (hLE.ring_le.trans hC₂R))
  have hSS : ∀ g : Ω ≃ₐ[k] Ω, (∀ z, ‖g z‖ = ‖z‖) → (∀ i, g (a i) = a i) → IsStable R₀ a g → IsStableUnder R₀ a g :=
    fun g hg ha h => ((hStab _ R₀ N a g hGL' hg ha).1).1 h
  have hKh : ∀ f ∈ adjoinParams K a, f ∈ henselization (normValuation Ω) (adjoinParams K a) := fun f hf => LawPowerSeriesCoefficients.mem_henselization_of_mem hf
  refine ⟨hden A hC₁A, hSΨ, fun i => ?_, fun l B hB hBc => hden B (hC₁B l B hB hBc), ?_, ?_⟩
  · induction i using Fin.addCases with
    | left j => simpa [Fin.append_left] using hSu
    | right j => simpa [Fin.append_right] using hSb j
  · choose Φ' hΦ' using fun t => hExt (St.family t)
    refine ⟨fun t => CastChart.CastFamily.castField hLeq.symm (Φ' t), fun t => ⟨fun f hf => ?_, fun i => (hΦ' t).2.1 i, ?_, (hΦ' t).1⟩⟩
    · exact (hΦ' t).1 f (hKh f (le_sup_left (a := K) hf))
    · refine hSS _ (Φ' t).iso (Φ' t).map_param (hJ t _ (Φ' t).iso (fun f hf => (hΦ' t).1 f (hKh f hf)) ?_ fun i => ?_)
      · simpa [Fin.append_left] using (hΦ' t).2.1 (Fin.castAdd Z.m 0)
      · simpa [Fin.append_right] using (hΦ' t).2.1 (Fin.natAdd 1 i)
  · rintro Φ i ⟨l, hfix, hmv⟩
    refine hSS _ Φ.iso Φ.map_param (hTor _ ⟨Φ.iso, Φ.map_param, hfix, ?_⟩)
    intro y hy
    rw [← hrng] at hy
    obtain ⟨i', rfl⟩ := hy
    rw [hmv i']
    split_ifs
    · exact Or.inr ⟨l, rfl⟩
    · exact Or.inl rfl

end
end PushedValuationInduction
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
