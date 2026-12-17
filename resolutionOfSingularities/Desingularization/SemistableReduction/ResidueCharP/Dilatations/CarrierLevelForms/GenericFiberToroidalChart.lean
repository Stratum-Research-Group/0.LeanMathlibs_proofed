import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.EtaleToroidalChartLift
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.IntegrallyClosedMonoidAlgebra
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.PolytopeMonoidLift
noncomputable section
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.EtaleLogChart Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.ScaledExponents
universe u

namespace BlowupCharts.HorizontalMonomials
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]

theorem zpow_mem_of_inv_mem {A : Subalgebra vk.integer K} {x : K} (h1 : x ∈ A) (h2 : x⁻¹ ∈ A) (n : ℤ) : x ^ n ∈ A := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast]; exact A.pow_mem h1 m
  · rw [zpow_neg, zpow_natCast, ← inv_pow]; exact A.pow_mem h2 m

theorem laurentMonomial_mem {A : Subalgebra vk.integer K} {r : ℕ} {e : Fin r → Kˣ} (h1 : ∀ i, (e i : K) ∈ A) (h2 : ∀ i, (e i : K)⁻¹ ∈ A) (a : Fin r → ℤ) :
    laurentMonomial e a ∈ A := by
  simp only [laurentMonomial, Units.coe_prod, Units.val_zpow_eq_zpow_val]
  exact Subalgebra.prod_mem _ fun i _ => zpow_mem_of_inv_mem (h1 i) (h2 i) _

theorem monomialTerm_fin_zero (q : k × (Fin 0 → ℤ)) : monomialTerm (Fin.elim0 : Fin 0 → Kˣ) q = algebraMap k K q.1 := by simp [monomialTerm]

theorem logMonomialsLinearIndependent_append_units {r s : ℕ} {Q : Set (k × (Fin r → ℤ))} {Q' : Set (k × (Fin 0 → ℤ))} {e : Fin r → Kˣ} {z : Fin s → K}
    (h : LogMonomialsLinearIndependent (k := k) e Q z (Fin.elim0 : Fin 0 → K)) :
    LogMonomialsLinearIndependent (k := k) (Fin.elim0 : Fin 0 → Kˣ) Q' (Fin.append (fun i => (e i : K)) z) (Fin.elim0 : Fin 0 → K) := by
  have hai := algebraicIndependent_of_logMonomialsLinearIndependent h
  let f : Fin 0 ⊕ Fin (r + s) ⊕ Fin 0 → Fin r ⊕ Fin s ⊕ Fin 0 :=
    Sum.elim (fun i => i.elim0) (Sum.elim (fun i => Sum.map id Sum.inl (finSumFinEquiv.symm i)) (fun i => i.elim0))
  have hf : Function.Injective f := by
    rintro (a | a | a) (b | b | b) hab
    all_goals first | exact a.elim0 | exact b.elim0 | skip
    have h1 : Sum.map id (Sum.inl : Fin s → Fin s ⊕ Fin 0) (finSumFinEquiv.symm a) = Sum.map id Sum.inl (finSumFinEquiv.symm b) := hab
    have h2 := (Sum.map_injective.2 ⟨Function.injective_id, Sum.inl_injective⟩) h1
    rw [finSumFinEquiv.symm.injective h2]
  have h3 := hai.comp f hf
  refine logMonomialsLinearIndependent_of_algebraicIndependent _ _ _ _ ?_
  convert h3 using 1
  funext i
  rcases i with i | i | i
  · exact i.elim0
  · refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simp [f]
    · simp [f]
  · exact i.elim0
end BlowupCharts.HorizontalMonomials

end Desingularization.SemistableReduction.LevelIdeals
