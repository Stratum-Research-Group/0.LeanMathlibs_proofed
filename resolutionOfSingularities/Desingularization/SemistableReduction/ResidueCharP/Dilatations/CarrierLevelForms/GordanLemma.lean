import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.PolytopeMonoidLift
import Desingularization.SemistableReduction.LevelModels.PolytopeMonoid.GordanLemma
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids
universe u

namespace BlowupCharts.ScaledExponents

theorem prod_zpow_eq_zpow_sum {F ι : Type*} [Field F] (x : F) (hx : x ≠ 0) (s : Finset ι) (f : ι → ℤ) : ∏ i ∈ s, x ^ f i = x ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ hx, ih]

theorem exists_valuation_eq_uniformizer_zpow {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} (L : DiscreteSubfieldOver g B) (x : L.E) (hx : x ≠ 0) :
    ∃ n : ℤ, L.valuation x = L.valuation L.subfieldUniformizer ^ n := by
  rcases le_total (L.valuation x) 1 with h | h
  · obtain ⟨n, hn⟩ := exists_valuation_eq_uniformizer_pow (vk := L.valuation) x trivial hx h
    exact ⟨n, by rw [zpow_natCast]; exact hn⟩
  · have h' : L.valuation x⁻¹ ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h
    obtain ⟨n, hn⟩ := exists_valuation_eq_uniformizer_pow (vk := L.valuation) x⁻¹ trivial (inv_ne_zero hx) h'
    refine ⟨-n, ?_⟩
    rw [zpow_neg, zpow_natCast, ← inv_inv (L.valuation x), ← map_inv₀]
    exact congrArg _ hn

end BlowupCharts.ScaledExponents

end Desingularization.SemistableReduction.LevelIdeals
