import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.Hulls
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.LayerInduction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

open MvPowerSeries
section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : ChartPredatum p ι t j} {hj : j ≤ n} {w₀ : Fin j → series j P}
  {E : FieldExtensionData k P} {L : FieldTower S₀ hj w₀ E}

theorem eta_pow_mem_compositum (h : K) : L.η h ^ p ^ S₀.a ∈ L.KKj := by
  have hm := S₀.pow_mem h
  set f := S₀.Φ ⟨h ^ p ^ S₀.a, hm⟩
  have hb : IsBounded f := ⟨_, fun I => S₀.vc.contr ⟨h ^ p ^ S₀.a, hm⟩ I⟩
  have := L.ξ_L ⟨h ^ p ^ S₀.a, hm⟩ ⟨f, (L.O_eq f).2 hb⟩ rfl
  rw [← map_pow, ← this]
  exact L.O_le _

theorem pow_mem_compositum [ExpChar E.Q p] (x : E.Q) (hx : x ∈ L.K' ⊔ L.η.fieldRange.toSubfield) :
    x ^ p ^ S₀.a ∈ L.KKj := by
  have hle : L.K' ⊔ L.η.fieldRange.toSubfield ≤ L.KKj.comap (iterateFrobenius E.Q p S₀.a) := by
    refine sup_le (fun y hy => ?_) (fun y hy => ?_)
    · show y ^ p ^ S₀.a ∈ L.KKj
      refine L.Kj_le ?_
      rw [L.Kj_eq]
      exact (le_sup_left : L.K' ≤ _) (pow_mem hy _)
    · obtain ⟨h, rfl⟩ := hy
      exact eta_pow_mem_compositum h
  exact hle hx
end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.LayerInduction
