import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.OpenMoveExpansion
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

namespace TorusParameterExpansion

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves (exists_isPowerSeriesEval)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusParameterExpansion.v_mul_sub_one_le {x y : O} {ρ : NNReal} (hx : Vp.v (x - 1) ≤ ρ) (hy : Vp.v (y - 1) ≤ ρ) :
    Vp.v (x * y - 1) ≤ ρ := by
  have e : x * y - 1 = (x - 1) * (y - 1) + ((x - 1) + (y - 1)) := by ring
  rw [e]
  refine le_trans (Vp.v.map_add _ _) (max_le ?_ (le_trans (Vp.v.map_add _ _) (max_le hx hy)))
  rw [map_mul]
  exact le_trans (mul_le_of_le_one_right zero_le (Vp.le_one _)) hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusParameterExpansion.v_pow_sub_one_le {x : O} {ρ : NNReal} (hx : Vp.v (x - 1) ≤ ρ) (n : ℕ) : Vp.v (x ^ n - 1) ≤ ρ := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact v_mul_sub_one_le ih hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusParameterExpansion.v_prod_one_add_pow_sub_one_le {N : ℕ} (par : Fin N → O) (n : Fin N → ℕ) {ρ : NNReal} (h : ∀ i, Vp.v (par i) ≤ ρ) :
    Vp.v (∏ i, (1 + par i) ^ n i - 1) ≤ ρ := by
  refine Finset.prod_induction _ (fun x => Vp.v (x - 1) ≤ ρ) (fun a b ha hb => v_mul_sub_one_le ha hb)
    (by simp) (fun i _ => v_pow_sub_one_le ?_ _)
  rw [add_sub_cancel_left]; exact h i

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusParameterExpansion.v_sub_le_of_mul_eq_mul {g e Um Up : O} {ρ : NNReal} (h : g * Um = e * Up) (hm : Vp.v (Um - 1) ≤ ρ)
    (hp : Vp.v (Up - 1) ≤ ρ) (hm1 : Vp.v Um = 1) : Vp.v (g - e) ≤ ρ := by
  have e1 : (g - e) * Um = e * ((Up - 1) - (Um - 1)) := by linear_combination h
  have h2 := congrArg Vp.v e1
  rw [map_mul, map_mul, hm1, mul_one] at h2
  rw [h2]
  refine le_trans (mul_le_of_le_one_left zero_le (Vp.le_one _)) ?_
  exact le_trans (Vp.v.map_sub _ _) (max_le hp hm)

section
variable {r J : ℕ}

open Classical in
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusParameterExpansion.torusParameter (s : Fin r → Fin J) (u : Fin r → O) (k : Fin J) : O :=
  if hk : ∃ a, s a = k then u hk.choose - 1 else 0

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusParameterExpansion.torusParameter_apply_of_injective {s : Fin r → Fin J} (hs : Function.Injective s) (u : Fin r → O) (a : Fin r) :
    torusParameter s u (s a) = u a - 1 := by
  have hk : ∃ b, s b = s a := ⟨a, rfl⟩
  rw [torusParameter, dif_pos hk, hs hk.choose_spec]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusParameterExpansion.v_torusParameter_le (s : Fin r → Fin J) (u : Fin r → O) {ρ : NNReal} (hu : ∀ a, Vp.v (u a - 1) ≤ ρ) (k : Fin J) :
    Vp.v (torusParameter s u k) ≤ ρ := by
  unfold torusParameter
  split_ifs with hk
  · exact hu _
  · rw [map_zero]; exact zero_le

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusParameterExpansion.v_torusParameter_lt_one (s : Fin r → Fin J) (u : Fin r → O) (hu : ∀ a, Vp.v (u a - 1) < 1) (k : Fin J) :
    Vp.v (torusParameter s u k) < 1 := by
  unfold torusParameter
  split_ifs with hk
  · exact hu _
  · rw [map_zero]; exact zero_lt_one

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusParameterExpansion.prod_one_add_torusParameter_pow_weight {s : Fin r → Fin J} (hs : Function.Injective s) (u : Fin r → O) (w : Fin J → ℤ) (a0 : Fin r)
    (hw : ∀ a, w (s a) = if a = a0 then 1 else 0) {N : ℕ} (h : N = J) :
    ∏ i : Fin N, (1 + torusParameter s u (Fin.cast h i)) ^ (-w (Fin.cast h i)).toNat = 1 ∧
    ∏ i : Fin N, (1 + torusParameter s u (Fin.cast h i)) ^ (w (Fin.cast h i)).toNat = u a0 := by
  have hneg : ∀ k, (1 + torusParameter s u k) ^ (-w k).toNat = 1 := by
    intro k
    unfold torusParameter
    split_ifs with hk
    · obtain ⟨a, ha⟩ := hk
      rw [show w k = w (s a) by rw [ha], hw a]
      split_ifs <;> simp
    · simp
  refine ⟨Finset.prod_eq_one fun i _ => hneg _, ?_⟩
  rw [Finset.prod_eq_single (Fin.cast h.symm (s a0))]
  · simp only [Fin.cast_cast, Fin.cast_eq_self]
    rw [torusParameter_apply_of_injective hs, hw a0, if_pos rfl]; simp
  · intro i _ hi
    unfold torusParameter
    split_ifs with hk
    · obtain ⟨a, ha⟩ := hk
      have hne : a ≠ a0 := by
        intro hae; apply hi; ext; rw [Fin.val_cast, ← hae, ha, Fin.val_cast]
      rw [show w (Fin.cast h i) = w (s a) by rw [ha], hw a, if_neg hne]; simp
    · simp
  · intro h'; exact absurd (Finset.mem_univ _) h'

end

end TorusParameterExpansion

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
