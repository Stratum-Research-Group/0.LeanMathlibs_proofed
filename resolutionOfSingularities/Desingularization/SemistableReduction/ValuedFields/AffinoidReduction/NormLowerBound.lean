import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.IntermediateFieldValuation
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.LayerInduction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : ChartPredatum p ι t j} {hj : j ≤ n} {w₀ : Fin j → series j P}
  {E : FieldExtensionData k P} {L : FieldTower S₀ hj w₀ E} {Y : TowerLayer L}

theorem norm_lower_bound [Fact p.Prime] [CharP k p] (hJ : Y.IdealHull) (Z : Y.BaseHull)
    (hv : ∀ s : ℝ, 0 < s → ∃ c ∈ L.K', ‖c‖ = s) {N r : ℕ} (h : Fin r → Y.S.M)
    (A : Fin N → Fin r → E.Q) (hA : ∀ b l, A b l ∈ L.Kj)
    (hON : ∀ y : Fin N → E.Q, (∀ b, y b ∈ L.Kj) → ∀ a,
      ‖y a‖ ≤ ‖∑ b, y b * ∑ l, A b l * L.η (h l)‖) :
    ∀ (d : Fin N → E.Q) a, ‖d a‖ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ b, d b • ∑ l, A b l • Z.H.ex ⟨(h l : K), trivial⟩) := by
  intro d a
  classical
  have hvV : ∀ b, (∑ l, A b l * L.η (h l)) ∈ Submodule.span L.Kj (Set.range fun l => L.η (h l)) :=
    fun b => sum_mem_span L.Kj (fun l => ⟨A b l, hA b l⟩) (fun l => L.η (h l)) _
      fun l => Submodule.subset_span ⟨l, rfl⟩
  obtain ⟨R, hNR, a', w, A', hw, hwA, hwv⟩ := norm_ge_of_isOrthonormal L.Kj L.Kj_sph (valuation_intermediateField L hv) (fun l => L.η (h l))
    (fun b => ∑ l, A b l * L.η (h l)) hON hvV
  have hcart := hJ.hull_isCartesian R (fun l => h (a' l)) (Matrix.of fun b l => A' b l) (fun y a => by
    have h1 := hw (fun b => (y b : E.Q)) (fun b => (y b).2) a
    simp only [hwA] at h1; exact h1)
  have h1 := hcart (fun i => if hi : (i : ℕ) < N then d ⟨i, hi⟩ else 0) (Fin.castLE hNR a)
  have hya : (if hi : ((Fin.castLE hNR a : Fin R) : ℕ) < N then d ⟨_, hi⟩ else 0) = d a := by simp
  rw [hya] at h1
  refine h1.trans ?_
  simp only [Matrix.of_apply]
  rw [sum_swap]
  refine (isBounded_transfer hJ Z _ (fun l => h (a' l))).trans (le_of_eq ?_)
  rw [← sum_swap, sum_extend_by_zero hNR]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  have hmem : (∑ l, A b l * L.η (h l)) ∈ L.KK :=
    L.KK.sum_mem fun l _ => L.KK.mul_mem (intermediateField_le_compositum (hA b l)) (Y.L_le _)
  rw [← isLinearMap_theta Z (fun l => (A' (Fin.castLE hNR b) l : E.Q)) (fun l => (A' _ l).2)
      (fun l => (h (a' l) : K)) ⟨_, hmem⟩ ((hwv b).symm.trans (hwA _)),
    isLinearMap_theta Z (A b) (hA b) (fun l => (h l : K)) ⟨_, hmem⟩ rfl]
end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.LayerInduction
