import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.Representatives
open scoped NNReal Topology
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.QuotientPointTruncation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : ExtensionKind}

lemma phi_le (Y : ChartDatum p η t j hj κ) (h : Y.S.M) (I : Fin n →₀ ℕ) :
    ‖coeff I (Y.S.Φ h)‖ ≤ ‖η h‖ := Y.S.vc.contr h I

lemma phi_isBounded (Y : ChartDatum p η t j hj κ) (h : Y.S.M) : IsBounded (Y.S.Φ h) := ⟨_, phi_le Y h⟩

noncomputable def quotientPoint (Y : ChartDatum p η t j hj κ) {b : Fin n → P} (hb : ∀ m, ‖b m‖ < 1) : Y.S.M →+* P :=
  haveI := completeSpace_of_inverseLimit Y
  { toFun := fun h => evalAt b (Y.S.Φ h)
    map_one' := by simp only [map_one]; exact eval_one b
    map_mul' := fun x y => by
      simp only [map_mul]; exact eval_mul hb (phi_isBounded Y x) (phi_isBounded Y y)
    map_zero' := by simp only [map_zero]; exact eval_zero b
    map_add' := fun x y => by
      simp only [map_add]; exact eval_add hb (phi_isBounded Y x) (phi_isBounded Y y) }

lemma quotientPoint_apply (Y : ChartDatum p η t j hj κ) {b : Fin n → P} (hb : ∀ m, ‖b m‖ < 1) (h : Y.S.M) :
    quotientPoint Y hb h = evalAt b (Y.S.Φ h) := rfl

lemma fiber_isBounded (Y : ChartDatum p η t j hj κ) {a : Fin j → P} (ha : ∀ m, ‖a m‖ < 1) (h : Y.S.M) :
    IsBounded (fiberAt hj a (Y.S.Φ h)) := by
  refine ⟨‖η h‖, fun I => ?_⟩
  exact Desingularization.SemistableReduction.RegularModels.AnalyticFrame.WeierstrassAffine.norm_eval_le (fun m => (ha m).le) (norm_nonneg _) fun J => phi_le Y h _

lemma norm_sum_quotientPoint_le (Y : ChartDatum p η t j hj κ) {a : Fin j → P} (ha : ∀ m, ‖a m‖ < 1) {r : ℕ}
    (c : Fin r → P) (h : Fin r → Y.S.M) :
    ‖∑ s, c s * evalAt (Function.extend (Fin.castLE hj) a 0) (Y.S.Φ (h s))‖ ≤ blockBound Y.S hj a c h := by
  unfold blockBound
  have hB : IsBounded (∑ s, c s • fiberAt hj a (Y.S.Φ (h s))) :=
    hasBoundedCoeffs_sum _ _ fun s _ => hasBoundedCoeffs_smul _ (fiber_isBounded Y ha (h s))
  refine le_trans (le_of_eq ?_) (norm_coeff_le_supNorm hB 0)
  congr 1
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, eval_extendByZero, smul_eq_mul]
  rfl

theorem point_of_block (Y : ChartDatum p η t j hj κ) {a : Fin j → P} (hs : IsInSameBlock Y.S hj 0 a) :
    ∃ z : Fin (n - j) → P, (∀ l, ‖z l‖ ≤ 1) ∧
      ∀ h, evalAt z (Y.Hj.ex h) = evalAt (Function.extend (Fin.castLE hj) a 0) (Y.S.Φ h) := by
  have ha : ∀ m, ‖a m‖ < 1 := hs.1.2.1
  have hb := extendByZero_of_lt hj ha
  obtain ⟨z, hz, hQ⟩ := hull_point Y (quotientPoint Y hb) fun r c h => by
    simp only [quotientPoint_apply]
    exact (norm_sum_quotientPoint_le Y ha c h).trans (le_of_eq (by rw [← hs.2 r c h, block_zero_eq]))
  exact ⟨z, hz, fun h => (hQ h).symm⟩

theorem near_point (Y : ChartDatum p η t j hj κ) {b : Fin n → P} (hb : ∀ m, ‖b m‖ < 1) :
    IsNear (fun h : Y.S.M => η h) (fun h => evalAt b (Y.S.Φ h)) := by
  have := completeSpace_of_inverseLimit Y
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_radius hb
  refine ⟨ρ, hρ1, fun h => ?_⟩
  have := Desingularization.SemistableReduction.RegularModels.AnalyticFrame.LambdaSeries.norm_eval_sub_const_le hρ0 hρ1 hρ (norm_nonneg _) (phi_le Y h)
  rw [Y.S.vc.const] at this
  exact this

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.QuotientPointTruncation
