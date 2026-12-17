import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.SeriesExtension
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.TaylorExpansion
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.TaylorShift
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckMapConstruction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {H P : Type u} [NormedField H] [IsUltrametricDist H] [NormedField P]
  [IsUltrametricDist P] [CompleteSpace P] (ι : H →+* P) (hι : ∀ x, ‖ι x‖ = ‖x‖) {n : ℕ}
  (T : H →+* MvPowerSeries (Fin n) H) (hle : ∀ x I, ‖coeff I (T x)‖ ≤ ‖x‖)
include hι hle

lemma hasBoundedCoeffs_map (x : H) : IsBounded (map ι (T x)) :=
  ⟨‖x‖, fun I => by rw [coeff_map, hι]; exact hle x I⟩

lemma norm_automorphism_sub_le (hc : ∀ x, constantCoeff (T x) = x) {a : Fin n → P} {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (ha : ∀ i, ‖a i‖ ≤ ρ) (x : H) :
    ‖evalAt a (map ι (T x)) - ι x‖ ≤ ρ * ‖x‖ := by
  have ha' : ∀ i, ‖a i‖ < 1 := fun i => (ha i).trans_lt hρ1
  rw [← eval_C a (ι x), ← eval_sub ha' (hasBoundedCoeffs_map ι hι T hle x) (hasBoundedCoeffs_C _), eval_eq_tsum]
  refine norm_tsum_le_of_le (mul_nonneg hρ0 (norm_nonneg _)) fun K => ?_
  by_cases hK : K = 0
  · subst hK
    rw [map_sub, coeff_map, coeff_zero_eq_constantCoeff_apply, hc, coeff_C, if_pos rfl, sub_self,
      zero_mul, norm_zero]
    exact mul_nonneg hρ0 (norm_nonneg _)
  · rw [map_sub, coeff_map, coeff_C, if_neg hK, sub_zero, norm_mul, hι]
    have hm : ‖Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial a K‖ ≤ ρ := by
      refine (norm_monomial_le hρ0 ha K).trans ?_
      have hd : 1 ≤ K.degree := by
        by_contra h; push Not at h
        exact hK ((Finsupp.degree_eq_zero_iff K).1 (by omega))
      calc ρ ^ K.degree ≤ ρ ^ 1 := pow_le_pow_of_le_one hρ0 hρ1.le hd
        _ = ρ := pow_one ρ
    calc ‖coeff K (T x)‖ * ‖Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial a K‖ ≤ ‖x‖ * ρ :=
          mul_le_mul (hle x K) hm (norm_nonneg _) (norm_nonneg _)
      _ = ρ * ‖x‖ := mul_comm _ _

noncomputable def conjugateHom {a : Fin n → P} (ha : ∀ i, ‖a i‖ < 1) : H →+* P where
  toFun x := evalAt a (map ι (T x))
  map_one' := by rw [map_one, map_one, eval_one]
  map_mul' x y := by
    rw [map_mul, map_mul, eval_mul ha (hasBoundedCoeffs_map ι hι T hle x) (hasBoundedCoeffs_map ι hι T hle y)]
  map_zero' := by rw [map_zero, map_zero, eval_zero]
  map_add' x y := by
    rw [map_add, map_add, eval_add ha (hasBoundedCoeffs_map ι hι T hle x) (hasBoundedCoeffs_map ι hι T hle y)]

lemma automorphismHom_apply {a : Fin n → P} (ha : ∀ i, ‖a i‖ < 1) (x : H) :
    conjugateHom ι hι T hle ha x = evalAt a (map ι (T x)) := rfl

end

section
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K P : Type u} [Field K] [Algebra k K]
  [NormedField P] [IsUltrametricDist P] [Algebra k P] [CompleteSpace P] [CharP P p]
  {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} (Y : ChartDatum p η t j hj .top)

theorem taylor_series (hTaylorExpansion : HullDynamics.taylorExpansion.{u} p) (H : IntermediateField Y.KKj P)
    (hOrthogonalBasis : IsOrthogonalBasis p fun m => algebraMap Y.KKj H (Y.εj m)) :
    ∃ T : H →+* MvPowerSeries (Fin n) H, HullDynamics.IsTaylorSeries (fun m => algebraMap Y.KKj H (Y.εj m)) T ∧
      ∀ x : Y.KKj, map (H.val : H →+* P) (T (algebraMap Y.KKj H x)) = Y.tayj x := by
  obtain ⟨T, hT, -⟩ := hTaylorExpansion H (Fin n) _ hOrthogonalBasis
  refine ⟨T, hT, fun x => ?_⟩
  have key := taylor_unique (p := p) (E := Y.KKj) (R := P) Y.εj Y.opbKj.1 Y.tayj
    ((MvPowerSeries.map (H.val : H →+* P)).comp (T.comp (algebraMap Y.KKj H)))
    (fun x => by
      rw [Y.tayj_c, RingHom.comp_apply, RingHom.comp_apply, ← coeff_zero_eq_constantCoeff_apply,
        coeff_map, coeff_zero_eq_constantCoeff_apply, hT.const]
      rfl)
    (fun m => by
      rw [Y.tayj_ε, RingHom.comp_apply, RingHom.comp_apply, hT.gen m, map_add, map_C, map_X]
      rfl)
  exact (congrArg (fun φ => φ x) key).symm

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckMapConstruction
