import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.EvaluationHom
open scoped NNReal Cardinal
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CompositionOperator
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

lemma lift_X {P : Type u} [NormedField P] {n j : ℕ} (hj : j ≤ n) (m : Fin j) :
    chartLift hj (X m : series j P) = X (Fin.castLE hj m) := by
  unfold chartLift; rw [subst_X (hasSubst_embed hj)]

lemma lift_add {P : Type u} [NormedField P] {n j : ℕ} (hj : j ≤ n) (f g : series j P) :
    chartLift hj (f + g) = chartLift hj f + chartLift hj g := by
  rw [← liftHom_apply, ← liftHom_apply, ← liftHom_apply, map_add]

lemma lift_sub {P : Type u} [NormedField P] {n j : ℕ} (hj : j ≤ n) (f g : series j P) :
    chartLift hj (f - g) = chartLift hj f - chartLift hj g := by
  rw [← liftHom_apply, ← liftHom_apply, ← liftHom_apply, map_sub]

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : ChartDatum p η t j hj .top)

structure TaylorData : Prop where
  hasTaylorExpansion : ∀ (h : Y.S.M) (x : Y.KKj), (x : P) = η h → Y.tayj x = Y.S.Φ h
  memK : ∀ h : Y.S.M, η h ∈ Y.KKj
  only : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → SupportedIn {m : Fin n | (m : ℕ) < j} (Y.tayj x)

lemma hasBoundedCoeffs_taylor (x : Y.KKj) : IsBounded (Y.tayj x) := ⟨‖x‖, Y.tayj_le x⟩

def order {f : series n Y.P₀} (hf : IsBounded f) : Y.O := ⟨f, (Y.O_eq f).2 hf⟩

lemma unitVector_eq_basisVector (m : Fin j) : (Y.uj m : P) = Y.εj (Fin.castLE hj m) := by
  rw [Y.uj_eq m (order Y (SeriesComposition.hasBoundedCoeffs_X (Fin.castLE hj m))) rfl,
    Y.εj_eq _ (order Y (SeriesComposition.hasBoundedCoeffs_X (Fin.castLE hj m))) rfl]

variable [CompleteSpace P]

noncomputable def comparisonMap (a : Fin j → P) (ha : IsInDomain a) : Y.KKj →+* P :=
  evalHom Y.tayj (hasBoundedCoeffs_taylor Y) (basePoint hj a) fun i => by
    unfold basePoint; split_ifs
    · exact ha _
    · simp

lemma approximationMap_apply (a : Fin j → P) (ha : IsInDomain a) (x : Y.KKj) :
    comparisonMap Y a ha x = evalAt (basePoint hj a) (Y.tayj x) := rfl

lemma approximationMap_of_near {a : Fin j → P} (ha : IsInDomain a) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (haρ : ∀ m, ‖a m‖ ≤ ρ) (x : Y.KKj) : ‖comparisonMap Y a ha x - x‖ ≤ ρ * ‖x‖ := by
  rw [approximationMap_apply]
  have := norm_evalAt_sub_const_le hρ0 hρ1 (norm_point_le hj hρ0 haρ) (norm_nonneg x) (Y.tayj_le x)
  rwa [Y.tayj_c] at this

lemma approximationMap_unitVector (a : Fin j → P) (ha : IsInDomain a) (m : Fin j) (hm : (Y.uj m : P) ∈ Y.KKj) :
    comparisonMap Y a ha ⟨Y.uj m, hm⟩ = Y.uj m + a m := by
  have e : (⟨Y.uj m, hm⟩ : Y.KKj) = Y.εj (Fin.castLE hj m) := Subtype.ext (unitVector_eq_basisVector Y m)
  have hA : ∀ i, ‖basePoint hj a i‖ < 1 := fun i => by
    unfold basePoint; split_ifs
    · exact ha _
    · simp
  rw [approximationMap_apply, e, Y.tayj_ε, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.eval_add hA (SeriesComposition.hasBoundedCoeffs_C _) (SeriesComposition.hasBoundedCoeffs_X _), Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.eval_C,
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.eval_X, point_castLE, ← unitVector_eq_basisVector]

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CompositionOperator
