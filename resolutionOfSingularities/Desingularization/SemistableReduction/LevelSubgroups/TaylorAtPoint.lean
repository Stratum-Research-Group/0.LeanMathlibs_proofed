import Desingularization.SemistableReduction.LevelSubgroups.EvaluationRingHom
open scoped NNReal Cardinal
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.FiberAtZeroTaylorSeries
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

lemma extendVars_X {P : Type u} [NormedField P] {n j : ℕ} (hj : j ≤ n) (m : Fin j) :
    extendVars hj (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = X (Fin.castLE hj m) := by
  unfold extendVars; rw [subst_X (hasSubst_X_castLE hj)]

lemma extendVars_add {P : Type u} [NormedField P] {n j : ℕ} (hj : j ≤ n) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    extendVars hj (f + g) = extendVars hj f + extendVars hj g := by
  rw [← includeVarsAlgHom_apply, ← includeVarsAlgHom_apply, ← includeVarsAlgHom_apply, map_add]

lemma extendVars_sub {P : Type u} [NormedField P] {n j : ℕ} (hj : j ≤ n) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    extendVars hj (f - g) = extendVars hj f - extendVars hj g := by
  rw [← includeVarsAlgHom_apply, ← includeVarsAlgHom_apply, ← includeVarsAlgHom_apply, map_sub]

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : LevelData p η t j hj .top)

structure TaylorProperties : Prop where
  taylor_eq_embedding : ∀ (h : Y.S.M) (x : Y.KKj), (x : P) = η h → Y.tayj x = Y.S.Φ h
  memK : ∀ h : Y.S.M, η h ∈ Y.KKj
  only : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (Y.tayj x)

lemma isBdd_taylorCompleted (x : Y.KKj) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Y.tayj x) := ⟨‖x‖, Y.tayj_le x⟩

def ofBounded {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Y.O := ⟨f, (Y.O_eq f).2 hf⟩

lemma levelCoord_eq_completedCoord (m : Fin j) : (Y.uj m : P) = Y.εj (Fin.castLE hj m) := by
  rw [Y.uj_eq m (ofBounded Y (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X (Fin.castLE hj m))) rfl,
    Y.εj_eq _ (ofBounded Y (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X (Fin.castLE hj m))) rfl]

variable [CompleteSpace P]

noncomputable def evalTaylorAtPoint (a : Fin j → P) (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) : Y.KKj →+* P :=
  evalAtRingHom Y.tayj (isBdd_taylorCompleted Y) (extendByZero hj a) fun i => by
    unfold extendByZero; split_ifs
    · exact ha _
    · simp

lemma evalTaylorAtPoint_apply (a : Fin j → P) (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) (x : Y.KKj) :
    evalTaylorAtPoint Y a ha x = Desingularization.NonarchimedeanAnalysis.evalTsum (extendByZero hj a) (Y.tayj x) := rfl

lemma norm_evalTaylorAtPoint_sub_le {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (haρ : ∀ m, ‖a m‖ ≤ ρ) (x : Y.KKj) : ‖evalTaylorAtPoint Y a ha x - x‖ ≤ ρ * ‖x‖ := by
  rw [evalTaylorAtPoint_apply]
  have h := norm_evalAt_sub_constantCoeff_le hρ0 hρ1 (norm_extendByZero_le hj hρ0 haρ) (norm_nonneg x)
    (Y.tayj_le x)
  rwa [Y.tayj_c] at h

lemma evalTaylorAtPoint_levelCoord (a : Fin j → P) (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) (m : Fin j) (hm : (Y.uj m : P) ∈ Y.KKj) :
    evalTaylorAtPoint Y a ha ⟨Y.uj m, hm⟩ = Y.uj m + a m := by
  have e : (⟨Y.uj m, hm⟩ : Y.KKj) = Y.εj (Fin.castLE hj m) := Subtype.ext (levelCoord_eq_completedCoord Y m)
  have hA : ∀ i, ‖extendByZero hj a i‖ < 1 := fun i => by
    unfold extendByZero; split_ifs
    · exact ha _
    · simp
  rw [evalTaylorAtPoint_apply, e, Y.tayj_ε, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hA (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C,
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X, extendByZero_castLE, ← levelCoord_eq_completedCoord]

end
end Desingularization.SemistableReduction.AnalyticFrames.FiberAtZeroTaylorSeries
