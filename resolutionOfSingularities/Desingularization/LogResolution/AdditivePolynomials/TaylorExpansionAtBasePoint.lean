import Desingularization.LogResolution.AdditivePolynomials.EvaluationRingHom
open scoped NNReal Cardinal
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.FiberAtZero
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

lemma baseToAll_X {P : Type u} [NormedField P] {n j : ℕ} (hj : j ≤ n) (m : Fin j) :
    baseToAll hj (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = X (Fin.castLE hj m) := by
  unfold baseToAll; rw [subst_X (hasSubst_X_castLE hj)]

lemma baseToAll_add {P : Type u} [NormedField P] {n j : ℕ} (hj : j ≤ n) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    baseToAll hj (f + g) = baseToAll hj f + baseToAll hj g := by
  rw [← baseInclusionAlgHom_apply, ← baseInclusionAlgHom_apply, ← baseInclusionAlgHom_apply, map_add]

lemma baseToAll_sub {P : Type u} [NormedField P] {n j : ℕ} (hj : j ≤ n) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    baseToAll hj (f - g) = baseToAll hj f - baseToAll hj g := by
  rw [← baseInclusionAlgHom_apply, ← baseInclusionAlgHom_apply, ← baseInclusionAlgHom_apply, map_sub]

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : DescentLevel p η t j hj .top)

structure TaylorExpansionProperties : Prop where
  taylor_eq_seriesMap : ∀ (h : Y.S.M) (x : Y.KKj), (x : P) = η h → Y.tayj x = Y.S.Φ h
  memK : ∀ h : Y.S.M, η h ∈ Y.KKj
  only : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (Y.tayj x)

lemma hasBoundedCoeffs_taylorCompleted (x : Y.KKj) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Y.tayj x) := ⟨‖x‖, Y.tayj_le x⟩

def ofBounded {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Y.O := ⟨f, (Y.O_eq f).2 hf⟩

lemma coeffCoords_eq_completedCoords (m : Fin j) : (Y.uj m : P) = Y.εj (Fin.castLE hj m) := by
  rw [Y.uj_eq m (ofBounded Y (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X (Fin.castLE hj m))) rfl,
    Y.εj_eq _ (ofBounded Y (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X (Fin.castLE hj m))) rfl]

variable [CompleteSpace P]

noncomputable def evalTaylorAtBasePoint (a : Fin j → P) (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) : Y.KKj →+* P :=
  evalRingHom Y.tayj (hasBoundedCoeffs_taylorCompleted Y) (extendByZero hj a) fun i => by
    unfold extendByZero; split_ifs
    · exact ha _
    · simp

lemma evalTaylorAtBasePoint_apply (a : Fin j → P) (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) (x : Y.KKj) :
    evalTaylorAtBasePoint Y a ha x = Desingularization.NonarchimedeanAnalysis.evalTsum (extendByZero hj a) (Y.tayj x) := rfl

lemma norm_evalTaylorAtBasePoint_sub_le {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (haρ : ∀ m, ‖a m‖ ≤ ρ) (x : Y.KKj) : ‖evalTaylorAtBasePoint Y a ha x - x‖ ≤ ρ * ‖x‖ := by
  rw [evalTaylorAtBasePoint_apply]
  have h := norm_evalTsum_sub_constantCoeff_le hρ0 hρ1 (norm_extendByZero_le hj hρ0 haρ) (norm_nonneg x)
    (Y.tayj_le x)
  rwa [Y.tayj_c] at h

lemma evalTaylorAtBasePoint_coeffCoords (a : Fin j → P) (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) (m : Fin j) (hm : (Y.uj m : P) ∈ Y.KKj) :
    evalTaylorAtBasePoint Y a ha ⟨Y.uj m, hm⟩ = Y.uj m + a m := by
  have e : (⟨Y.uj m, hm⟩ : Y.KKj) = Y.εj (Fin.castLE hj m) := Subtype.ext (coeffCoords_eq_completedCoords Y m)
  have hA : ∀ i, ‖extendByZero hj a i‖ < 1 := fun i => by
    unfold extendByZero; split_ifs
    · exact ha _
    · simp
  rw [evalTaylorAtBasePoint_apply, e, Y.tayj_ε, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hA (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C,
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X, extendByZero_castLE, ← coeffCoords_eq_completedCoords]

end
end Desingularization.LogResolution.AnalyticFrames.FiberAtZero
