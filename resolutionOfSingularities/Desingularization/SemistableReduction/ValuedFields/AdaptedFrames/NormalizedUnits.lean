import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.AdmissibleAction
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.TorsorAction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

lemma pullback_congr {P : Type u} [NormedField P] {p j : ℕ} {A B : Subfield P} (h : A = B) (u : Fin j → A)
    (hu : IsOrthogonalBasis p u) : IsOrthogonalBasis p (fun i => (⟨u i, h ▸ (u i).2⟩ : B)) := by
  subst h
  exact hu

lemma lift_X {P : Type u} [NormedField P] {n j : ℕ} (hj : j ≤ n) (m : Fin j) :
    (X (Fin.castLE hj m) : series n P) = chartLift hj (X m) := by
  unfold chartLift
  rw [subst_X (hasSubst_liftVars hj)]

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}
  {hj : j ≤ n} {Y : ChartDatum p η t j hj .top} {U : UnitData k p η j}

def residueField {δ : U.AA ≃+* U.AA} (h : AdmissibleAction Y U δ) : U.K' →+* U.K' where
  toFun x := ⟨δ ⟨x, invariants_le U x.2⟩, (h.stab _).1 x.2⟩
  map_one' := Subtype.ext (by
    have : (⟨((1 : U.K') : P), invariants_le U (1 : U.K').2⟩ : U.AA) = 1 := rfl
    simp only [this, map_one]; rfl)
  map_mul' x y := Subtype.ext (by
    have : (⟨((x * y : U.K') : P), invariants_le U (x * y).2⟩ : U.AA) =
      ⟨x, invariants_le U x.2⟩ * ⟨y, invariants_le U y.2⟩ := rfl
    simp only [this, map_mul]; rfl)
  map_zero' := Subtype.ext (by
    have : (⟨((0 : U.K') : P), invariants_le U (0 : U.K').2⟩ : U.AA) = 0 := rfl
    simp only [this, map_zero]; rfl)
  map_add' x y := Subtype.ext (by
    have : (⟨((x + y : U.K') : P), invariants_le U (x + y).2⟩ : U.AA) =
      ⟨x, invariants_le U x.2⟩ + ⟨y, invariants_le U y.2⟩ := rfl
    simp only [this, map_add]; rfl)

lemma restrictInvariants_valuation {δ : U.AA ≃+* U.AA} (h : AdmissibleAction Y U δ) (x : U.K') :
    ((residueField h x : U.K') : P) = δ ⟨x, invariants_le U x.2⟩ := rfl

lemma restrictInvariants_close {δ : U.AA ≃+* U.AA} (h : AdmissibleAction Y U δ) :
    ∃ c : ℝ, c < 1 ∧ ∀ x : U.K', ‖residueField h x - x‖ ≤ c * ‖x‖ := by
  obtain ⟨c, hc1, hc⟩ := h.near
  exact ⟨c, hc1, fun x => hc ⟨x, invariants_le U x.2⟩ x.2⟩

lemma restrictInvariants_norm {δ : U.AA ≃+* U.AA} (h : AdmissibleAction Y U δ) (x : U.K') : ‖residueField h x‖ = ‖x‖ :=
  h.iso ⟨x, invariants_le U x.2⟩

def unitOverField (hK : Y.Kj = U.K') (i : Fin j) : U.K' := ⟨Y.uj i, hK ▸ (Y.uj i).2⟩

lemma pullback_unit (hK : Y.Kj = U.K') : IsOrthogonalBasis p (unitOverField (Y := Y) (U := U) hK) :=
  pullback_congr hK _ Y.opbj

lemma isNormalized_unit (hK : Y.Kj = U.K') {δ : U.AA ≃+* U.AA} {δ₀ : Fin j → series j Y.P₀}
    (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (hi : Induced Y U δ₀ δ) (i : Fin j) :
    (δ ⟨Y.uj i, invariants_le U (unitOverField hK i).2⟩ : P) = Y.ξ (invariantOrbit Y (hδ₀.1.1 i).1.isBounded) := by
  refine hi _ (invariantOrbit Y (hasBoundedCoeffs_X i)) _ (X i) rfl ?_ ?_
  · rw [coe_toIntegers, comp_X]
  · exact Y.uj_eq i _ (by rw [coe_toIntegers, ← lift_X])

lemma unit_generator (i : Fin j) : (Y.uj i : P) = Y.ξ (invariantOrbit Y (hasBoundedCoeffs_X (σ := Fin j) (E := Y.P₀) i)) :=
  Y.uj_eq i _ (by rw [coe_toIntegers, ← lift_X])

lemma isNormalized_unit_displacement (hK : Y.Kj = U.K') {δ : U.AA ≃+* U.AA} {δ₀ : Fin j → series j Y.P₀}
    (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (hi : Induced Y U δ₀ δ) (i : Fin j) :
    ‖(δ ⟨Y.uj i, invariants_le U (unitOverField hK i).2⟩ : P) - Y.uj i‖ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (δ₀ i - X i) := by
  rw [isNormalized_unit hK hδ₀ hi, unit_generator, ← RingHom.map_sub, Y.ξ_iso]
  have hb : IsBounded (δ₀ i) := (hδ₀.1.1 i).1.isBounded
  show Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (chartLift hj (δ₀ i) - chartLift hj (X i)) = _
  rw [← lift_sub, supNorm_lift hj (hasBoundedCoeffs_sub hb (hasBoundedCoeffs_X i))]

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.TorsorAction
