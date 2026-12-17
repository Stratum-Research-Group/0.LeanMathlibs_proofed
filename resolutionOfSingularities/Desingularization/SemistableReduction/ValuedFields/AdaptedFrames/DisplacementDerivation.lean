import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.NormalizedUnits
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.TorsorAction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}
  {hj : j ≤ n} {Y : ChartDatum p η t j hj .top} {U : UnitData k p η j}

def unitAction (U : UnitData k p η j) (i : Fin j) : U.AA := ⟨U.u i, invariants_le U (U.u i).2⟩

noncomputable def derivation (U : UnitData k p η j) (δ : U.AA ≃+* U.AA) : ℝ := ⨆ i, ‖(δ (unitAction U i) : P) - U.u i‖

lemma displacement_nonneg (δ : U.AA ≃+* U.AA) : 0 ≤ derivation U δ := Real.iSup_nonneg fun _ => norm_nonneg _

lemma displacement_eq_restrictInvariants {δ : U.AA ≃+* U.AA} (h : AdmissibleAction Y U δ) :
    derivation U δ = ⨆ i, ‖residueField h (U.u i) - U.u i‖ := rfl

lemma displacement_lt {δ : U.AA ≃+* U.AA} (h : AdmissibleAction Y U δ) : derivation U δ < 1 := by
  obtain ⟨c, hc1, hc⟩ := h.near
  have hc0 : 0 ≤ max c 0 := le_max_right _ _
  refine lt_of_le_of_lt (Real.iSup_le (fun i => (hc _ (U.u i).2).trans ?_) hc0) (max_lt hc1 (by norm_num))
  have := opNorm_le_of_bound U.opb i
  calc c * ‖((unitAction U i : U.AA) : P)‖ ≤ max c 0 * ‖((unitAction U i : U.AA) : P)‖ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    _ ≤ max c 0 * 1 := mul_le_mul_of_nonneg_left this hc0
    _ = max c 0 := mul_one _

variable (hU : HullDynamics.unitSubgroup.{u} p) (hT : HullDynamics.taylorExpansion.{u} p)
include hU hT

lemma displacement_base {δ : U.AA ≃+* U.AA} (h : AdmissibleAction Y U δ) (y : U.AA) (hy : (y : P) ∈ U.K') :
    ‖(δ y : P) - y‖ ≤ derivation U δ * ‖(y : P)‖ := by
  have : CompleteSpace U.K' := completeSpace_of_sphericallyComplete U.sph
  obtain ⟨c, hc1, hc⟩ := restrictInvariants_close h
  have := displacement_bound_sharp hU hT U.u U.opb (residueField h) hc1 hc ⟨y, hy⟩
  rw [← displacement_eq_restrictInvariants] at this
  exact this

lemma displacement_eq_unit (hK : Y.Kj = U.K') {δ : U.AA ≃+* U.AA} (h : AdmissibleAction Y U δ) :
    derivation U δ = ⨆ i, ‖residueField h (unitOverField hK i) - unitOverField hK i‖ := by
  have : CompleteSpace U.K' := completeSpace_of_sphericallyComplete U.sph
  obtain ⟨c, hc1, hc⟩ := restrictInvariants_close h
  rw [displacement_eq_restrictInvariants h]
  exact le_antisymm (displacement_le hU hT (unitOverField hK) U.u (pullback_unit hK) U.opb (residueField h) hc1 hc)
    (displacement_le hU hT U.u (unitOverField hK) U.opb (pullback_unit hK) (residueField h) hc1 hc)

lemma displacement_eq_supNorm (hK : Y.Kj = U.K') {δ : U.AA ≃+* U.AA} (h : AdmissibleAction Y U δ) {δ₀ : Fin j → series j Y.P₀}
    (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (hi : Induced Y U δ₀ δ) : derivation U δ = Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm δ₀ := by
  rw [displacement_eq_unit hU hT hK h, Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm]
  congr 1; ext i
  exact isNormalized_unit_displacement hK hδ₀ hi i

lemma isNormalized_unique (hK : Y.Kj = U.K') (hA : actionClosure U.K' (localRestriction η) = U.AA) {δ δ' : U.AA ≃+* U.AA}
    (h : AdmissibleAction Y U δ) (h' : AdmissibleAction Y U δ') {δ₀ : Fin j → series j Y.P₀} (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀)
    (hi : Induced Y U δ₀ δ) (hi' : Induced Y U δ₀ δ') : δ = δ' := by
  obtain ⟨c, hc1, hc⟩ := restrictInvariants_close h
  obtain ⟨c', hc1', hc'⟩ := restrictInvariants_close h'
  have hres : residueField h = residueField h' := by
    refine (hU U.K' (Fin j) (unitOverField hK) (pullback_unit hK) U.K' (residueField h') (fun x => (restrictInvariants_norm h' x).le)).1
      (residueField h) (max c c') (max_lt hc1 hc1') (fun x => ?_) (fun i => ?_)
    · have e : residueField h x - residueField h' x = (residueField h x - x) - (residueField h' x - x) := by ring
      rw [e]
      exact (norm_sub_le_max _ _).trans (max_le
        ((hc x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
        ((hc' x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))))
    · apply Subtype.ext
      rw [restrictInvariants_valuation, restrictInvariants_valuation]
      exact (isNormalized_unit hK hδ₀ hi i).trans (isNormalized_unit hK hδ₀ hi' i).symm
  have hAA : (U.AA : Set P) = closure (Combination U.K' (localRestriction η) : Set P) := by rw [← hA]; rfl
  have := hom_unique U.AA hAA δ.toRingHom δ'.toRingHom h.iso h'.iso (fun y hy => ?_) (fun y hy => ?_)
  · exact RingEquiv.ext fun y => congrArg (fun φ : U.AA →+* U.AA => φ y) this
  · have := congrArg (fun φ : U.K' →+* U.K' => ((φ ⟨y, hy⟩ : U.K') : P)) hres
    exact Subtype.ext this
  · obtain ⟨g, hg⟩ := hy
    have : y = ⟨η g, U.hL g⟩ := Subtype.ext hg.symm
    rw [this]; show δ _ = δ' _; rw [h.isInvariant, h'.isInvariant]

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.TorsorAction
