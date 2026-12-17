import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.TaylorData
open scoped NNReal Cardinal
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CompositionOperator
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

lemma charP_subfield {P : Type u} [Field P] (p : ℕ) [CharP P p] (S : Subfield P) : CharP S p :=
  ⟨fun x => by
    have e : ((x : S) : P) = (x : P) := map_natCast S.subtype x
    rw [← CharP.cast_eq_zero_iff P p x, ← e, ZeroMemClass.coe_eq_zero]⟩

lemma norm_eq_of_near {P : Type u} [NormedField P] [IsUltrametricDist P] {x y : P} {ρ : ℝ} (hρ : ρ < 1)
    (h : ‖y - x‖ ≤ ρ * ‖x‖) : ‖y‖ = ‖x‖ := by
  by_cases hx : x = 0
  · subst hx; simp at h; simp [h]
  have hlt : ‖y - x‖ < ‖x‖ := lt_of_le_of_lt h (by
    have := norm_pos_iff.2 hx; nlinarith)
  apply le_antisymm
  · calc ‖y‖ = ‖(y - x) + x‖ := by ring_nf
      _ ≤ max ‖y - x‖ ‖x‖ := IsUltrametricDist.norm_add_le_max _ _
      _ = ‖x‖ := max_eq_right hlt.le
  · by_contra hc; push Not at hc
    have : ‖x‖ ≤ max ‖x - y‖ ‖y‖ := by
      calc ‖x‖ = ‖(x - y) + y‖ := by ring_nf
        _ ≤ _ := IsUltrametricDist.norm_add_le_max _ _
    rw [norm_sub_rev] at this
    rcases le_max_iff.1 this with h1 | h1 <;> linarith

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : ChartDatum p η t j hj .top)

lemma norm_scalar_le {δ₀ : Fin j → series j Y.P₀} (hδ : IsAutomorphism δ₀) {a : Fin j → P} (hval : valuationAt Y δ₀ a) (m : Fin j) :
    ‖a m‖ ≤ Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm δ₀ := by
  rw [← norm_eq_supNorm Y hδ hval]; exact norm_le_pi_norm a m

lemma derivative_unitVector {δ₀ : Fin j → series j Y.P₀} (hδ : IsAutomorphism δ₀) {a : Fin j → P} (hval : valuationAt Y δ₀ a)
    {d : Y.Kj ≃+* Y.Kj} (hd : BaseFieldExtension Y δ₀ d) (m : Fin j) : (d (Y.uj m) : P) = Y.uj m + a m := by
  have hbδ : IsBounded (δ₀ m) := ⟨1, (hδ.1 m).1⟩
  have h1 := hd.1 (order Y (SeriesComposition.hasBoundedCoeffs_X (Fin.castLE hj m))) (order Y (isBounded_embed hj hbδ)) (X m) (Y.uj m)
    (lift_X hj m).symm (by simp [order, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.comp_X]) (Y.uj_eq m _ rfl)
  rw [h1]
  have e : order Y (isBounded_embed hj hbδ) = order Y (isBounded_embed hj (hasBoundedCoeffs_displacement hδ m)) + order Y (SeriesComposition.hasBoundedCoeffs_X (Fin.castLE hj m)) := by
    apply Subtype.ext
    show chartLift hj (δ₀ m) = chartLift hj (δ₀ m - X m) + X (Fin.castLE hj m)
    rw [lift_sub, lift_X]; ring
  rw [e, RingHom.map_add, ← hval m _ rfl, ← Y.uj_eq m _ rfl, add_comm]

variable [CompleteSpace P] [CharP P p]

theorem approximationMap_eq_derivative (hUU : HullDynamics.unitSubgroup.{u} p) {δ₀ : Fin j → series j Y.P₀} (hδ : IsAutomorphism δ₀) (hdisp : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm δ₀ < 1)
    {a : Fin j → P} (hval : valuationAt Y δ₀ a) {d : Y.Kj ≃+* Y.Kj} (hd : BaseFieldExtension Y δ₀ d) (ha : IsInDomain a) (x : Y.Kj) :
    comparisonMap Y a ha (Subfield.inclusion Y.Kj_le x) = d x := by
  haveI := charP_subfield p Y.Kj
  set ρ := Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm δ₀
  have hρ0 : 0 ≤ ρ := Real.iSup_nonneg fun m => SeriesComposition.supNorm_nonneg _
  let φ : Y.Kj →+* P := Y.Kj.subtype.comp d.toRingHom
  let φ' : Y.Kj →+* P := (comparisonMap Y a ha).comp (Subfield.inclusion Y.Kj_le)
  have hφle : ∀ x, ‖φ x‖ ≤ ‖x‖ := fun x => (norm_eq_of_near hdisp (hd.2.1 x)).le
  have hclose : ∀ x, ‖φ' x - φ x‖ ≤ ρ * ‖x‖ := fun x => by
    have h1 : ‖φ' x - x‖ ≤ ρ * ‖x‖ := approximationMap_of_near Y ha hρ0 hdisp (norm_scalar_le Y hδ hval) _
    have h2 : ‖φ x - x‖ ≤ ρ * ‖x‖ := hd.2.1 x
    calc ‖φ' x - φ x‖ = ‖(φ' x - x) + -(φ x - x)‖ := by ring_nf
      _ ≤ max ‖φ' x - x‖ ‖-(φ x - x)‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ _ := by rw [norm_neg]; exact max_le h1 h2
  have hag : ∀ m, φ' (Y.uj m) = φ (Y.uj m) := fun m => by
    show comparisonMap Y a ha (Subfield.inclusion Y.Kj_le (Y.uj m)) = (d (Y.uj m) : P)
    have e : Subfield.inclusion Y.Kj_le (Y.uj m) = ⟨Y.uj m, Y.Kj_le (Y.uj m).2⟩ := rfl
    rw [e, approximationMap_unitVector, derivative_unitVector Y hδ hval hd]
  have := (hUU Y.Kj (Fin j) Y.uj Y.opbj P φ hφle).1 φ' ρ hdisp hclose hag
  exact congrArg (fun f : Y.Kj →+* P => f x) this

theorem exists_generator (hUE : HullDynamics.universalExtension.{u}) (hT : TaylorData Y) {a : Fin j → P} (ha : IsInDomain a) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (haρ : ∀ m, ‖a m‖ ≤ ρ) :
    ∃ g : P ≃ₐ[k] P, (∀ x, ‖g x‖ = ‖x‖) ∧ ∀ x : Y.KKj, g x = comparisonMap Y a ha x := by
  have hbig := Y.T.big
  have hM : HullDynamics.IsMaximallyComplete P := ⟨hbig.ac, hbig.sph, hbig.onto⟩
  have hiso : ∀ x : Y.KKj, ‖comparisonMap Y a ha x‖ = ‖(x : P)‖ := fun x =>
    norm_eq_of_near hρ1 (approximationMap_of_near Y ha hρ0 hρ1 haρ x)
  have hsub : (Y.KKj : Set P) ⊆ (Y.T.KK : Set P) := by
    rw [Y.KK_eq]; exact le_sup_left (a := Y.KKj)
  have hsmall : ℵ₀ < #(Desingularization.SemistableReduction.RegularModels.AdditiveCurves.residue P) ∧ #Y.KKj < #(Desingularization.SemistableReduction.RegularModels.AdditiveCurves.residue P) :=
    ⟨Y.T.small.2, lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hsub) Y.T.small.1⟩
  obtain ⟨g0, hg0, hg0x⟩ := hUE P hM Y.KKj (comparisonMap Y a ha) hiso (Or.inl hsmall)
  have hk : ∀ c : k, g0 (algebraMap k P c) = algebraMap k P c := fun c => by
    let h : Y.S.M := algebraMap k Y.S.M c
    have hh : η h = algebraMap k P c := η.commutes c
    have hm := hT.memK h
    have e1 := hg0x ⟨η h, hm⟩
    rw [← hh, e1, approximationMap_apply, hT.hasTaylorExpansion h _ rfl, AlgHom.commutes, MvPowerSeries.algebraMap_apply, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.eval_C]
    exact hh.symm
  refine ⟨AlgEquiv.ofRingEquiv (f := g0) hk, hg0, fun x => ?_⟩
  exact hg0x x
end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CompositionOperator
