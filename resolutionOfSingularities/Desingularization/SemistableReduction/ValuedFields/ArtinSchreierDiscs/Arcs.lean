import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ResidueNorm
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.FlowPushforward
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.Rescaling
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.UniversalSplitting Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ArcZeroSet

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : ChartDatum p η t (j + 1) hj .flat} {W : FlowDatum Y} {Z : InitialData W}
  {T : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ReductionSetting p (Z.E.i.comp η) n 1 (j + 1)} (hT : Z.CompatibleSetting T)
  (ψ : subalgebra T →+* PowerSeries Z.E.Q) (τ : Fin n → PowerSeries Z.E.Q)

noncomputable def arcAlgebra (l : Fin (j + 1)) : PowerSeries Z.E.Q :=
  subst (Sum.elim τ (Fin.elim0 : Fin 0 → PowerSeries Z.E.Q)) (map (Z.E.i : P →+* Z.E.Q) (Y.T.st l))

noncomputable def arcOrder (o : Option (Fin (j + 1))) : PowerSeries Z.E.Q :=
  o.elim (-fiberMap hT ψ) (arcAlgebra (Y := Y) (Z := Z) τ)

noncomputable def arcEval (l : Fin (j + 1)) : PowerSeries Z.E.Q :=
  subst (arcOrder hT ψ τ) (map (Z.E.i : P →+* Z.E.Q) (W.φ l))

lemma specialization_const (l : Fin (j + 1)) : constantCoeff (Y.T.st l) = 0 := by
  rw [Y.T.st_eq, map_sub, Y.T.taylorExpansion_coeff, constantCoeff_C, sub_self]

lemma specialization_hasIntegralCoeffs [Fact p.Prime] (l : Fin (j + 1)) : IntegralityCondition (Y.T.st l) := fun I => by
  rw [Y.T.st_eq, map_sub, coeff_C]
  have hu : ‖((Y.T.u l : Y.T.K') : P)‖ ≤ 1 :=
    (Y.T.opb.2 0 (fun _ => ⟨0, (Fact.out : p.Prime).pos⟩)).2 l
  split_ifs with hI
  · subst hI
    rw [coeff_zero_eq_constantCoeff_apply, Y.T.taylorExpansion_coeff, sub_self, norm_zero]
    exact zero_le_one
  · rw [sub_zero]
    exact (Y.T.taylorExpansion_le _ I).trans hu

variable {ψ τ} (hψ0 : ∀ y, PowerSeries.constantCoeff (ψ y) = y)
  (hτ : ∀ m, PowerSeries.constantCoeff (τ m) = 0)
include hψ0 hτ

lemma arc_apply_zero : zeroSet (arcAlgebra (Y := Y) (Z := Z) τ) := fun l => by
  show constantCoeff (subst _ _) = 0
  rw [Desingularization.SemistableReduction.RegularModels.UniversalSplitting.LinearSubstitution.constantCoeff_subst_of_constantCoeff_zero (by rintro (m | m); exacts [hτ m, m.elim0]),
    constantCoeff_map, specialization_const, map_zero]

lemma originArc_apply_zero : zeroSet (arcOrder hT ψ τ) := by
  rintro (_ | l)
  · show PowerSeries.constantCoeff (-fiberMap hT ψ) = 0
    rw [map_neg, neg_eq_zero]
    exact (leadingTerm_apply_zero hT hψ0 hτ) (.inr 0)
  · exact arc_apply_zero hψ0 hτ l

omit hψ0 hτ in
noncomputable def valueGroup (l : Fin (j + 1)) : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q :=
  subst (fun o : Option (Fin (j + 1)) => o.elim
      (-(X (.inr 0) : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q))
      fun l' => subst (Sum.elim (fun a => (X (.inl a) : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q)) Fin.elim0)
        (map (Z.E.i : P →+* Z.E.Q) (Y.T.st l')))
    (map (Z.E.i : P →+* Z.E.Q) (W.φ l))

omit hψ0 hτ in
lemma curve_origin_const (o : Option (Fin (j + 1))) :
    constantCoeff ((fun o : Option (Fin (j + 1)) => o.elim
      (-(X (.inr 0) : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q))
      fun l' => subst (Sum.elim (fun a => (X (.inl a) : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q)) Fin.elim0)
        (map (Z.E.i : P →+* Z.E.Q) (Y.T.st l'))) o) = 0 := by
  rcases o with _ | l'
  · simp
  · show constantCoeff (subst _ _) = 0
    rw [Desingularization.SemistableReduction.RegularModels.UniversalSplitting.LinearSubstitution.constantCoeff_subst_of_constantCoeff_zero
      (by rintro (m | m); exacts [constantCoeff_X _, m.elim0]),
      constantCoeff_map, specialization_const, map_zero]

lemma subst_leadingTerm_curve (l : Fin (j + 1)) :
    (subst (leadingLinear hT ψ τ) (valueGroup (Y := Y) (W := W) (Z := Z) l) : PowerSeries Z.E.Q) = arcEval hT ψ τ l := by
  have hll := (leadingTerm_apply_zero hT hψ0 hτ).hasSubst
  rw [valueGroup, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero curve_origin_const) hll, arcEval]
  congr 1
  funext o
  rcases o with _ | l'
  · show subst (leadingLinear hT ψ τ) (-(X (.inr 0) : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q)) = -fiberMap hT ψ
    rw [← coe_substAlgHom hll, map_neg, coe_substAlgHom, subst_X hll]
    rfl
  · show subst (leadingLinear hT ψ τ) (subst _ _) = arcAlgebra τ l'
    rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero
      (by rintro (m | m); exacts [constantCoeff_X _, m.elim0])) hll, arcAlgebra]
    congr 1
    funext a
    rcases a with m | m
    · simp only [Sum.elim_inl]
      rw [subst_X hll]
      rfl
    · exact m.elim0

lemma exponentialArc_add (m : Fin (j + 1)) :
    (subst (arcEval hT ψ τ) (map (Z.E.i : P →+* Z.E.Q) (Y.β' m)) : PowerSeries Z.E.Q) =
      subst (arcAlgebra (Y := Y) (Z := Z) τ) (map (Z.E.i : P →+* Z.E.Q) (Y.β' m)) -
        if m = Fin.last j then PowerSeries.C (Z.E.i (W.lam : P)) * fiberMap hT ψ else 0 := by
  have hF := Desingularization.SemistableReduction.RegularModels.UniversalSplitting.LinearSubstitution.isFlow_map (Z.E.i : P →+* Z.E.Q) Z.E.iso W.flow
  obtain ⟨h1, -, h3⟩ := hF
  have hφ : HasSubst (fun l => map (Z.E.i : P →+* Z.E.Q) (W.φ l)) :=
    hasSubst_of_constantCoeff_zero fun l => (h1 l).2
  have ho := (originArc_apply_zero hT hψ0 hτ).hasSubst
  have hXs : HasSubst (fun m' => (X (some m') : MvPowerSeries (Option (Fin (j + 1))) Z.E.Q)) :=
    hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
  have e := congrArg (subst (arcOrder hT ψ τ)) (h3 m)
  rw [subst_comp_subst_apply hφ ho, ← coe_substAlgHom ho, map_add, coe_substAlgHom,
    subst_comp_subst_apply hXs ho] at e
  have e2 : (fun l => subst (arcOrder hT ψ τ) (X (some l) : MvPowerSeries (Option (Fin (j + 1))) Z.E.Q)) =
      arcAlgebra (Y := Y) (Z := Z) τ := funext fun l => by rw [subst_X ho]; rfl
  rw [e2] at e
  have e1 : (fun l => subst (arcOrder hT ψ τ) (map (Z.E.i : P →+* Z.E.Q) (W.φ l))) = arcEval hT ψ τ := rfl
  rw [e1] at e
  rw [e]
  split_ifs
  · rw [← coe_substAlgHom ho, map_mul, coe_substAlgHom, subst_C, subst_X ho]
    show _ + _ * (-fiberMap hT ψ) = _
    rw [mul_neg, ← sub_eq_add_neg]
    rfl
  · rw [show subst (arcOrder hT ψ τ) (0 : MvPowerSeries (Option (Fin (j + 1))) Z.E.Q) = 0 by
      rw [← coe_substAlgHom ho, map_zero], add_zero, sub_zero]

omit hψ0 hτ in
lemma curve_apply_zero : ∀ l, constantCoeff (valueGroup (Y := Y) (W := W) (Z := Z) l) = 0 := fun l => by
  rw [valueGroup, Desingularization.SemistableReduction.RegularModels.UniversalSplitting.LinearSubstitution.constantCoeff_subst_of_constantCoeff_zero curve_origin_const, constantCoeff_map,
    (W.flow.1 l).2, map_zero]

lemma exponential_mem_arc {χ : Fin (j + 1) → GlobalFrames.series (j + 1) Z.E.Q}
    (hst : ∀ (m : Fin (j + 1)) (x : Z.N), (x : Z.E.Q) = Z.κ (Y.T.u m) →
      Z.taylorExpansion x - C (x : Z.E.Q) = subst (valueGroup (Y := Y) (W := W) (Z := Z)) (χ m))
    (m : Fin (j + 1)) (hR : ψ (residueAlgebraMap hT (Y.T.u m)) = restrictionHom hT hψ0 hτ (residueNorm hT (Y.T.u m))) :
    ψ (residueAlgebraMap hT (Y.T.u m)) - PowerSeries.C (Z.κ (Y.T.u m)) = subst (arcEval hT ψ τ) (χ m) := by
  have hll := (leadingTerm_apply_zero hT hψ0 hτ).hasSubst
  have hx := hst m (residueNorm hT (Y.T.u m)) rfl
  have htay : Z.taylorExpansion (residueNorm hT (Y.T.u m)) =
      C (Z.κ (Y.T.u m)) + subst (valueGroup (Y := Y) (W := W) (Z := Z)) (χ m) := by
    rw [← hx]
    simp [residueNorm]
  rw [hR, rescaleHom_apply, htay, ← coe_substAlgHom hll, map_add, coe_substAlgHom, subst_C,
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero curve_apply_zero) hll]
  have e : (fun l => subst (leadingLinear hT ψ τ) (valueGroup (Y := Y) (W := W) (Z := Z) l)) = arcEval hT ψ τ :=
    funext fun l => subst_leadingTerm_curve hT hψ0 hτ l
  rw [e]
  exact add_sub_cancel_left _ _

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.Rescaling
