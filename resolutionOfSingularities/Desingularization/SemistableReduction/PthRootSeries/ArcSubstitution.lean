import Desingularization.SemistableReduction.PthRootSeries.CoeffFieldToClosure
import Desingularization.SemistableReduction.PthRootSeries.CoeffMapInvariance
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.ArcTaylorSubstitution
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AffinoidFrames Desingularization.SemistableReduction.ArtinSchreierDiscs Desingularization.NilpotentDerivations Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.ArtinSchreierDiscs.LineSeriesBound

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : LevelData p η t (j + 1) hj .flat} {W : LineFlow Y} {Z : FlowStartData W}
  {T : TangentSetting p (Z.E.i.comp η) n 1 (j + 1)} (hT : Z.IsTangentSettingAt T)
  (ψ : closureSubring T →+* PowerSeries Z.E.Q) (τ : Fin n → PowerSeries Z.E.Q)

noncomputable def endArc (l : Fin (j + 1)) : PowerSeries Z.E.Q :=
  subst (Sum.elim τ (Fin.elim0 : Fin 0 → PowerSeries Z.E.Q)) (map (Z.E.i : P →+* Z.E.Q) (Y.T.st l))

noncomputable def arcSubst (o : Option (Fin (j + 1))) : PowerSeries Z.E.Q :=
  o.elim (-displacement hT ψ) (endArc (Y := Y) (Z := Z) τ)

noncomputable def phiArc (l : Fin (j + 1)) : PowerSeries Z.E.Q :=
  subst (arcSubst hT ψ τ) (map (Z.E.i : P →+* Z.E.Q) (W.φ l))

lemma constantCoeff_toDisc (l : Fin (j + 1)) : constantCoeff (Y.T.st l) = 0 := by
  rw [Y.T.st_eq, map_sub, Y.T.constantCoeff_taylor, constantCoeff_C, sub_self]

lemma coeffsNormLeOne_toDisc [Fact p.Prime] (l : Fin (j + 1)) : CoeffsNormLeOne (Y.T.st l) := fun I => by
  rw [Y.T.st_eq, map_sub, coeff_C]
  have hu : ‖((Y.T.u l : Y.T.K') : P)‖ ≤ 1 := (Y.T.opb.2 0 (fun _ => ⟨0, (Fact.out : p.Prime).pos⟩)).2 l
  split_ifs with hI
  · subst hI; rw [coeff_zero_eq_constantCoeff_apply, Y.T.constantCoeff_taylor, sub_self, norm_zero]; exact zero_le_one
  · rw [sub_zero]; exact (Y.T.norm_coeff_taylor_le _ I).trans hu

variable {ψ τ} (hψ0 : ∀ y, PowerSeries.constantCoeff (ψ y) = y)
  (hτ : ∀ m, PowerSeries.constantCoeff (τ m) = 0)
include hψ0 hτ

lemma constantCoeffsZero_endArc : ConstantCoeffsZero (endArc (Y := Y) (Z := Z) τ) := fun l => by
  show constantCoeff (subst _ _) = 0
  rw [Desingularization.SemistableReduction.ArtinSchreierDiscs.LineThroughOriginBounds.constantCoeff_subst_of_constantCoeff_eq_zero (by rintro (m | m); exacts [hτ m, m.elim0]),
    constantCoeff_map, constantCoeff_toDisc, map_zero]

lemma constantCoeffsZero_arcSubst : ConstantCoeffsZero (arcSubst hT ψ τ) := by
  rintro (_ | l)
  · show PowerSeries.constantCoeff (-displacement hT ψ) = 0
    rw [map_neg, neg_eq_zero]; exact (constantCoeffsZero_sumArc hT hψ0 hτ) (.inr 0)
  · exact constantCoeffsZero_endArc hψ0 hτ l

omit hψ0 hτ in
noncomputable def startCoords (l : Fin (j + 1)) : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q :=
  subst (fun o : Option (Fin (j + 1)) => o.elim
      (-(X (.inr 0) : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q))
      fun l' => subst (Sum.elim (fun a => (X (.inl a) : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q)) Fin.elim0)
        (map (Z.E.i : P →+* Z.E.Q) (Y.T.st l')))
    (map (Z.E.i : P →+* Z.E.Q) (W.φ l))

omit hψ0 hτ in
lemma constantCoeff_optionElim_neg_X_subst_toDisc (o : Option (Fin (j + 1))) :
    constantCoeff ((fun o : Option (Fin (j + 1)) => o.elim
      (-(X (.inr 0) : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q))
      fun l' => subst (Sum.elim (fun a => (X (.inl a) : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q)) Fin.elim0)
        (map (Z.E.i : P →+* Z.E.Q) (Y.T.st l'))) o) = 0 := by
  rcases o with _ | l'
  · simp
  · show constantCoeff (subst _ _) = 0
    rw [Desingularization.SemistableReduction.ArtinSchreierDiscs.LineThroughOriginBounds.constantCoeff_subst_of_constantCoeff_eq_zero (by rintro (m | m); exacts [constantCoeff_X _, m.elim0]),
      constantCoeff_map, constantCoeff_toDisc, map_zero]

lemma subst_sumArc_startCoords (l : Fin (j + 1)) :
    (subst (sumArc hT ψ τ) (startCoords (Y := Y) (W := W) (Z := Z) l) : PowerSeries Z.E.Q) = phiArc hT ψ τ l := by
  have hll := (constantCoeffsZero_sumArc hT hψ0 hτ).hasSubst
  rw [startCoords, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero constantCoeff_optionElim_neg_X_subst_toDisc) hll, phiArc]
  congr 1
  funext o
  rcases o with _ | l'
  · show subst (sumArc hT ψ τ) (-(X (.inr 0) : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q)) = -displacement hT ψ
    rw [← coe_substAlgHom hll, map_neg, coe_substAlgHom, subst_X hll]; rfl
  · show subst (sumArc hT ψ τ) (subst _ _) = endArc τ l'
    rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero
      (by rintro (m | m); exacts [constantCoeff_X _, m.elim0])) hll, endArc]
    congr 1
    funext a
    rcases a with m | m
    · simp only [Sum.elim_inl]; rw [subst_X hll]; rfl
    · exact m.elim0

lemma subst_phiArc_eq_subst_endArc_sub (m : Fin (j + 1)) :
    (subst (phiArc hT ψ τ) (map (Z.E.i : P →+* Z.E.Q) (Y.β' m)) : PowerSeries Z.E.Q) =
      subst (endArc (Y := Y) (Z := Z) τ) (map (Z.E.i : P →+* Z.E.Q) (Y.β' m)) -
        if m = Fin.last j then PowerSeries.C (Z.E.i (W.lam : P)) * displacement hT ψ else 0 := by
  have hF := Desingularization.SemistableReduction.ArtinSchreierDiscs.LineThroughOriginBounds.isLineFlow_map (Z.E.i : P →+* Z.E.Q) Z.E.iso W.flow
  obtain ⟨h1, -, h3⟩ := hF
  have hφ : HasSubst (fun l => map (Z.E.i : P →+* Z.E.Q) (W.φ l)) :=
    hasSubst_of_constantCoeff_zero fun l => (h1 l).2
  have ho := (constantCoeffsZero_arcSubst hT hψ0 hτ).hasSubst
  have hXs : HasSubst (fun m' => (X (some m') : MvPowerSeries (Option (Fin (j + 1))) Z.E.Q)) :=
    hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
  have e := congrArg (subst (arcSubst hT ψ τ)) (h3 m)
  rw [subst_comp_subst_apply hφ ho, ← coe_substAlgHom ho, map_add, coe_substAlgHom,
    subst_comp_subst_apply hXs ho] at e
  have e2 : (fun l => subst (arcSubst hT ψ τ) (X (some l) : MvPowerSeries (Option (Fin (j + 1))) Z.E.Q)) =
      endArc (Y := Y) (Z := Z) τ := funext fun l => by rw [subst_X ho]; rfl
  rw [e2] at e
  have e1 : (fun l => subst (arcSubst hT ψ τ) (map (Z.E.i : P →+* Z.E.Q) (W.φ l))) = phiArc hT ψ τ := rfl
  rw [e1] at e
  rw [e]
  split_ifs
  · rw [← coe_substAlgHom ho, map_mul, coe_substAlgHom, subst_C, subst_X ho]
    show _ + _ * (-displacement hT ψ) = _
    rw [mul_neg, ← sub_eq_add_neg]; rfl
  · rw [show subst (arcSubst hT ψ τ) (0 : MvPowerSeries (Option (Fin (j + 1))) Z.E.Q) = 0 by
      rw [← coe_substAlgHom ho, map_zero], add_zero, sub_zero]

omit hψ0 hτ in
lemma constantCoeff_startCoords : ∀ l, constantCoeff (startCoords (Y := Y) (W := W) (Z := Z) l) = 0 := fun l => by
  rw [startCoords, Desingularization.SemistableReduction.ArtinSchreierDiscs.LineThroughOriginBounds.constantCoeff_subst_of_constantCoeff_eq_zero constantCoeff_optionElim_neg_X_subst_toDisc, constantCoeff_map,
    (W.flow.1 l).2, map_zero]

lemma sub_coeffEmbedding_eq_subst_phiArc {χ : Fin (j + 1) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) Z.E.Q}
    (hst : ∀ (m : Fin (j + 1)) (x : Z.N), (x : Z.E.Q) = Z.κ (Y.T.u m) →
      Z.taylor x - C (x : Z.E.Q) = subst (startCoords (Y := Y) (W := W) (Z := Z)) (χ m))
    (m : Fin (j + 1)) (hR : ψ (coeffFieldToClosure hT (Y.T.u m)) = taylorSubstHom hT hψ0 hτ (coeffFieldToSubring hT (Y.T.u m))) :
    ψ (coeffFieldToClosure hT (Y.T.u m)) - PowerSeries.C (Z.κ (Y.T.u m)) = subst (phiArc hT ψ τ) (χ m) := by
  have hll := (constantCoeffsZero_sumArc hT hψ0 hτ).hasSubst
  have hx := hst m (coeffFieldToSubring hT (Y.T.u m)) rfl
  have htay : Z.taylor (coeffFieldToSubring hT (Y.T.u m)) = C (Z.κ (Y.T.u m)) + subst (startCoords (Y := Y) (W := W) (Z := Z)) (χ m) := by
    rw [← hx]; simp [coeffFieldToSubring]
  rw [hR, taylorSubstHom_apply, htay, ← coe_substAlgHom hll, map_add, coe_substAlgHom, subst_C,
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero constantCoeff_startCoords) hll]
  have e : (fun l => subst (sumArc hT ψ τ) (startCoords (Y := Y) (W := W) (Z := Z) l)) = phiArc hT ψ τ :=
    funext fun l => subst_sumArc_startCoords hT hψ0 hτ l
  rw [e]; exact add_sub_cancel_left _ _

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.ArcTaylorSubstitution
