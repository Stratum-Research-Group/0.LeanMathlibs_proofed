import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.WeakJacobianPolynomial
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.PartialDerivativeChainRule
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.PowerSeriesDerivative
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.WeakJacobianOfResidueNonzero
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.ResolutionCharZero
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CompleteNoetherNormalization
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.WeakJacobianCondition

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.NoetherNormalizationComplete IsLocalRing

section
variable (κ : Type u) [Field κ] [CharZero κ]

theorem isUnit_natCast_formalPowerSeriesRing (m : ℕ) : ∀ n : ℕ, n ≠ 0 → IsUnit (n : FormalPowerSeriesRing κ m) := fun n hn => by
  have h1 : IsUnit (n : κ) := (Nat.cast_ne_zero.2 hn).isUnit
  have h2 := h1.map (MvPowerSeries.C (σ := Fin m) (R := κ))
  rwa [map_natCast] at h2

theorem weakJacobianCondition_mvPowerSeriesPDeriv_zero : WeakJacobianCondition (fun i : Fin 0 => mvPowerSeriesPDeriv κ i) := by
  rw [weakJacobianCondition_iff_forall_weakJacobianConditionAt]
  intro q hq x hx _
  by_cases h0 : x = 0
  · exact ⟨1, one_not_mem_of_isPrime q, by rw [h0, mul_zero]; exact Ideal.zero_mem _⟩
  · exfalso
    have hc : MvPowerSeries.constantCoeff x ≠ 0 := by
      intro hc
      apply h0
      ext e
      rw [Subsingleton.elim e 0, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hc]
      simp
    have hu : IsUnit x := (MvPowerSeries.isUnit_iff_constantCoeff).2 hc.isUnit
    exact hq.ne_top (Ideal.eq_top_of_isUnit_mem q hx hu)

theorem cons_zero_eq_single {m : ℕ} (k : ℕ) : Finsupp.cons k (0 : Fin m →₀ ℕ) = Finsupp.single 0 k := by
  ext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp
  · simp [Fin.succ_ne_zero]

noncomputable def powerSeriesDerFamily (m : ℕ) : Option (Fin m) → IntDerivation (PowerSeries (FormalPowerSeriesRing κ m)) :=
  fun o => o.elim powerSeriesDerivative fun i => powerSeriesCoeffDer (mvPowerSeriesPDeriv κ i)

theorem weakJacobianConditionAt_mvPowerSeriesPDeriv_of_coeff_ne_zero (m : ℕ) (h : WeakJacobianCondition (fun i : Fin m => mvPowerSeriesPDeriv κ i)) (P : Ideal (FormalPowerSeriesRing κ (m + 1))) [P.IsPrime]
    (f : FormalPowerSeriesRing κ (m + 1)) (hfP : f ∈ P) (k : ℕ) (hk : MvPowerSeries.coeff (Finsupp.single 0 k) f ≠ 0) :
    WeakJacobianConditionAt (fun i : Fin (m + 1) => mvPowerSeriesPDeriv κ i) P := by
  have : IsAdicComplete (maximalIdeal κ) κ := isAdicComplete_field κ
  have : IsAdicComplete (maximalIdeal (FormalPowerSeriesRing κ m)) (FormalPowerSeriesRing κ m) := isAdicComplete_maximalIdeal_mvPowerSeries m
  let e : FormalPowerSeriesRing κ (m + 1) ≃+* PowerSeries (FormalPowerSeriesRing κ m) := (MvPowerSeries.finSuccEquiv κ m).toRingEquiv
  have hpoly : WeakJacobianCondition (polynomialDerFamily (fun i : Fin m => mvPowerSeriesPDeriv κ i)) := weakJacobianCondition_polynomialDerFamily _ (isUnit_natCast_formalPowerSeriesRing κ m) h
  refine weakJacobianConditionAt_of_ringEquiv (fun i : Fin (m + 1) => mvPowerSeriesPDeriv κ i) (powerSeriesDerFamily κ m) e (fun o => o.elim 0 Fin.succ)
    (fun l x => ?_) P ?_
  · cases l with
    | none => exact powerSeriesDerivative_finSuccEquiv κ m x
    | some i => exact powerSeriesCoeffDer_finSuccEquiv κ m i x
  · have : (P.comap (e.symm : PowerSeries (FormalPowerSeriesRing κ m) →+* FormalPowerSeriesRing κ (m + 1))).IsPrime := Ideal.comap_isPrime _ _
    refine weakJacobianConditionAt_powerSeries_of_map_residue_ne_zero (polynomialDerFamily (fun i : Fin m => mvPowerSeriesPDeriv κ i)) (powerSeriesDerFamily κ m) (fun o p => ?_) hpoly _ (e f) ?_ ?_
    · cases o with
      | none => exact powerSeriesDerivative_coe p
      | some i => exact powerSeriesCoeffDer_coe (mvPowerSeriesPDeriv κ i) p
    · rw [Ideal.mem_comap]; simpa using hfP
    · intro h0
      have h1 := congrArg (PowerSeries.coeff k) h0
      rw [PowerSeries.coeff_map, map_zero, residue_eq_zero_iff, mvPowerSeries_mem_maximalIdeal_iff,
        maximalIdeal_field, Ideal.mem_bot, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply] at h1
      apply hk
      have := MvPowerSeries.coeff_coeff_finSuccEquiv (R := κ) (n := m) f (k := k) (x := 0)
      rw [cons_zero_eq_single] at this
      rw [← this]; exact h1

theorem weakJacobianCondition_mvPowerSeriesPDeriv_succ (m : ℕ) (h : WeakJacobianCondition (fun i : Fin m => mvPowerSeriesPDeriv κ i)) : WeakJacobianCondition (fun i : Fin (m + 1) => mvPowerSeriesPDeriv κ i) := by
  rw [weakJacobianCondition_iff_forall_weakJacobianConditionAt]
  intro P hP
  by_cases hbot : P = ⊥
  · subst hbot; exact weakJacobianConditionAt_bot _
  obtain ⟨f, hfP, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hfm : f.map (residue κ) ≠ 0 := by
    intro h0
    apply hf0
    ext e
    have := congrArg (MvPowerSeries.coeff e) h0
    rw [MvPowerSeries.coeff_map, map_zero, residue_eq_zero_iff, maximalIdeal_field, Ideal.mem_bot] at this
    rw [this, map_zero]
  obtain ⟨w, hw, k, hk⟩ := exists_shearSubst_residue_coeff_ne_zero (R := κ) f hfm
  let α : FormalPowerSeriesRing κ (m + 1) →+* FormalPowerSeriesRing κ (m + 1) := (MvPowerSeries.substAlgHom (hasSubst_shearSubst (R := κ) hw)).toRingHom
  let β : FormalPowerSeriesRing κ (m + 1) →+* FormalPowerSeriesRing κ (m + 1) := (MvPowerSeries.substAlgHom (hasSubst_shearSubstInv (R := κ) hw)).toRingHom
  have hα : ∀ x, α x = MvPowerSeries.subst (shearSubst (R := κ) w) x := fun x => by
    simp [α, MvPowerSeries.coe_substAlgHom]
  have hβ : ∀ x, β x = MvPowerSeries.subst (shearSubstInv (R := κ) w) x := fun x => by
    simp [β, MvPowerSeries.coe_substAlgHom]
  have hβα : ∀ x, β (α x) = x := fun x => by rw [hα, hβ]; exact subst_shearSubstInv_subst_shearSubst hw x
  refine weakJacobianConditionAt_of_leftInverse (fun i : Fin (m + 1) => mvPowerSeriesPDeriv κ i) (fun i : Fin (m + 1) => mvPowerSeriesPDeriv κ i) α β hβα
    (fun l => ?_) P ?_
  · obtain ⟨c, hc⟩ := pderiv_subst_shearSubst (κ := κ) w hw l
    exact ⟨c, fun x => by simp only [mvPowerSeriesPDeriv_apply, hα]; exact hc x⟩
  · have : (P.comap β).IsPrime := Ideal.comap_isPrime _ _
    refine weakJacobianConditionAt_mvPowerSeriesPDeriv_of_coeff_ne_zero κ m h _ (α f) (by rw [Ideal.mem_comap, hβα]; exact hfP) k ?_
    rw [hα]
    intro h0; apply hk; rw [h0, map_zero]

theorem weakJacobianCondition_mvPowerSeriesPDeriv (m : ℕ) : WeakJacobianCondition (fun i : Fin m => mvPowerSeriesPDeriv κ i) := by
  induction m with
  | zero => exact weakJacobianCondition_mvPowerSeriesPDeriv_zero κ
  | succ m ih => exact weakJacobianCondition_mvPowerSeriesPDeriv_succ κ m ih

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.WeakJacobianCondition
