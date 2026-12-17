import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.BlockNormConjugation
open MvPowerSeries

universe u

namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ConjugacyPartitions
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

variable {k : Type u} [Field k] {L Q : Type u} [Field L] [Algebra k L] [NormedField Q]
  [IsUltrametricDist Q] [Algebra k Q] {n j : ℕ}

lemma lift_coeffVector_zero (hj : j ≤ n) {f : series n Q} (hf : SupportedIn {m : Fin n | (m : ℕ) < j} f) :
    AffineSemistableModels.chartLift hj (AffineSemistableModels.coordinateValuation hj f 0) = f := by
  rw [UniversalSplitting.JacobianInverse.lift_eq, UniversalSplitting.JacobianInverse.valuationCoeff_zero, UniversalSplitting.JacobianInverse.rename_restrictToVars hj hf]

lemma map_lift (hj : j ≤ n) (g : Q →+* Q) (f : series j Q) : map g (AffineSemistableModels.chartLift hj f) = AffineSemistableModels.chartLift hj (map g f) := by
  unfold AffineSemistableModels.chartLift
  rw [map_subst (hasSubst_of_constantCoeff_zero fun m => constantCoeff_X _)]
  congr 1
  funext m
  rw [map_X]

theorem norm_le_half (hj : j ≤ n) (Φ Φ' : L →ₐ[k] series n Q) (b : basisSet n j → L) (t : Fin n → L)
    (ht : ∀ m : Fin j, t (Fin.castLE hj m) = b ⟨Fin.castLE hj m, m.2⟩)
    (hb : ∀ m, SupportedIn {m' : Fin n | (m' : ℕ) < j} (Φ (b m)))
    (hb' : ∀ m, SupportedIn {m' : Fin n | (m' : ℕ) < j} (Φ' (b m)))
    (g : Q ≃ₐ[k] Q) (hg : iso g) (τ τ₂ : Fin n → series n Q)
    (hτ : ∀ m, IntegralityCondition (τ m) ∧ constantCoeff (τ m) = 0) (hτ₂ : ∀ m, IntegralityCondition (τ₂ m) ∧ constantCoeff (τ₂ m) = 0)
    (heq : ∀ h, Φ' h = subst τ (map (g : Q →+* Q) (Φ h)))
    (heq₂ : ∀ h, Φ h = subst τ₂ (map (g.symm : Q →+* Q) (Φ' h)))
    (hlin : linearPart (fun a => Φ (t a)) ≠ 0) (hlin' : linearPart (fun a => Φ' (t a)) ≠ 0) :
    autIdentityComponent τ ∧ ∃ σ : Fin j → series j Q, autIdentityComponent σ ∧ (∀ m, τ (Fin.castLE hj m) = AffineSemistableModels.chartLift hj (σ m)) ∧
      ∀ m : Fin j, AffineSemistableModels.coordinateValuation hj (Φ' (b ⟨Fin.castLE hj m, m.2⟩)) 0 =
        subst σ (map (g : Q →+* Q) (AffineSemistableModels.coordinateValuation hj (Φ (b ⟨Fin.castLE hj m, m.2⟩)) 0)) := by
  have hc := comp_eq_X g (fun a => Φ' (t a)) hlin' τ τ₂ (fun m => (hτ m).2) (fun m => (hτ₂ m).2)
    (fun a => Φ (t a)) (fun a => heq _) (fun a => heq₂ _)
  have hA : autIdentityComponent τ := isAutomorphism_of_comp hτ (fun m => ⟨isIntegral_map g hg (hτ₂ m).1, constantCoeff_map g (hτ₂ m).2⟩) hc
  refine ⟨hA, ?_⟩
  have hτd : ‖(linearMap τ).det‖ = 1 := by rw [← constantCoeff_jacobian]; exact hA.1.2
  set β : Fin j → series j Q := fun m => map (g : Q →+* Q) (AffineSemistableModels.coordinateValuation hj (Φ (b ⟨Fin.castLE hj m, m.2⟩)) 0)
  set β' : Fin j → series j Q := fun m => AffineSemistableModels.coordinateValuation hj (Φ' (b ⟨Fin.castLE hj m, m.2⟩)) 0
  have hFG : ∀ m, (fun a => map (g : Q →+* Q) (Φ (t a))) (Fin.castLE hj m) = AffineSemistableModels.chartLift hj (β m) := by
    intro m
    simp only [β]
    rw [← map_lift, lift_coeffVector_zero hj (hb _), ht]
  obtain ⟨d, hd, -⟩ := det_linearPart_block hj (fun a => map (g : Q →+* Q) (Φ (t a))) β hFG
  have hβ : (linearMap β).det ≠ 0 := by
    intro h0
    have : (linearMap fun a => map (g : Q →+* Q) (Φ (t a))).det = g (linearPart fun a => Φ (t a)) := by
      rw [linearPart]
      show _ = (g : Q →+* Q) _
      rw [RingHom.map_det]
      rfl
    rw [this, h0, zero_mul] at hd
    exact hlin ((map_eq_zero_iff g g.injective).1 hd)
  have h : ∀ a, AffineSemistableModels.chartLift hj (β' a) = subst τ (AffineSemistableModels.chartLift hj (β a)) := by
    intro a
    simp only [β, β']
    rw [lift_coeffVector_zero hj (hb' _), ← map_lift, lift_coeffVector_zero hj (hb _), heq]
  obtain ⟨σ, hσ, hτσ, hσβ⟩ := base_automorphism hj τ hτ hτd β β' hβ h
  exact ⟨σ, hσ, hτσ, hσβ⟩

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ConjugacyPartitions
