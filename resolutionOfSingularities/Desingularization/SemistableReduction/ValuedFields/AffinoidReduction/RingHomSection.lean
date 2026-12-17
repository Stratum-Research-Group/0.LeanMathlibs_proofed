import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.JacobianDeterminantGenerators
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.SubstitutionSupport
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.SupNormOfMaps
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.LayerAction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberBaseChange

section
variable {k Q : Type u} [Field k] [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] {p : ℕ}

lemma norm_symm (g : Q ≃ₐ[k] Q) (hg : Desingularization.SemistableReduction.RegularModels.HullDynamics.iso g) (x : Q) : ‖g.symm x‖ = ‖x‖ := by
  have h := hg (g.symm x)
  rw [AlgEquiv.apply_symm_apply] at h
  exact h.symm

theorem exists_ringHom_section (hTowerInvariant : towerInvariant k p) (hQ : LargeAction k Q) {j r : ℕ} (W : Fin j → series j Q)
    (hW : Desingularization.SemistableReduction.RegularModels.HullDynamics.IsTower p r W) (hWq : IsQuotient p W)
    (hiso : ∀ G : series j Q, IsBounded G → Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (subst W G : series j Q) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm G)
    (g : Q ≃ₐ[k] Q) (hg : Desingularization.SemistableReduction.RegularModels.HullDynamics.iso g) (σ0 : Fin j → series j Q) (hσ0 : Desingularization.SemistableReduction.RegularModels.HullDynamics.autIdentityComponent σ0)
    (Rel : (Fin j → Q) → (Fin j → Q) → Prop)
    (hsep : ∀ a a', IsInDomain a → IsInDomain a' → ((∀ m, evalAt a (W m) = evalAt a' (W m)) ↔ Rel a a'))
    (hconj : ∀ a a', IsInDomain a → IsInDomain a' → (Rel a a' ↔
      Rel (fun m => g.symm (evalAt a (σ0 m))) (fun m => g.symm (evalAt a' (σ0 m))))) :
    ∃ σ : Fin j → series j Q, IsAutomorphism σ ∧ (∀ i, constantCoeff (σ i) = 0) ∧
      ∀ i, subst W (σ i) = subst σ0 (map (g : Q →+* Q) (W i)) := by
  classical
  haveI : CompleteSpace Q := completeSpace_of_sphericallyComplete hQ.sph
  have hgi : ∀ x, ‖(g : Q →+* Q) x‖ = ‖x‖ := hg
  have hW0 : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (W m) ∧ constantCoeff (W m) = 0 := hWq.1
  have hWb : ∀ m, IsBounded (W m) := fun m => ⟨1, (hW0 m).1⟩
  have hWgb : ∀ m, IsBounded (map (g : Q →+* Q) (W m)) :=
    fun m => Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberExtension.isBounded_map _ hgi (hWb m)
  obtain ⟨ρ, hρ0, hρ1, hadm⟩ := isAdmissible_of_isAutomorphism hσ0.1
  set f : Fin j → series j Q := fun i => subst σ0 (map (g : Q →+* Q) (W i)) with hfdef
  have hf_eq : ∀ i, f i = comparison σ0 (map (g : Q →+* Q) (W i)) :=
    fun i => (comp_eq_subst hσ0.2 _).symm
  have hfb : ∀ i, IsBounded (f i) := fun i => by
    rw [hf_eq]; exact hasBoundedCoeffs_comp hadm hρ0 hρ1.le (hWgb i)
  have hev : ∀ a, IsInDomain a → ∀ i, evalAt a (f i) =
      g (evalAt (fun m => g.symm (evalAt a (σ0 m))) (W i)) := by
    intro a ha i
    obtain ⟨ρa, ha0, ha1, hρa⟩ := exists_radius ha
    have hadm' : IsAdmissible (max ρ ρa) σ0 := isAdmissible_mono hadm (le_max_left _ _)
    have hm1 : max ρ ρa < 1 := max_lt hρ1 ha1
    rw [hf_eq, evalAt_comp hadm' (le_max_of_le_left hρ0) hm1
      (fun m => (hρa m).trans (le_max_right _ _)) (hWgb i)]
    have hb : ∀ m, ‖g.symm (evalAt a (σ0 m))‖ < 1 := fun m => by
      rw [norm_symm g hg]
      exact (norm_evalAt_le hadm' (le_max_of_le_left hρ0) hm1.le
        (fun m => (hρa m).trans (le_max_right _ _)) m).trans_lt hm1
    have h := Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberExtension.evalAt_map (g : Q →+* Q) hgi hb (hWb i)
    simp only [RingHom.coe_coe, AlgEquiv.apply_symm_apply] at h
    exact h
  have hinD : ∀ a, IsInDomain a → IsInDomain fun m => g.symm (evalAt a (σ0 m)) := by
    intro a ha m
    obtain ⟨ρa, ha0, ha1, hρa⟩ := exists_radius ha
    have hadm' : IsAdmissible (max ρ ρa) σ0 := isAdmissible_mono hadm (le_max_left _ _)
    have hm1 : max ρ ρa < 1 := max_lt hρ1 ha1
    rw [norm_symm g hg]
    exact (norm_evalAt_le hadm' (le_max_of_le_left hρ0) hm1.le
      (fun m => (hρa m).trans (le_max_right _ _)) m).trans_lt hm1
  have hfib : ∀ i a a', IsInDomain a → IsInDomain a' → (∀ m, evalAt a (W m) = evalAt a' (W m)) →
      evalAt a (f i) = evalAt a' (f i) := by
    intro i a a' ha ha' hw
    have hR := (hconj a a' ha ha').1 ((hsep a a' ha ha').1 hw)
    have hw' := (hsep _ _ (hinD a ha) (hinD a' ha')).2 hR
    rw [hev a ha, hev a' ha', hw' i]
  choose σ hσb hσe using fun i => hTowerInvariant j Q r W hQ hW (f i) (hfb i) (hfib i)
  have hc0 : ∀ i, constantCoeff (σ i) = 0 := by
    intro i
    have e := congrArg constantCoeff (hσe i)
    rw [Desingularization.SemistableReduction.RegularModels.HullDynamics.DifferenceSignature.constantCoeff_subst (fun m => (hW0 m).2), hfdef] at e
    simp only at e
    rw [Desingularization.SemistableReduction.RegularModels.HullDynamics.DifferenceSignature.constantCoeff_subst hσ0.2, constantCoeff_map, (hW0 i).2,
      map_zero] at e
    exact e.symm
  have hint : ∀ i, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (σ i) := by
    intro i I
    have h1 : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (σ i) ≤ 1 := by
      rw [← hiso _ (hσb i), ← hσe i, hf_eq]
      refine (supNorm_comp_le hadm hρ0 hρ1.le (hWgb i)).trans ?_
      rw [Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberExtension.supNorm_map _ hgi]
      exact supNorm_le zero_le_one (hW0 i).1
    exact (norm_coeff_le_supNorm (hσb i) I).trans h1
  have hW1 : ∀ m, order 1 (W m) := fun m => order_eq_one_iff.2 (hW0 m).2
  have hσ01 : ∀ m, order 1 (σ0 m) := fun m => order_eq_one_iff.2 (hσ0.2 m)
  have hl1 : Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart (fun i => subst W (σ i)) = Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart σ * Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart W :=
    linearPart_subst σ W hW1
  have hl2 : Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart (fun i => subst σ0 (map (g : Q →+* Q) (W i))) =
      Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart (fun i => map (g : Q →+* Q) (W i)) * Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart σ0 := linearPart_subst _ σ0 hσ01
  have hl3 : Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart (fun i => map (g : Q →+* Q) (W i)) = g (Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart W) := by
    unfold Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart
    change _ = (g : Q →+* Q) _
    rw [RingHom.map_det]
    congr 1
  have hlσ0 : ‖Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart σ0‖ = 1 := by rw [← constantCoeff_jacobian]; exact hσ0.1.2
  have hlW : Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart W ≠ 0 := by rw [← constantCoeff_jacobian]; exact hWq.2.1.1
  have heq : Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart σ * Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart W = g (Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart W) * Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart σ0 := by
    rw [← hl1, ← hl3, ← hl2]
    congr 1
    funext i
    exact (hσe i).symm
  have hn := congrArg norm heq
  rw [norm_mul, norm_mul, hg, hlσ0, mul_one] at hn
  have hlσ : ‖Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart σ‖ = 1 := by
    have hpos : 0 < ‖Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart W‖ := norm_pos_iff.2 hlW
    nlinarith [hn, hpos]
  refine ⟨σ, ⟨fun m => ⟨hint m, by rw [hc0]; simp⟩, by rw [constantCoeff_jacobian]; exact hlσ⟩,
    hc0, fun i => ?_⟩
  exact (hσe i).symm

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.LayerAction
