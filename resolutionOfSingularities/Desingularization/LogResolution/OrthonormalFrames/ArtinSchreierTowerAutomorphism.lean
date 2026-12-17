import Desingularization.LogResolution.OrthonormalFrames.SubstitutionJacobian
import Desingularization.LogResolution.IsometricExtensions.SubstitutionOrder
import Desingularization.LogResolution.IsometricExtensions.SeriesBaseChange
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.PowerDecomposition
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem

section
variable {k Q : Type u} [Field k] [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] {p : ℕ}

lemma norm_symm_apply_of_isIsometric (g : Q ≃ₐ[k] Q) (hg : Desingularization.LogResolution.FiberSystems.IsIsometric g) (x : Q) : ‖g.symm x‖ = ‖x‖ := by
  have h := hg (g.symm x)
  rw [AlgEquiv.apply_symm_apply] at h
  exact h.symm

theorem exists_isPolydiscAutomorphism_subst_eq_of_isArtinSchreierTower (hTowerInvFactors : TowerInvariantFactors k p) (hQ : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q) {j r : ℕ} (W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q)
    (hW : Desingularization.LogResolution.FiberSystems.IsArtinSchreierTower p r W) (hWq : Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p W)
    (hiso : ∀ G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs G → Desingularization.NonarchimedeanAnalysis.supNorm (subst W G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) = Desingularization.NonarchimedeanAnalysis.supNorm G)
    (g : Q ≃ₐ[k] Q) (hg : Desingularization.LogResolution.FiberSystems.IsIsometric g) (σ0 : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (hσ0 : Desingularization.LogResolution.FiberSystems.IsAutFixingOrigin σ0)
    (Rel : (Fin j → Q) → (Fin j → Q) → Prop)
    (hsep : ∀ a a', Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' → ((∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (W m) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (W m)) ↔ Rel a a'))
    (hconj : ∀ a a', Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' → (Rel a a' ↔
      Rel (fun m => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum a (σ0 m))) (fun m => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum a' (σ0 m))))) :
    ∃ σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ ∧ (∀ i, constantCoeff (σ i) = 0) ∧
      ∀ i, subst W (σ i) = subst σ0 (map (g : Q →+* Q) (W i)) := by
  classical
  haveI : CompleteSpace Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hQ.sph
  have hgi : ∀ x, ‖(g : Q →+* Q) x‖ = ‖x‖ := hg
  have hW0 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (W m) ∧ constantCoeff (W m) = 0 := hWq.1
  have hWb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (W m) := fun m => ⟨1, (hW0 m).1⟩
  have hWgb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map (g : Q →+* Q) (W m)) :=
    fun m => Desingularization.LogResolution.FiberSystems.DeckSetTranslation.hasBoundedCoeffs_map _ hgi (hWb m)
  obtain ⟨ρ, hρ0, hρ1, hadm⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hσ0.1
  set f : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun i => subst σ0 (map (g : Q →+* Q) (W i)) with hfdef
  have hf_eq : ∀ i, f i = Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ0 (map (g : Q →+* Q) (W i)) := fun i => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hσ0.2 _).symm
  have hfb : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f i) := fun i => by rw [hf_eq]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hadm hρ0 hρ1.le (hWgb i)
  have hev : ∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → ∀ i, Desingularization.NonarchimedeanAnalysis.evalTsum a (f i) =
      g (Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum a (σ0 m))) (W i)) := by
    intro a ha i
    obtain ⟨ρa, ha0, ha1, hρa⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
    have hadm' : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst (max ρ ρa) σ0 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hadm (le_max_left _ _)
    have hm1 : max ρ ρa < 1 := max_lt hρ1 ha1
    rw [hf_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp hadm' (le_max_of_le_left hρ0) hm1 (fun m => (hρa m).trans (le_max_right _ _))
      (hWgb i)]
    have hb : ∀ m, ‖g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum a (σ0 m))‖ < 1 := fun m => by
      rw [norm_symm_apply_of_isIsometric g hg]
      exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_apply_le hadm' (le_max_of_le_left hρ0) hm1.le
        (fun m => (hρa m).trans (le_max_right _ _)) m).trans_lt hm1
    have := Desingularization.LogResolution.FiberSystems.DeckSetTranslation.evalTsum_map (g : Q →+* Q) hgi hb (hWb i)
    simp only [RingHom.coe_coe, AlgEquiv.apply_symm_apply] at this
    exact this
  have hinD : ∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum a (σ0 m)) := by
    intro a ha m
    obtain ⟨ρa, ha0, ha1, hρa⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
    have hadm' : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst (max ρ ρa) σ0 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hadm (le_max_left _ _)
    have hm1 : max ρ ρa < 1 := max_lt hρ1 ha1
    rw [norm_symm_apply_of_isIsometric g hg]
    exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_apply_le hadm' (le_max_of_le_left hρ0) hm1.le
      (fun m => (hρa m).trans (le_max_right _ _)) m).trans_lt hm1
  have hfib : ∀ i a a', Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' → (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (W m) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (W m)) →
      Desingularization.NonarchimedeanAnalysis.evalTsum a (f i) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (f i) := by
    intro i a a' ha ha' hw
    have hR := (hconj a a' ha ha').1 ((hsep a a' ha ha').1 hw)
    have hw' := (hsep _ _ (hinD a ha) (hinD a' ha')).2 hR
    rw [hev a ha, hev a' ha', hw' i]
  choose σ hσb hσe using fun i => hTowerInvFactors j Q r W hQ hW (f i) (hfb i) (hfib i)
  have hc0 : ∀ i, constantCoeff (σ i) = 0 := by
    intro i
    have e := congrArg constantCoeff (hσe i)
    rw [Desingularization.LogResolution.FiberSystems.PartialDerivativeLeibniz.constantCoeff_subst_of_constantCoeff_eq_zero (fun m => (hW0 m).2), hfdef] at e
    simp only at e
    rw [Desingularization.LogResolution.FiberSystems.PartialDerivativeLeibniz.constantCoeff_subst_of_constantCoeff_eq_zero hσ0.2, constantCoeff_map, (hW0 i).2, map_zero] at e
    exact e.symm
  have hint : ∀ i, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (σ i) := by
    intro i I
    have h1 : Desingularization.NonarchimedeanAnalysis.supNorm (σ i) ≤ 1 := by
      rw [← hiso _ (hσb i), ← hσe i, hf_eq]
      refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hadm hρ0 hρ1.le (hWgb i)).trans ?_
      rw [Desingularization.LogResolution.FiberSystems.DeckSetTranslation.supNorm_map _ hgi]
      exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one (hW0 i).1
    exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hσb i) I).trans h1
  have hW1 : ∀ m, Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem.HasOrderAtLeast 1 (W m) := fun m => Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem.hasOrderAtLeast_one_iff.2 (hW0 m).2
  have hσ01 : ∀ m, Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem.HasOrderAtLeast 1 (σ0 m) := fun m => Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem.hasOrderAtLeast_one_iff.2 (hσ0.2 m)
  have hl1 : Desingularization.LogResolution.FiberSystems.jacobianAtOrigin (fun i => subst W (σ i)) = Desingularization.LogResolution.FiberSystems.jacobianAtOrigin σ * Desingularization.LogResolution.FiberSystems.jacobianAtOrigin W := jacobianAtOrigin_subst σ W hW1
  have hl2 : Desingularization.LogResolution.FiberSystems.jacobianAtOrigin (fun i => subst σ0 (map (g : Q →+* Q) (W i))) =
      Desingularization.LogResolution.FiberSystems.jacobianAtOrigin (fun i => map (g : Q →+* Q) (W i)) * Desingularization.LogResolution.FiberSystems.jacobianAtOrigin σ0 := jacobianAtOrigin_subst _ σ0 hσ01
  have hl3 : Desingularization.LogResolution.FiberSystems.jacobianAtOrigin (fun i => map (g : Q →+* Q) (W i)) = g (Desingularization.LogResolution.FiberSystems.jacobianAtOrigin W) := by
    unfold Desingularization.LogResolution.FiberSystems.jacobianAtOrigin
    change _ = (g : Q →+* Q) _
    rw [RingHom.map_det]
    congr 1
  have hlσ0 : ‖Desingularization.LogResolution.FiberSystems.jacobianAtOrigin σ0‖ = 1 := by rw [← constantCoeff_jacobian]; exact hσ0.1.2
  have hlW : Desingularization.LogResolution.FiberSystems.jacobianAtOrigin W ≠ 0 := by rw [← constantCoeff_jacobian]; exact hWq.2.1.1
  have heq : Desingularization.LogResolution.FiberSystems.jacobianAtOrigin σ * Desingularization.LogResolution.FiberSystems.jacobianAtOrigin W = g (Desingularization.LogResolution.FiberSystems.jacobianAtOrigin W) * Desingularization.LogResolution.FiberSystems.jacobianAtOrigin σ0 := by
    rw [← hl1, ← hl3, ← hl2]
    congr 1
    funext i
    exact (hσe i).symm
  have hn := congrArg norm heq
  rw [norm_mul, norm_mul, hg, hlσ0, mul_one] at hn
  have hlσ : ‖Desingularization.LogResolution.FiberSystems.jacobianAtOrigin σ‖ = 1 := by
    have hpos : 0 < ‖Desingularization.LogResolution.FiberSystems.jacobianAtOrigin W‖ := norm_pos_iff.2 hlW
    nlinarith [hn, hpos]
  refine ⟨σ, ⟨fun m => ⟨hint m, by rw [hc0]; simp⟩, by rw [constantCoeff_jacobian]; exact hlσ⟩, hc0, fun i => ?_⟩
  exact (hσe i).symm

end

end Desingularization.LogResolution.DeckTransformations.PowerDecomposition
