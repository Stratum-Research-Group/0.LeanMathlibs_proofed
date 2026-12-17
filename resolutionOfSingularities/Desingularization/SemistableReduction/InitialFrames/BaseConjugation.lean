import Desingularization.SemistableReduction.InitialFrames.FiberSumSupNorm
open MvPowerSeries

universe u

namespace Desingularization.SemistableReduction.AffinoidFrames.FiberConjugation
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {k : Type u} [Field k] {L Q : Type u} [Field L] [Algebra k L] [NormedField Q]
  [IsUltrametricDist Q] [Algebra k Q] {n j : ℕ}

lemma extendVars_fiberCoeff_zero (hj : j ≤ n) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q} (hf : Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} f) :
    AffinoidFrames.extendVars hj (AffinoidFrames.frameCoeff hj f 0) = f := by
  rw [ArtinSchreierDiscs.BaseChangeJacobian.extendVars_eq_rename, ArtinSchreierDiscs.BaseChangeJacobian.fiberCoeff_zero_eq_killCompl_baseEmbedding, ArtinSchreierDiscs.BaseChangeJacobian.rename_restrictToRange_of_vars_lt hj hf]

lemma map_extendVars (hj : j ≤ n) (g : Q →+* Q) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) : map g (AffinoidFrames.extendVars hj f) = AffinoidFrames.extendVars hj (map g f) := by
  unfold AffinoidFrames.extendVars
  rw [map_subst (hasSubst_of_constantCoeff_zero fun m => constantCoeff_X _)]
  congr 1
  funext m
  rw [map_X]

theorem isAutFixingOrigin_and_exists_base_conj (hj : j ≤ n) (Φ Φ' : L →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) (b : Desingularization.NonarchimedeanAnalysis.FinBelow n j → L) (t : Fin n → L)
    (ht : ∀ m : Fin j, t (Fin.castLE hj m) = b ⟨Fin.castLE hj m, m.2⟩)
    (hb : ∀ m, Desingularization.NonarchimedeanAnalysis.VarsSubset {m' : Fin n | (m' : ℕ) < j} (Φ (b m)))
    (hb' : ∀ m, Desingularization.NonarchimedeanAnalysis.VarsSubset {m' : Fin n | (m' : ℕ) < j} (Φ' (b m)))
    (g : Q ≃ₐ[k] Q) (hg : IsIsometric g) (τ τ₂ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q)
    (hτ : ∀ m, CoeffsNormLeOne (τ m) ∧ constantCoeff (τ m) = 0) (hτ₂ : ∀ m, CoeffsNormLeOne (τ₂ m) ∧ constantCoeff (τ₂ m) = 0)
    (heq : ∀ h, Φ' h = subst τ (map (g : Q →+* Q) (Φ h)))
    (heq₂ : ∀ h, Φ h = subst τ₂ (map (g.symm : Q →+* Q) (Φ' h)))
    (hlin : jacobianAtOrigin (fun a => Φ (t a)) ≠ 0) (hlin' : jacobianAtOrigin (fun a => Φ' (t a)) ≠ 0) :
    IsAutFixingOrigin τ ∧ ∃ σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, IsAutFixingOrigin σ ∧ (∀ m, τ (Fin.castLE hj m) = AffinoidFrames.extendVars hj (σ m)) ∧
      ∀ m : Fin j, AffinoidFrames.frameCoeff hj (Φ' (b ⟨Fin.castLE hj m, m.2⟩)) 0 =
        subst σ (map (g : Q →+* Q) (AffinoidFrames.frameCoeff hj (Φ (b ⟨Fin.castLE hj m, m.2⟩)) 0)) := by
  have hc := subst_map_subst_eq_X g (fun a => Φ' (t a)) hlin' τ τ₂ (fun m => (hτ m).2) (fun m => (hτ₂ m).2)
    (fun a => Φ (t a)) (fun a => heq _) (fun a => heq₂ _)
  have hA : IsAutFixingOrigin τ :=
    isAutFixingOrigin_of_subst_eq_X hτ (fun m => ⟨coeffsNormLeOne_map g hg (hτ₂ m).1, constantCoeff_map_eq_zero g (hτ₂ m).2⟩) hc
  refine ⟨hA, ?_⟩
  have hτd : ‖(linearPartMatrix τ).det‖ = 1 := by
    rw [← constantCoeff_jac_eq_det_linearPartMatrix]
    exact hA.1.2
  set β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q :=
    fun m => map (g : Q →+* Q) (AffinoidFrames.frameCoeff hj (Φ (b ⟨Fin.castLE hj m, m.2⟩)) 0)
  set β' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun m => AffinoidFrames.frameCoeff hj (Φ' (b ⟨Fin.castLE hj m, m.2⟩)) 0
  have hFG : ∀ m, (fun a => map (g : Q →+* Q) (Φ (t a))) (Fin.castLE hj m) = AffinoidFrames.extendVars hj (β m) := by
    intro m
    simp only [β]
    rw [← map_extendVars, extendVars_fiberCoeff_zero hj (hb _), ht]
  obtain ⟨d, hd, -⟩ := exists_det_linearPartMatrix_eq_mul hj (fun a => map (g : Q →+* Q) (Φ (t a))) β hFG
  have hβ : (linearPartMatrix β).det ≠ 0 := by
    intro h0
    have hdet : (linearPartMatrix fun a => map (g : Q →+* Q) (Φ (t a))).det = g (jacobianAtOrigin fun a => Φ (t a)) := by
      rw [jacobianAtOrigin]
      show _ = (g : Q →+* Q) _
      rw [RingHom.map_det]
      rfl
    rw [hdet, h0, zero_mul] at hd
    exact hlin ((map_eq_zero_iff g g.injective).1 hd)
  have h : ∀ a, AffinoidFrames.extendVars hj (β' a) = subst τ (AffinoidFrames.extendVars hj (β a)) := by
    intro a
    simp only [β, β']
    rw [extendVars_fiberCoeff_zero hj (hb' _), ← map_extendVars, extendVars_fiberCoeff_zero hj (hb _), heq]
  obtain ⟨σ, hσ, hτσ, hσβ⟩ := exists_base_subst_of_extendVars hj τ hτ hτd β β' hβ h
  exact ⟨σ, hσ, hτσ, hσβ⟩

end Desingularization.SemistableReduction.AffinoidFrames.FiberConjugation
