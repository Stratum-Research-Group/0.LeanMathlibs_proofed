import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.ComposedExpansions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.BallGroupLawCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.BallGaussPointProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PushedValuationInvariant
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem isInvariantUnderEtaleBall_of_isGaussExtension (hWeightedBound : WeightedBoundProperties vk) (hSA : CoeffSpanProperties vk) (hPowerSeriesExtensionProperties : PowerSeriesExtensionProperties vk) (hGE : GaussExtensionProperties vk) :
    ∀ {K : Type u} [Field K] [Algebra k K] {K' : Type u} [Field K'] [Algebra k K'] {s : ℕ} (i : K →ₐ[k] K') (v : Fin s → K') (c : Fin s → ℝ) (η : SeminormPoint vk K) (η' : SeminormPoint vk K'), IsPurelyTranscendentalBy i v →
    (∀ a, 0 < c a) → IsGaussExtension i v c η η' → η.R = ⊤ → IsInvariantUnderEtaleBall η → IsInvariantUnderEtaleBall η' := by
  intro K _ _ K' _ _ s i v c η η' hV hc hG _ hball
  obtain ⟨n, q, x, ε, r, hr, hb, hfix⟩ := hball
  classical
  obtain ⟨qe, hqe, hqeE⟩ := (hGE.extM hV).1 q hb.1
  let ψ : K →ₐ[k] MvPowerSeries (Fin s) K' := (IsScalarTower.toAlgHom k K' (MvPowerSeries (Fin s) K')).comp i
  have hψ : ∀ f, ψ f = MvPowerSeries.C (i f) := fun f => by simp [ψ, MvPowerSeries.algebraMap_apply]
  obtain ⟨tor, htm, hti, htv⟩ := hPowerSeriesExtensionProperties.ext i v ψ (fun a => MvPowerSeries.C (v a) * (1 + X a)) hV.1 hV.2
    (fun f => by rw [hψ, constantCoeff_C]) (fun a => by simp)
  have hti' : ∀ f, tor (i f) = MvPowerSeries.C (i f) := fun f => by rw [hti, hψ]
  have hfe : IsInvariantUnderPolydisc η' (fun _ => r) qe :=
    (hGE.invariantWithRadius_iff q qe hV hG (fun a => (hc a).le) (fun _ => hr.le) hb.1 hqeE).2 hfix
  have hft : IsInvariantUnderUnitPolydisc η' tor := by
    refine hGE.tor tor hV hG (fun a => (hc a).le) hti' (fun a => ⟨1 + X a, ?_, by simp, htv a⟩)
    refine hasCoeffsIn_add (fun d => ?_) (hasCoeffsIn_X ⊥ a)
    rw [coeff_one]; split_ifs
    · exact (⊥ : Subalgebra vk.integer K').one_mem
    · exact (⊥ : Subalgebra vk.integer K').zero_mem
  obtain ⟨D, hD⟩ := hSA.exists_powerSeriesHom_compose qe tor
  have hDm : IsDeformationMap D := fun f => by rw [hD]; exact hSA.dbl_move hqe htm f
  let e : Fin n ⊕ Fin s ≃ Fin (n + s) := finSumFinEquiv
  let cX : Fin n ⊕ Fin s → MvPowerSeries (Fin (n + s)) K' := fun j => X (e j)
  have hcX0 : ∀ j, constantCoeff (cX j) = 0 := fun j => by simp [cX]
  have hcX : HasSubst cX := hasSubst_of_constantCoeff_zero hcX0
  let Q : PowerSeriesHom vk K' (Fin (n + s)) := ((substAlgHom hcX).restrictScalars k).comp D
  have hQ : ∀ f, Q f = subst cX (D f) := fun f => by simp [Q]
  have hr'0 : (0 : ℝ) ≤ min r 1 := le_min hr.le zero_le_one
  have hsub1 : ∀ y : K', ∀ j, subst cX (MvPowerSeries.C y * (1 + X j)) = MvPowerSeries.C y * (1 + X (e j)) := by
    intro y j
    rw [subst_mul hcX, subst_C, subst_add hcX, subst_X hcX, ← map_one (MvPowerSeries.C (σ := Fin n ⊕ Fin s) (R := K')),
      subst_C]
    simp [cX]
  have hsub2 : ∀ y : K', ∀ j, subst cX (MvPowerSeries.C y + X j) = MvPowerSeries.C y + X (e j) := by
    intro y j
    rw [subst_add hcX, subst_C, subst_X hcX]
  refine ⟨n + s, Q, fun j => Sum.elim (fun a => i (x a)) v (e.symm j), fun j => Sum.elim ε (fun _ => true) (e.symm j),
    min r 1, lt_min hr one_pos, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro f; rw [hQ, constantCoeff_subst_of_constantCoeff_eq_zero hcX hcX0, hDm f]
  · intro g
    have h1 := isSeparablyGenerated_sumElim_of_isPurelyTranscendentalBy i v x hV hb.2.1 g
    have hrg : Set.range (fun j => Sum.elim (fun a => i (x a)) v (e.symm j)) = Set.range (Sum.elim (fun a => i (x a)) v) := by
      ext y; constructor
      · rintro ⟨j, rfl⟩; exact ⟨_, rfl⟩
      · rintro ⟨j', rfl⟩; exact ⟨e j', by simp⟩
    rw [hrg]; exact h1
  · rw [trdeg_eq_add_of_isPurelyTranscendentalBy i v hV, hb.2.2.1]; simp
  · intro j
    obtain ⟨j', rfl⟩ := e.surjective j
    simp only [Equiv.symm_apply_apply]
    rcases j' with a | b
    · simp only [Sum.elim_inl]
      have hq := hb.2.2.2.1 a
      have hqa : qe (i (x a)) = MvPowerSeries.map (i : K →+* K') (q (x a)) := by
        ext d; rw [hqeE.1 (x a) d, coeff_map]; rfl
      rw [hQ, hD]
      split_ifs at hq ⊢ with he
      · have h1 : qe (i (x a)) = MvPowerSeries.C (i (x a)) * (1 + X a) := by
          rw [hqa, hq]; simp [map_C, map_X]
        rw [composeExpansions_eq_C_mul_one_add_X_inl qe tor _ a (hti' _) h1, hsub1, map_one, one_mul]
        simp [he]
      · have h1 : qe (i (x a)) = MvPowerSeries.C (i (x a)) + X a := by
          rw [hqa, hq]; simp [map_C, map_X]
        rw [composeExpansions_eq_C_add_X_inl qe tor _ a (hti' _) h1, hsub2, map_one, one_mul]
        simp [he]
    · simp only [Sum.elim_inr, if_true]
      rw [hQ, hD, composeExpansions_eq_C_mul_one_add_X_inr qe tor (v b) b (htv b) (hqeE.2 b), hsub1, map_one, one_mul]
  · intro j hj
    obtain ⟨j', rfl⟩ := e.surjective j
    simp only [Equiv.symm_apply_apply] at hj ⊢
    rcases j' with a | b
    · exact (map_ne_zero i).2 (hb.2.2.2.2 a hj)
    · exact hV.1.ne_zero b
  · intro f hf
    rw [hQ]
    have hρ : ∀ j : Fin n ⊕ Fin s, 0 ≤ Sum.elim (fun _ => r) (fun _ => (1 : ℝ)) j := by
      rintro (j | j)
      · exact hr.le
      · exact zero_le_one
    have b1 : IsBoundedOnPolydisc η' (Sum.elim (fun _ => r) (fun _ => (1 : ℝ))) (D f) (η'.v f) := by
      rw [hD]; exact hWeightedBound.double_of_fixes (fun _ => zero_le_one) hfe (hft f hf)
    refine hWeightedBound.subst hρ (fun _ => hr'0) b1 (fun j => ⟨hcX0 j, ?_⟩)
    refine hWeightedBound.mono ((hWeightedBound.const (w := η') (ρ := fun _ : Fin (n + s) => min r 1) (fun _ => hr'0)).2 (e j))
      (fun _ => ⟨hr'0, le_rfl⟩) ?_
    rcases j with a | b
    · exact min_le_left _ _
    · exact min_le_right _ _

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.BallGaussPointProperties
