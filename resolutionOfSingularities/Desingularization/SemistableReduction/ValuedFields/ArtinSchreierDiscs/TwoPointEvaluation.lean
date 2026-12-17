import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.EvaluationLipschitz
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ProperFlowConditions
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.TwistedTowers
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.FlowPushforward
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.AdmissibleAutomorphism
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.AdmissibleSeriesMaps
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.Rescaling
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.UniversalSplitting Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics.ConstantDisplacement

lemma coeff_shift_eq {J : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]
    {β : Fin J → series J Q} (hβ : ∀ m, IsBounded (β m)) {g : Q ≃+* Q} (hg : ∀ x, ‖g x‖ = ‖x‖)
    {τ : Fin J → series J Q} (hτ : IsAutomorphism τ) (hcmp : ∀ m, comparison τ (β m) = map (g : Q →+* Q) (β m))
    {A B : Fin J → Q} (hA0 : ∀ m, constantCoeff (τ m) = A m) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hA : ∀ m, ‖A m‖ ≤ ρ) (hB : ∀ m, ‖B m‖ ≤ ρ) (c : Fin J → Q)
    (hBA : ∀ m, evalAt B (β m) = evalAt A (β m) - c m) :
    ∃ y : Fin J → Q, (∀ m, ‖y m‖ ≤ ρ) ∧ ∀ m, evalAt y (β m) = constantCoeff (β m) - g.symm (c m) := by
  obtain ⟨σ', hσ, hτσ, hστ⟩ := SeriesComposition.isAutomorphism_inv hτ
  have hAD : IsInDomain A := fun m => (hA m).trans_lt hρ1
  have hBD : IsInDomain B := fun m => (hB m).trans_lt hρ1
  have hτA : point τ 0 = A := by rw [point_zero]; funext m; exact hA0 m
  set x : Fin J → Q := point σ' B with hx
  have hσA : point σ' A = 0 := by
    funext m
    rw [← hτA]
    show evalAt (point τ 0) (σ' m) = 0
    rw [← eval_comp (admissible_of_isAutomorphism hτ) zero_mem_disk (isBounded_of_isIntegral (hσ.1 m).1), hτσ m, SeriesComposition.eval_X]
    rfl
  have hxn : ∀ m, ‖x m‖ ≤ ρ := by
    intro m
    have h := Rescaling.norm_evalAt_sub_evalAt_le (hσ.1 m).1 hBD hAD hρ0
      (fun l => by
        rw [sub_eq_add_neg]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hB l) (by rw [norm_neg]; exact hA l))) (f := σ' m)
    have h2 : evalAt A (σ' m) = 0 := congrFun hσA m
    rw [h2, sub_zero] at h
    exact h
  have hxD : IsInDomain x := fun m => (hxn m).trans_lt hρ1
  have hτx : point τ x = B := by
    funext m
    show evalAt x (τ m) = B m
    rw [hx, ← eval_comp (admissible_of_isAutomorphism hσ) hBD (isBounded_of_isIntegral (hτ.1 m).1), hστ m, SeriesComposition.eval_X]
  refine ⟨fun m => g.symm (x m), fun m => by rw [series_symm g hg]; exact hxn m, fun m => ?_⟩
  have e1 : evalAt x (map (g : Q →+* Q) (β m)) = evalAt B (β m) := by
    rw [← hcmp m, eval_comp (admissible_of_isAutomorphism hτ) hxD (hβ m), hτx]
  have e2 : evalAt A (β m) = g (constantCoeff (β m)) := by
    rw [← hτA, ← eval_comp (admissible_of_isAutomorphism hτ) zero_mem_disk (hβ m), hcmp m, eval_zero_point, constantCoeff_map]
    rfl
  have e3 := eval_map g.symm (series_symm g hg) x (map (g : Q →+* Q) (β m))
  rw [map_symm_map] at e3
  rw [e3, e1, hBA m, e2, map_sub, RingEquiv.symm_apply_apply]

theorem eval_eq_of_two_points {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hPr : IsProper k) (hFI : InjectiveOfFlat k p) (hHF : IsFlatMorphism k p) (hHomsAgreeOnBase : HomsAgreeOnBase k p)
    {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (v : Valuation K NNReal) (η : K →ₐ[k] P) (n : ℕ) (t : Fin n → K) (s j : ℕ) (hj : j + 1 ≤ n)
    (hv : ∀ g, ‖η g‖ = v g) (fr : Frame k p v t s) (hs : s ≤ j) (Y : ChartDatum p η t (j + 1) hj .flat)
    (W : FlowDatum Y) (E : FieldExtensionData k P) {ρ : ℝ} (hρ : ρ < 1) :
    ∃ r' : ℝ, r' < 1 ∧ ∀ (A B : Fin (j + 1) → E.Q) (F : E.Q), (∀ m, ‖A m‖ ≤ ρ) → (∀ m, ‖B m‖ ≤ ρ) →
      ‖F‖ < 1 → (∀ m, evalAt B (map (E.i : P →+* E.Q) (Y.β' m)) =
        evalAt A (map (E.i : P →+* E.Q) (Y.β' m)) - if m = Fin.last j then E.i (W.lam : P) * F else 0) →
      ‖F‖ ≤ r' := by
  classical
  have : CompleteSpace E.Q := SeriesComposition.completeSpace_of_sphericallyComplete E.big.sph
  set lam' : E.Q := E.i (W.lam : P) with hlam'
  have hlam0 : lam' ≠ 0 := by
    intro h0
    have := E.iso (W.lam : P)
    rw [← hlam', h0, norm_zero] at this
    exact W.lam_mem.2 (by exact_mod_cast norm_eq_zero.1 this.symm)
  have hbig : LargeAction k P := Y.T.big
  obtain ⟨-, hBc, -⟩ := hHomsAgreeOnBase K P v η fr.vff fr.thick hv n t (j + 1) hj Y.S hbig fr.sep
  obtain ⟨hjac, hinj⟩ := hFI K P v η fr.vff fr.thick hv n t (j + 1) hj Y.S Y.w Y.β' hbig hBc Y.st
  have hHA : AllHomsAgree k Y.β' ∅ :=
    hHF K P v η fr.vff fr.thick hv n t (j + 1) hj Y.S hbig fr.sep Y.w Y.β' Y.st
  set β : Fin (j + 1) → series (j + 1) E.Q := fun m => map (E.i : P →+* E.Q) (Y.β' m) with hβdef
  have hβB : ∀ m, IsBounded (β m) := fun m => LinearSubstitution.hasBoundedCoeffs_map _ E.iso (Y.st.fac m).1
  have hnotOver : ¬ LiesOver (fun m => map (E.i : P →+* E.Q) (W.φ m)) := by
    rintro ⟨R, ρ', hR, hρ', hbnd⟩
    refine W.max ⟨R, ρ', hR, hρ', fun i m hm => ?_⟩
    have h1 := hbnd i m
    simp only [coeff_map, AlgHom.coe_toRingHom, E.iso] at h1
    have h2 := W.φ_eq i m 0 hm
    rw [Finsupp.mapDomain_zero, add_zero, coeff_zero_eq_constantCoeff_apply, Y.tay'_c] at h2
    rw [h2] at h1
    exact h1
  have hinj' : ∀ (E' : FieldExtensionData k E.Q) (a a' : Fin (j + 1) → E'.Q), IsInDomain a → IsInDomain a' →
      (∀ m, evalAt a (map (E'.i : E.Q →+* E'.Q) (β m)) = evalAt a' (map (E'.i : E.Q →+* E'.Q) (β m))) →
      a = a' := by
    intro E' a a' ha ha' h
    let E2 : FieldExtensionData k P := FieldExtensionData.mk E'.Q E'.big (E'.i.comp E.i)
      (fun x => by simp only [AlgHom.comp_apply, E'.iso, E.iso])
    exact hinj E2 a a' ha ha' fun m => h m
  set ρ0 := max ρ 0 with hρ0def
  have hρ0 : 0 ≤ ρ0 := le_max_right _ _
  have hρ1 : ρ0 < 1 := max_lt hρ zero_lt_one
  obtain ⟨r, hr1, hr⟩ := hPr E.Q (j + 1) β (Fin.last j) lam' (fun m => map (E.i : P →+* E.Q) (W.φ m))
    E.big hlam0 hβB (LinearSubstitution.map_jacobian_norm_eq_const _ E.iso hjac) hinj'
    (LinearSubstitution.isFlow_map _ E.iso W.flow) hnotOver ρ0 hρ1
  refine ⟨r, hr1, fun A B F hA hB hF hAB => ?_⟩
  have hA' : ∀ m, ‖A m‖ ≤ ρ0 := fun m => (hA m).trans (le_max_left _ _)
  have hB' : ∀ m, ‖B m‖ ≤ ρ0 := fun m => (hB m).trans (le_max_left _ _)
  have hAD : IsInDomain A := fun m => (hA' m).trans_lt hρ1
  obtain ⟨g, τ, hτ0, hg, hτ, hcmp, -⟩ := hHA E.Q (E.i : P →+* E.Q) E.big E.iso A hAD
  obtain ⟨y, hy, hyeq⟩ := coeff_shift_eq hβB hg hτ hcmp hτ0 hρ0 hρ1 hA' hB'
    (fun m => if m = Fin.last j then lam' * F else 0) hAB
  set b : E.Q := -(g.symm (lam' * F)) / lam' with hb
  have hnb : ‖b‖ = ‖F‖ := by
    have hl : ‖lam'‖ ≠ 0 := norm_ne_zero_iff.2 hlam0
    rw [hb, norm_div, norm_neg, series_symm g hg, norm_mul, mul_div_cancel_left₀ _ hl]
  rw [← hnb]
  refine hr b y (by rw [hnb]; exact hF) hy fun m => ?_
  rw [hyeq m]
  by_cases hm : m = Fin.last j
  · rw [if_pos hm, if_pos hm, hb, mul_div_cancel₀ _ hlam0, sub_eq_add_neg]
  · rw [if_neg hm, if_neg hm, map_zero, sub_zero, add_zero]

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.Rescaling
