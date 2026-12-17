import Desingularization.LogResolution.IsometricExtensions.TaylorSubConst
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.QuotientPolydiscHomogeneity

section
variable {j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]

lemma constantCoeff_eq_zero_of_isAdmissibleSubst_zero {V : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (h : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 V) (m : Fin j) : constantCoeff (V m) = 0 :=
  norm_le_zero_iff.1 (h m).2

lemma isAdmissibleSubst_of_isAdmissibleSubst_zero {ρ : ℝ} (hρ0 : 0 ≤ ρ) {V : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (h : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 V) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ V :=
  fun m => ⟨(h m).1, (h m).2.trans hρ0⟩

lemma comp_eq_subst_of_isAdmissibleSubst_zero {V : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (h : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 V) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) : Desingularization.NonarchimedeanAnalysis.Polydisc.comp V f = subst V f :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (constantCoeff_eq_zero_of_isAdmissibleSubst_zero h) f

lemma constantCoeff_comp_of_isAdmissibleSubst_zero {V : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (h : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 V) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp V f) = constantCoeff f := by
  rw [constantCoeff_comp h le_rfl zero_lt_one hf]
  have hz : (fun m => constantCoeff (V m)) = fun _ => (0 : Q) := funext (constantCoeff_eq_zero_of_isAdmissibleSubst_zero h)
  rw [hz, evalTsum_zero]

lemma eq_of_subst_eq_of_supNorm_subst_eq {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hW : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 W)
    (hsup : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → Desingularization.NonarchimedeanAnalysis.supNorm (subst W g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) = Desingularization.NonarchimedeanAnalysis.supNorm g) {x y : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hx : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs x)
    (hy : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs y) (h : (subst W x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) = subst W y) : x = y := by
  have hs : (subst W (x - y) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) = 0 := by
    rw [subst_sub (hasSubst_of_constantCoeff_zero (constantCoeff_eq_zero_of_isAdmissibleSubst_zero hW)), h, sub_self]
  have key := hsup _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hx hy)
  rw [hs, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero] at key
  exact sub_eq_zero.1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hx hy) key.symm)

lemma norm_constantCoeff_comp_le_of_isAdmissibleSubst_zero {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {τ V : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q}
    (hτA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hV : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 V) (a : Fin j) : ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (V a))‖ ≤ ρ := by
  rw [constantCoeff_comp hτA hρ0 hρ1 ((isAdmissibleSubst_of_isAdmissibleSubst_zero hρ0 hV).hasBoundedCoeffs a)]
  have hfil : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsCoeffBoundedPow ρ 1 1 (V a) := by
    intro J
    by_cases hJ : J = 0
    · subst hJ
      rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_eq_zero_of_isAdmissibleSubst_zero hV a, norm_zero]
      positivity
    · have hd : 1 - J.degree = 0 := by
        have hne : J.degree ≠ 0 := fun h => hJ ((Finsupp.degree_eq_zero_iff J).1 h)
        omega
      rw [hd, pow_zero, mul_one]
      exact (hV a).1 J
  have key := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_of_isCoeffBoundedPow hρ0 hρ1.le (fun m => (hτA m).2) zero_le_one hfil
  simpa using key

theorem exists_isPolydiscAutomorphism_comp_eq_of_subst {V Wt τ B' T : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hV : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 V) (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) (hWt : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 Wt)
    (hsup : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → Desingularization.NonarchimedeanAnalysis.supNorm (subst Wt g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) = Desingularization.NonarchimedeanAnalysis.supNorm g) (hjW : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian Wt) ≠ 0)
    (hinv : ∀ a, ∃ h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs h ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (V a) = subst Wt h)
    (hjac : ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian V))‖ = ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian Wt)‖)
    (hB' : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (B' m)) (hT : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (T m))
    (hB : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp V (B' m)) = subst Wt (T m)) :
    ∃ τ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ' ∧ (∀ m, constantCoeff (τ' m) = constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (V m))) ∧
      ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ' (B' m) = T m := by
  choose τ' hτ'b hτ'e using hinv
  obtain ⟨ρ, hρ0, hρ1, hτA⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hτ
  have hVρ := isAdmissibleSubst_of_isAdmissibleSubst_zero hρ0 hV
  have hint : ∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τ' a) := by
    intro a
    have h1 : Desingularization.NonarchimedeanAnalysis.supNorm (τ' a) = Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (V a)) := by rw [hτ'e, hsup _ (hτ'b a)]
    have h2 : Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (V a)) ≤ 1 :=
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hτA hρ0 hρ1.le (hVρ.hasBoundedCoeffs a)).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one (hV a).1)
    exact fun I => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hτ'b a) I).trans (h1 ▸ h2)
  have hc : ∀ a, constantCoeff (τ' a) = constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (V a)) := by
    intro a
    rw [hτ'e, ← comp_eq_subst_of_isAdmissibleSubst_zero hWt, constantCoeff_comp_of_isAdmissibleSubst_zero hWt (hτ'b a)]
  have hjeq : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian V) * Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian τ = Desingularization.NonarchimedeanAnalysis.Polydisc.comp Wt (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian τ') * Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian Wt := by
    rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.jacobian_comp hτA hVρ hρ0 hρ1, ← jacobian_comp (isAdmissibleSubst_of_isAdmissibleSubst_zero hρ0 hWt) hτ'b hρ0 hρ1]
    congr 1
    funext a
    rw [comp_eq_subst_of_isAdmissibleSubst_zero hWt, ← hτ'e]
  have hjτ' : ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian τ')‖ = 1 := by
    have key := congrArg (fun x => ‖constantCoeff x‖) hjeq
    simp only [map_mul, norm_mul] at key
    rw [hjac, hτ.2, mul_one, constantCoeff_comp_of_isAdmissibleSubst_zero hWt (hasBoundedCoeffs_jacobian hτ'b)] at key
    have hpos : 0 < ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian Wt)‖ := norm_pos_iff.2 hjW
    have h2 : (‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian τ')‖ - 1) * ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian Wt)‖ = 0 := by
      rw [sub_mul, one_mul]
      linarith
    rcases mul_eq_zero.1 h2 with h | h
    · linarith
    · exact absurd h hpos.ne'
  have hτ'A : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ' := ⟨fun a => ⟨hint a, by
    rw [hc]
    exact (norm_constantCoeff_comp_le_of_isAdmissibleSubst_zero hρ0 hρ1 hτA hV a).trans_lt hρ1⟩, hjτ'⟩
  refine ⟨τ', hτ'A, hc, fun m => ?_⟩
  obtain ⟨ρ', hρ'0, hρ'1, hτ'A'⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hτ'A
  have hr0 : 0 ≤ max ρ ρ' := le_max_of_le_left hρ0
  have hr1 : max ρ ρ' < 1 := max_lt hρ1 hρ'1
  apply eq_of_subst_eq_of_supNorm_subst_eq hWt hsup (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hτ'A' hρ'0 hρ'1.le (hB' m)) (hT m)
  rw [← hB, ← comp_eq_subst_of_isAdmissibleSubst_zero hWt,
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp (isAdmissibleSubst_of_isAdmissibleSubst_zero hr0 hWt) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hτ'A' (le_max_right ρ ρ')) hr0 hr1 (hB' m),
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hτA (le_max_left ρ ρ')) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hVρ (le_max_left ρ ρ')) hr0 hr1 (hB' m)]
  congr 1
  funext a
  rw [comp_eq_subst_of_isAdmissibleSubst_zero hWt, ← hτ'e]

theorem hasConstantNorm_jacobian_of_eq_subst {β β' w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hβ' : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β' m)) (hw : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 w)
    (hwq : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian w)) (hsup : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → Desingularization.NonarchimedeanAnalysis.supNorm (subst w g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) = Desingularization.NonarchimedeanAnalysis.supNorm g)
    (hβeq : ∀ m, β m = subst w (β' m)) (hjβ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β') := by
  have hfun : β = fun a => Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (β' a) := funext fun a => by rw [hβeq, comp_eq_subst_of_isAdmissibleSubst_zero hw]
  have hj : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β = Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β') * Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian w := by
    rw [hfun]
    exact jacobian_comp (isAdmissibleSubst_of_isAdmissibleSubst_zero le_rfl hw) hβ' le_rfl zero_lt_one
  have hb' : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β') := hasBoundedCoeffs_jacobian hβ'
  have hbc : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β')) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp (isAdmissibleSubst_of_isAdmissibleSubst_zero le_rfl hw) le_rfl zero_le_one hb'
  have hs1 : Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β) = Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β') * ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian w)‖ := by
    rw [hj, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul hbc ⟨_, hwq.2⟩, comp_eq_subst_of_isAdmissibleSubst_zero hw, hsup _ hb', supNorm_of_hasConstantNorm hwq]
  have hc1 : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β) = constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β') * constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian w) := by
    rw [hj, map_mul, constantCoeff_comp_of_isAdmissibleSubst_zero hw hb']
  have hpos : 0 < ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian w)‖ := norm_pos_iff.2 hwq.1
  have hne : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β') ≠ 0 := by
    intro h
    apply hjβ.1
    rw [hc1, h, zero_mul]
  have heq : Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β') = ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β')‖ := by
    have h := supNorm_of_hasConstantNorm hjβ
    rw [hs1, hc1, norm_mul] at h
    exact mul_right_cancel₀ hpos.ne' h
  exact ⟨hne, fun I => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hb' I).trans heq.le⟩

end
end Desingularization.LogResolution.FiberSystems.QuotientPolydiscHomogeneity
