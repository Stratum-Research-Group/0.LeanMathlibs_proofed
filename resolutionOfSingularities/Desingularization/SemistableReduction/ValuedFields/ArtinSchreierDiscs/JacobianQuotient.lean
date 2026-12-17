import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.PointwiseHom
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.IntegralJacobian
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.HullDynamics

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.JacobianInverse

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {p j : ℕ}

lemma evalAt_zero (f : GlobalFrames.series j P) : evalAt (fun _ => (0 : P)) f = constantCoeff f := by
  unfold evalAt
  rw [tsum_eq_single 0]
  · simp
  · intro I hI
    obtain ⟨m, hm⟩ : ∃ m, m ∈ I.support := by
      by_contra h
      push Not at h
      exact hI (Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem h))
    rw [Finsupp.prod, Finset.prod_eq_zero hm, mul_zero]
    rw [zero_pow (Finsupp.mem_support_iff.1 hm)]

lemma hasBoundedCoeffs_jacobian {F : Fin j → GlobalFrames.series j P} (hF : ∀ a, IsBounded (F a)) : IsBounded (GlobalFrames.jacobian F) :=
  hasBoundedCoeffs_det _ (fun a b => isBounded_pderiv (hF a) b)

lemma norm_constantCoeff_subst {w : Fin j → GlobalFrames.series j P} (hw : GlobalFrames.IsQuotient p w) {F : GlobalFrames.series j P}
    (hF : IsBounded F) (h : GlobalFrames.IsLocallyConstant (subst w F)) : GlobalFrames.IsLocallyConstant F := by
  obtain ⟨hw0, -, ⟨d, bas, hbas, hdec, horth⟩, -⟩ := hw
  have hw0' : ∀ m, constantCoeff (w m) = 0 := fun m => (hw0 m).2
  have hS : HasSubst w := hasSubst_of_constantCoeff_zero hw0'
  have hcc : constantCoeff (subst w F) = constantCoeff F := by
    rw [← comp_eq_subst hw0', constantCoeff_comp]
    simp only [hw0']
    exact evalAt_zero F
  obtain ⟨e, he, he1⟩ := hdec 1 hasBoundedCoeffs_one
  have hex : ∃ i, 1 ≤ supNorm (e i) := by
    by_contra hno
    push Not at hno
    have hsum : (1 : P) = ∑ i, constantCoeff (e i) * constantCoeff (bas i) := by
      have := congrArg constantCoeff he1
      rw [map_one, map_sum] at this
      rw [this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, ← comp_eq_subst hw0', constantCoeff_comp]
      simp only [hw0']
      rw [evalAt_zero]
    rcases (Finset.univ : Finset (Fin d)).eq_empty_or_nonempty with h0 | hne
    · rw [h0, Finset.sum_empty] at hsum; exact one_ne_zero hsum
    · obtain ⟨i, -, hi⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne
        (fun i => constantCoeff (e i) * constantCoeff (bas i))
      rw [← hsum, norm_one, norm_mul] at hi
      have h1 : ‖constantCoeff (e i)‖ ≤ supNorm (e i) := by
        rw [← coeff_zero_eq_constantCoeff_apply]; exact norm_coeff_le_supNorm (he i) 0
      have h2 : ‖constantCoeff (bas i)‖ ≤ 1 := by
        rw [← coeff_zero_eq_constantCoeff_apply]; exact hbas i 0
      have := hno i
      nlinarith [norm_nonneg (constantCoeff (e i)), norm_nonneg (constantCoeff (bas i))]
  obtain ⟨i0, hi0⟩ := hex
  have hb : ∀ i, IsBounded (F * e i) := fun i => hasBoundedCoeffs_mul hF (he i)
  have h3 := horth (fun i => F * e i) hb i0
  have hsum2 : ∑ i', subst w (F * e i') * bas i' = subst w F := by
    have : ∑ i', subst w (F * e i') * bas i' = subst w F * ∑ i', subst w (e i') * bas i' := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [subst_mul hS, mul_assoc]
    rw [this, ← he1, mul_one]
  rw [hsum2, supNorm_mul hF (he i0)] at h3
  have h4 : supNorm (subst w F) ≤ ‖constantCoeff F‖ := by
    rw [← hcc]; exact supNorm_le (norm_nonneg _) h.2
  have h5 : supNorm F ≤ ‖constantCoeff F‖ := by
    have := supNorm_nonneg F
    nlinarith
  exact ⟨fun h0 => h.1 (by rw [hcc, h0]), fun I => (norm_coeff_le_supNorm hF I).trans h5⟩

variable [CompleteSpace P]

theorem norm_constantCoeff_jacobian_quotient {w β' : Fin j → GlobalFrames.series j P} (hw : GlobalFrames.IsQuotient p w) (hβ' : ∀ m, IsBounded (β' m))
    (h : GlobalFrames.IsLocallyConstant (GlobalFrames.jacobian fun m => subst w (β' m))) : GlobalFrames.IsLocallyConstant (GlobalFrames.jacobian β') := by
  have hw0' : ∀ m, constantCoeff (w m) = 0 := fun m => (hw.1 m).2
  have hadm : IsAdmissible 0 w := fun m => ⟨(hw.1 m).1, by rw [hw0', norm_zero]⟩
  have h1 : (fun m => subst w (β' m)) = fun m => GlobalFrames.comparison w (β' m) :=
    funext fun m => (comp_eq_subst hw0' _).symm
  rw [h1, hasBoundedCoeffs_jacobian_comp hadm hβ' le_rfl zero_lt_one] at h
  have hb1 : IsBounded (GlobalFrames.comparison w (GlobalFrames.jacobian β')) := hasBoundedCoeffs_comp hadm le_rfl zero_le_one (hasBoundedCoeffs_jacobian hβ')
  have hb2 : IsBounded (GlobalFrames.jacobian w) := ⟨1, isIntegral_jacobian (fun m => (hw.1 m).1)⟩
  have h2 := norm_constantCoeff_mul hb1 hb2 h
  rw [comp_eq_subst hw0'] at h2
  exact norm_constantCoeff_subst hw (hasBoundedCoeffs_jacobian hβ') h2

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.JacobianInverse
