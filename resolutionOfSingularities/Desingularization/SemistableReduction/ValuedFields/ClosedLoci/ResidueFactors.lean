import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.ResidueTensorComparison
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DerivationExpansions

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberExtension
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
lemma norm_sub_le {H : Type u} [NormedField H] [IsUltrametricDist H] (a b : H) :
    ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg, ← norm_neg b]; exact IsUltrametricDist.norm_add_le_max _ _

lemma monomial_evalAt_zero_of_norm_le {E : Type u} [NormedField E] {j : ℕ} (I : Fin j →₀ ℕ) (hI : I ≠ 0) :
    SeriesComposition.monomial (0 : Fin j → E) I = 0 := by
  obtain ⟨m, hm⟩ := Finsupp.ne_iff.1 hI
  rw [SeriesComposition.monomial, Finsupp.prod]
  exact Finset.prod_eq_zero (Finsupp.mem_support_iff.2 (by simpa using hm))
    (by simp [zero_pow (show I m ≠ 0 by simpa using hm)])

lemma evalAt_zero_of_norm_le {E : Type u} [NormedField E] {j : ℕ} (f : series j E) :
    evalAt (0 : Fin j → E) f = constantCoeff f := by
  rw [eval_eq_tsum, tsum_eq_single 0 (fun I hI => by rw [monomial_evalAt_zero_of_norm_le I hI, mul_zero]), SeriesComposition.monomial_zero,
    mul_one, coeff_zero_eq_constantCoeff_apply]
end

section
variable {p : ℕ} [Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [CompleteSpace P] [CharP P p] [PerfectRing P p] (G : GlobalFrame p j P)
  {δ : Fin j → G.O} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (δ m : series j P))
  (hd : ∀ m, supNorm ((δ m : series j P) - X m) ≤ ρ)
include hρ0 hρ1 hδ hd

noncomputable def residueFirstFactor : G.O →+* series j G.E := residueLinearMap G (residueTensor G δ) (isAdmissible_taylor G δ hρ1.le hδ hd) hρ0 hρ1

noncomputable def residueSecondFactor : G.O →+* series j G.E :=
  G.taylor.comp (G.ψ.comp (residueComparison G δ (isAdmissible_of_norm_le hδ hd) hρ0 hρ1))

lemma fstComponent_apply (f : G.O) : residueFirstFactor G hρ0 hρ1 hδ hd f = comparison (residueTensor G δ) (G.taylor (G.ψ f)) := rfl

lemma sndComponent_apply (f : G.O) :
    residueSecondFactor G hρ0 hρ1 hδ hd f = G.taylor (G.ψ (residueComparison G δ (isAdmissible_of_norm_le hδ hd) hρ0 hρ1 f)) := rfl

lemma eqOn_unitBall (m : Fin j) : residueFirstFactor G hρ0 hρ1 hδ hd (G.u m) = residueSecondFactor G hρ0 hρ1 hδ hd (G.u m) := by
  have hT := isAdmissible_taylor G δ hρ1.le hδ hd
  rw [fstComponent_apply, sndComponent_apply, comp_zero_eq_unit, G.taylor_unit, comp_add hT hρ0 hρ1 (hasBoundedCoeffs_C _) (hasBoundedCoeffs_X _), comp_C,
    comp_X, residueTensor]
  ring

lemma eqOn_ball (K : Fin j → Fin p) :
    residueFirstFactor G hρ0 hρ1 hδ hd (∏ m, G.u m ^ (K m : ℕ)) = residueSecondFactor G hρ0 hρ1 hδ hd (∏ m, G.u m ^ (K m : ℕ)) := by
  simp only [map_prod, map_pow, eqOn_unitBall G hρ0 hρ1 hδ hd]

lemma mem_filtration (K : Fin j → Fin p) : filtration ρ 1 0 (residueSecondFactor G hρ0 hρ1 hδ hd (∏ m, G.u m ^ (K m : ℕ))) := by
  rw [map_prod]
  refine Finset.prod_induction _ (fun h => filtration ρ 1 0 h)
    (fun a b ha hb => by simpa using ha.mul hb hρ0 hρ1.le zero_le_one zero_le_one) (mem_filtration_one ρ)
    (fun m _ => ?_)
  rw [map_pow]
  have hu : filtration ρ 1 0 (residueSecondFactor G hρ0 hρ1 hδ hd (G.u m)) := by
    rw [sndComponent_apply, comp_zero_eq_unit]
    exact mem_filtration_zero_iff.2 fun J => (G.taylor_le _ J).trans (by rw [G.iso]; exact supNorm_le zero_le_one (hδ m))
  simpa using hu.pow hρ0 hρ1.le zero_le_one (K m : ℕ)

lemma eq_at_basePoint (f : G.O) :
    filtration ρ (supNorm (f : series j P)) 1 (residueFirstFactor G hρ0 hρ1 hδ hd f - residueSecondFactor G hρ0 hρ1 hδ hd f) := by
  have hT := isAdmissible_taylor G δ hρ1.le hδ hd
  have hfb : IsBounded (f : series j P) := (G.O_eq _).1 f.2
  have hxn : ‖G.ψ f‖ = supNorm (f : series j P) := G.iso f
  have hwn : ‖G.ψ (residueComparison G δ (isAdmissible_of_norm_le hδ hd) hρ0 hρ1 f)‖ ≤ supNorm (f : series j P) := by
    rw [G.iso]; exact supNorm_comp_le (isAdmissible_of_norm_le hδ hd) hρ0 hρ1.le hfb
  have hwx : ‖G.ψ (residueComparison G δ (isAdmissible_of_norm_le hδ hd) hρ0 hρ1 f) - G.ψ f‖ ≤ ρ * supNorm (f : series j P) := by
    rw [← map_sub, G.iso]; exact lipschitzWith_supNorm hρ0 hρ1 hδ hd hfb
  intro J
  by_cases hJ : J = 0
  · subst hJ
    simp only [map_zero, Nat.sub_zero, pow_one]
    simp only [map_sub, coeff_zero_eq_constantCoeff_apply]
    rw [fstComponent_apply, sndComponent_apply, G.taylor_coeff]
    have hz : ∀ m, ‖constantCoeff (residueTensor G δ m)‖ ≤ ρ := fun m => (hT m).2
    have hza : ∀ m, ‖constantCoeff (residueTensor G δ m)‖ < 1 := fun m => (hz m).trans_lt hρ1
    have hev := evalAt_comp hT hρ0 hρ1 (a := (0 : Fin j → G.E)) (fun m => by simpa using hρ0)
      (isBounded_taylor_of_le G (G.ψ f))
    simp only [evalAt_zero_of_norm_le] at hev
    rw [hev]
    have ht := expansion_sub (htle := G.taylor_le) (S := RingHom.id G.E) (hS := fun _ => rfl) hza G.taylor_coeff
      hρ0 hρ1.le hz (G.ψ f)
    simp only [expansion_apply, MvPowerSeries.map_id, RingHom.id_apply] at ht
    calc ‖evalAt (fun m => constantCoeff (residueTensor G δ m)) (G.taylor (G.ψ f)) - G.ψ (residueComparison G δ (isAdmissible_of_norm_le hδ hd) hρ0 hρ1 f)‖
        = ‖(evalAt (fun m => constantCoeff (residueTensor G δ m)) (G.taylor (G.ψ f)) - G.ψ f) -
            (G.ψ (residueComparison G δ (isAdmissible_of_norm_le hδ hd) hρ0 hρ1 f) - G.ψ f)‖ := by congr 1; ring
      _ ≤ max _ _ := norm_sub_le _ _
      _ ≤ supNorm (f : series j P) * ρ :=
          max_le (by rw [← hxn, mul_comm]; exact ht) (by rw [mul_comm]; exact hwx)
  · have hdeg : 1 - J.degree = 0 := by
      have : J.degree ≠ 0 := fun h => hJ ((Finsupp.degree_eq_zero_iff J).1 h)
      omega
    rw [hdeg, pow_zero, mul_one, map_sub]
    refine (norm_sub_le _ _).trans (max_le ?_ ?_)
    · rw [fstComponent_apply]
      exact (norm_coeff_le_supNorm (hasBoundedCoeffs_comp hT hρ0 hρ1.le (isBounded_taylor_of_le G _)) J).trans
        ((supNorm_comp_le hT hρ0 hρ1.le (isBounded_taylor_of_le G _)).trans ((supNorm_taylor_le G _).trans hxn.le))
    · rw [sndComponent_apply]; exact (G.taylor_le _ J).trans hwn

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberExtension
