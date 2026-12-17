import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.UnitIdealCriterion
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.FirstExtensionCompletion

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ}
variable (T : AffineSemistableModels.ReductionSetting p η n 0 j) (G : GlobalFrame p n P) (G' : GlobalFrame p j P)
  (tay' : T.K' →+* series j P) (htl : ∀ x I, ‖coeff I (tay' x)‖ ≤ ‖x‖)
  (hte : ∀ x : T.K', T.taylorExpansion ⟨x, T.le₂ x.2⟩ = subst T.st (tay' x))
  (z : Fin j → T.K')

noncomputable def firstSection (m : Fin j) : firstExtensionField T G G' :=
  (reducedThetaSeries T G G' tay' htl (z m) - constantCoeff T G G' (z m)) / constantCoeff T G G' (1 + (z m : P))

lemma norm_monomial_le {E : Type u} [NormedField E] {σ : Type} [Fintype σ] {w : σ → E}
    (hw : ∀ m, ‖w m‖ ≤ 1) (I : σ → Fin p) : ‖monicPart p w I‖ ≤ 1 := by
  unfold monicPart
  rw [norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun m _ => ?_
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hw m)

include hte in
lemma monomial_substitution (I : Fin j → Fin p) :
    monicPart p (fun m => reducedThetaSeries T G G' tay' htl (z m)) I = reducedThetaSeries T G G' tay' htl (monicPart p z I) := by
  simp [monicPart, map_prod, map_pow]

include hte in
theorem mem_openBall_substitution_zero (hz : IsOrthogonalBasis p z) (htu : ∀ m, tay' (T.u m) = C (T.u m : P) + X m)
    (hroot : ∀ x : P, ∃ y, y ^ p = x) : IsOrthogonalBasis p (fun m => reducedThetaSeries T G G' tay' htl (z m)) := by
  have hu := mem_openBall_restrictedTranslation_unit T G G' tay' htl htu hroot
  have hz1 : ∀ m, ‖z m‖ ≤ 1 := fun m => (hz.2 (fun _ => 0) (fun _ => ⟨0, hp.out.pos⟩)).2 m
  have hu1 : ∀ m, ‖T.u m‖ ≤ 1 :=
    fun m => (T.opb.2 (fun _ => 0) (fun _ => ⟨0, hp.out.pos⟩)).2 m
  have hnorm := norm_restrictedTranslation T G G' tay' htl hte
  refine mem_openBall_of_isConvergent hu (fun m => by rw [hnorm]; exact hz1 m) (fun I => ?_) (fun J => ?_)
  · rw [monomial_substitution T G G' tay' htl hte]
    exact isConvergent_map _ hnorm (isConvergent_of_mem_openBall T.opb (norm_monomial_le hz1 I))
  · have e : monicPart p (fun m => reducedThetaSeries T G G' tay' htl (T.u m)) J
        = reducedThetaSeries T G G' tay' htl (monicPart p T.u J) := by
      simp [monicPart, map_prod, map_pow]
    rw [e]
    exact isConvergent_map _ hnorm (isConvergent_of_mem_openBall hz (norm_monomial_le hu1 J))

lemma constantCoeff_ne_zero {c : P} (hc : c ≠ 0) : constantCoeff T G G' c ≠ 0 := by
  intro h
  have h2 := norm_const T G G' c
  rw [h, norm_zero] at h2
  exact hc (norm_eq_zero.mp h2.symm)

include hte in
theorem mem_openBall_linearTerm (hz : IsOrthogonalBasis p z) (htu : ∀ m, tay' (T.u m) = C (T.u m : P) + X m)
    (hroot : ∀ x : P, ∃ y, y ^ p = x) (hz1 : ∀ m, ‖1 + (z m : P)‖ = 1) :
    IsOrthogonalBasis p (firstSection T G G' tay' htl z) := by
  have hw := mem_openBall_substitution_zero T G G' tay' htl hte z hz htu hroot
  have hzn : ∀ m, ‖(z m : P)‖ ≤ 1 :=
    fun m => (hz.2 (fun _ => 0) (fun _ => ⟨0, hp.out.pos⟩)).2 m
  choose a ha using fun m => hroot (1 + (z m : P))⁻¹
  choose b hb using fun m => hroot (-(z m : P) / (1 + (z m : P)))
  have hz0 : ∀ m, (1 + (z m : P)) ≠ 0 := fun m h => by
    have h2 := hz1 m
    rw [h, norm_zero] at h2
    exact zero_ne_one h2
  have ha1 : ∀ m, ‖a m‖ = 1 := fun m => by
    have h1 : ‖a m‖ ^ p = 1 := by rw [← norm_pow, ha, norm_inv, hz1, inv_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero).mp h1
  have hb1 : ∀ m, ‖b m‖ ≤ 1 := fun m => by
    have h1 : ‖b m‖ ^ p ≤ 1 := by
      rw [← norm_pow, hb, norm_div, norm_neg, hz1, div_one]
      exact hzn m
    by_contra h
    push_neg at h
    have h3 : 1 < ‖b m‖ ^ p := one_lt_pow₀ h hp.out.ne_zero
    linarith
  have key := affine_mem_openBall hw (fun m => constantCoeff T G G' (a m)) (fun m => constantCoeff T G G' (b m))
    (fun m => by rw [norm_const, ha1]) (fun m => by rw [norm_const]; exact hb1 m)
  convert key using 2 with m
  rw [firstSection, ← map_pow, ← map_pow, ha, hb]
  have hc0 := constantCoeff_ne_zero T G G' (hz0 m)
  rw [map_inv₀, map_div₀, map_neg]
  field_simp
  ring

lemma substitution_zero_eq (hz1 : ∀ m, ‖1 + (z m : P)‖ = 1) (m : Fin j) :
    reducedThetaSeries T G G' tay' htl (z m) = constantCoeff T G G' (z m) + constantCoeff T G G' (1 + (z m : P)) * firstSection T G G' tay' htl z m := by
  have hz0 : (1 + (z m : P)) ≠ 0 := fun h => by
    have h2 := hz1 m
    rw [h, norm_zero] at h2
    exact zero_ne_one h2
  have hc0 := constantCoeff_ne_zero T G G' hz0
  rw [firstSection, mul_div_cancel₀ _ hc0]
  ring
end

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.FirstExtensionCompletion
