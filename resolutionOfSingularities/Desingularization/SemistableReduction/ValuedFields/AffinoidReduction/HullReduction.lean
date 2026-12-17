import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.AlgebraicIndependence
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.IntegralReduction
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.RestrictedSeries
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.HullDynamics.ActionFiltration

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RestrictedHull

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {m : ℕ}

lemma isBounded_of_isRestricted {f : MvPowerSeries (Fin m) Q} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) : IsBounded f := by
  classical
  obtain hS := hf 1 one_pos
  refine ⟨1 + ∑ I ∈ hS.toFinset, ‖coeff I f‖, fun I => ?_⟩
  by_cases h : 1 ≤ ‖coeff I f‖
  · have hI : I ∈ hS.toFinset := by simpa using h
    have := Finset.single_le_sum (f := fun I => ‖coeff I f‖) (fun _ _ => norm_nonneg _) hI
    linarith
  · have := Finset.sum_nonneg (s := hS.toFinset) (fun I _ => norm_nonneg (coeff I f))
    linarith [not_le.1 h]

lemma supNorm_lt_one {f : MvPowerSeries (Fin m) Q} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) (hi : IntegralityCondition f) (h0 : Desingularization.SemistableReduction.RegularModels.HullDynamics.ActionFiltration.reduction f = 0) :
    supNorm f < 1 := by
  classical
  have hlt := (reduction_eq_zero_iff hi).1 h0
  obtain hS := hf (1 / 2) (by norm_num)
  by_cases hne : hS.toFinset.Nonempty
  · obtain ⟨I₀, -, hI₀⟩ := hS.toFinset.exists_max_image (fun I => ‖coeff I f‖) hne
    refine lt_of_le_of_lt (supNorm_le (C := max (1 / 2) ‖coeff I₀ f‖) (by positivity) fun I => ?_)
      (max_lt (by norm_num) (hlt I₀))
    by_cases h : 1 / 2 ≤ ‖coeff I f‖
    · exact le_max_of_le_right (hI₀ I (by simpa using h))
    · exact le_max_of_le_left (le_of_lt (not_le.1 h))
  · refine lt_of_le_of_lt (supNorm_le (C := 1 / 2) (by norm_num) fun I => ?_) (by norm_num)
    by_contra h
    exact hne ⟨I, by simpa using (le_of_lt (not_le.1 h))⟩

lemma reduction_polynomial {f : MvPowerSeries (Fin m) Q} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) (hi : IntegralityCondition f) :
    ∃ W : MvPolynomial (Fin m) (residue Q), (W : MvPowerSeries (Fin m) (residue Q)) = Desingularization.SemistableReduction.RegularModels.HullDynamics.ActionFiltration.reduction f := by
  classical
  have hfin : (Function.support fun I => coeff I (Desingularization.SemistableReduction.RegularModels.HullDynamics.ActionFiltration.reduction f)).Finite := by
    apply (hf 1 one_pos).subset
    intro I hI
    simp only [Function.mem_support, coeff_reduction hi] at hI
    exact le_of_eq ((HullDynamics.ActionFiltration.residue_ne_zero_iff _).1 hI).symm
  refine ⟨∑ I ∈ hfin.toFinset, MvPolynomial.monomial I (coeff I (Desingularization.SemistableReduction.RegularModels.HullDynamics.ActionFiltration.reduction f)), ?_⟩
  ext I
  rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp at h; exact h.symm

lemma aeval_coe {κ : Type u} [Field κ] {ι : Type} (V : ι → MvPolynomial (Fin m) κ)
    (G : MvPolynomial ι κ) :
    MvPolynomial.aeval (fun i => (V i : MvPowerSeries (Fin m) κ)) G =
      ((MvPolynomial.aeval V G : MvPolynomial (Fin m) κ) : MvPowerSeries (Fin m) κ) := by
  induction G using MvPolynomial.induction_on with
  | C c => simp [MvPowerSeries.algebraMap_apply]
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf]

end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {m : ℕ}

theorem hull_eq (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : Q, ‖a‖ = r) {T : Type u} [CommRing T] [Algebra Q T]
    (Ψ₁ Ψ₂ : T →ₐ[Q] MvPowerSeries (Fin m) Q)
    (hR : ∀ x, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (Ψ₁ x)) (hB : ∀ x, IsBounded (Ψ₂ x)) (hle : ∀ x, supNorm (Ψ₂ x) ≤ supNorm (Ψ₁ x))
    (y : Fin m → T) (hy : ∀ l, supNorm (Ψ₁ (y l)) ≤ 1)
    (hind : AlgebraicIndependent (residue Q) fun l => Desingularization.SemistableReduction.RegularModels.HullDynamics.ActionFiltration.reduction (Ψ₂ (y l))) (x : T) :
    supNorm (Ψ₁ x) = supNorm (Ψ₂ x) := by
  classical
  refine le_antisymm ?_ (hle x)
  by_contra hlt
  push Not at hlt
  have hB1 : ∀ x, IsBounded (Ψ₁ x) := fun x => isBounded_of_isRestricted (hR x)
  set N := supNorm (Ψ₁ x) with hN
  have hN0 : 0 < N := lt_of_le_of_lt (supNorm_nonneg _) hlt
  obtain ⟨d, hd⟩ := honto N⁻¹ (inv_nonneg.2 hN0.le)
  set x' := d • x with hx'
  have h1 : supNorm (Ψ₁ x') = 1 := by
    rw [hx', map_smul, supNorm_smul _ (hB1 x), hd, inv_mul_cancel₀ hN0.ne']
  have h2 : supNorm (Ψ₂ x') < 1 := by
    rw [hx', map_smul, supNorm_smul _ (hB x), hd]
    calc N⁻¹ * supNorm (Ψ₂ x) < N⁻¹ * N := mul_lt_mul_of_pos_left hlt (inv_pos.2 hN0)
      _ = 1 := inv_mul_cancel₀ hN0.ne'
  have hi1 : ∀ x, supNorm (Ψ₁ x) ≤ 1 → IntegralityCondition (Ψ₁ x) := fun x h => (isIntegral_iff_supNorm_le_one (hB1 x)).2 h
  have hi2 : ∀ x, supNorm (Ψ₁ x) ≤ 1 → IntegralityCondition (Ψ₂ x) := fun x h =>
    (isIntegral_iff_supNorm_le_one (hB x)).2 ((hle x).trans h)
  have hx'2 : Desingularization.SemistableReduction.RegularModels.HullDynamics.ActionFiltration.reduction (Ψ₂ x') = 0 := (reduction_eq_zero_iff ((isIntegral_iff_supNorm_le_one (hB x')).2 h2.le)).2
    fun I => lt_of_le_of_lt (norm_coeff_le_supNorm (hB x') I) h2
  have hredx : Desingularization.SemistableReduction.RegularModels.HullDynamics.ActionFiltration.reduction (Ψ₁ x') ≠ 0 := by
    intro h0
    have := supNorm_lt_one (hR x') (hi1 x' h1.le) h0
    linarith
  obtain ⟨F, hF⟩ := reduction_polynomial (hR x') (hi1 x' h1.le)
  choose W hW using fun l => reduction_polynomial (hR (y l)) (hi1 (y l) (hy l))
  have hF0 : F ≠ 0 := by
    rintro rfl; apply hredx; rw [← hF]; simp
  refine not_isAlgebraic W F hF0 (fun l => Desingularization.SemistableReduction.RegularModels.HullDynamics.ActionFiltration.reduction (Ψ₂ (y l))) hind ?_
  intro G hG
  obtain ⟨G', hG'⟩ := MvPolynomial.map_surjective (IsLocalRing.residue (divisorRing Q))
    IsLocalRing.residue_surjective G
  set u : Fin (m + 1) → T := Fin.cons x' y with hu
  have hu1 : ∀ i, IntegralityCondition (Ψ₁ (u i)) := fun i =>
    Fin.cases (by simpa [hu] using hi1 x' h1.le) (fun l => by simpa [hu] using hi1 (y l) (hy l)) i
  have hu2 : ∀ i, IntegralityCondition (Ψ₂ (u i)) := fun i =>
    Fin.cases (by simpa [hu] using hi2 x' h1.le) (fun l => by simpa [hu] using hi2 (y l) (hy l)) i
  set X := MvPolynomial.aeval u (G'.map (divisorRing Q).subtype) with hX
  have e1 : Ψ₁ X = MvPolynomial.aeval (fun i => Ψ₁ (u i)) (G'.map (divisorRing Q).subtype) :=
    MvPolynomial.comp_aeval_apply (f := u) Ψ₁ _
  have e2 : Ψ₂ X = MvPolynomial.aeval (fun i => Ψ₂ (u i)) (G'.map (divisorRing Q).subtype) :=
    MvPolynomial.comp_aeval_apply (f := u) Ψ₂ _
  obtain ⟨hI1, hr1⟩ := reduction_aeval hu1 G'
  obtain ⟨hI2, hr2⟩ := reduction_aeval hu2 G'
  rw [← e1] at hI1 hr1
  rw [← e2] at hI2 hr2
  have hfun1 : (fun i => Desingularization.SemistableReduction.RegularModels.HullDynamics.ActionFiltration.reduction (Ψ₁ (u i))) = fun i =>
      (((Fin.cons F W : Fin (m + 1) → MvPolynomial (Fin m) (residue Q)) i :
        MvPolynomial (Fin m) (residue Q)) : MvPowerSeries (Fin m) (residue Q)) := by
    funext i; refine Fin.cases ?_ (fun l => ?_) i
    · simp [hu, hF]
    · simp [hu, hW]
  have hX1 : Desingularization.SemistableReduction.RegularModels.HullDynamics.ActionFiltration.reduction (Ψ₁ X) = 0 := by
    rw [hr1, hG', hfun1, aeval_coe, hG]; simp
  have hX1' := supNorm_lt_one (hR X) hI1 hX1
  have hX2 : Desingularization.SemistableReduction.RegularModels.HullDynamics.ActionFiltration.reduction (Ψ₂ X) = 0 := (reduction_eq_zero_iff hI2).2 fun I =>
    lt_of_le_of_lt (norm_coeff_le_supNorm (hB X) I) (lt_of_le_of_lt (hle X) hX1')
  rw [hr2, hG'] at hX2
  have hfun2 : (fun i => Desingularization.SemistableReduction.RegularModels.HullDynamics.ActionFiltration.reduction (Ψ₂ (u i))) =
      (Fin.cons 0 (fun l => Desingularization.SemistableReduction.RegularModels.HullDynamics.ActionFiltration.reduction (Ψ₂ (y l))) : Fin (m + 1) → MvPowerSeries (Fin m) (residue Q)) := by
    funext i; refine Fin.cases ?_ (fun l => ?_) i
    · simp [hu, hx'2]
    · simp [hu]
  rw [hfun2] at hX2
  exact hX2

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RestrictedHull
