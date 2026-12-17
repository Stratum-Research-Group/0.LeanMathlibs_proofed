import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.RootFinrank
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.DifferenceSignature

lemma det_le_one {j : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E]
    (M : Matrix (Fin j) (Fin j) E) (h : ∀ a b, ‖M a b‖ ≤ 1) : ‖M.det‖ ≤ 1 := by
  have h1 := isIntegral_det (M.map (C : E →+* series j E)) fun a b => fun I => by
    rw [Matrix.map_apply, coeff_C]; split_ifs
    · exact h a b
    · simp
  have h2 : (M.map (C : E →+* series j E)).det = C M.det := by
    rw [RingHom.map_det]; rfl
  have := h1 0
  rwa [h2, coeff_zero_C] at this

variable {p : ℕ} [hp : Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [CharP P p] {G : GlobalFrame p j P}

lemma coeff_single_sub_C (b : Fin j) (f : series j G.E) (c : G.E) :
    coeff (Finsupp.single b 1) (f - C c) = coeff (Finsupp.single b 1) f := by
  rw [map_sub, coeff_C, if_neg (Finsupp.single_ne_zero.2 one_ne_zero), sub_zero]

theorem linearPart_automorphism [CompleteSpace P] {v : Fin j → series j P} (hv : autIdentityComponent v) {σ : G.E →+* G.E}
    (hσ : Signature G v σ) :
    ‖(Matrix.of fun a b => coeff (Finsupp.single b 1) (G.taylor (σ (G.ψ (G.u a))))).det‖ = 1 := by
  classical
  have hdet : ‖(Matrix.of fun a b => coeff (Finsupp.single b 1) (v a)).det‖ = 1 := by
    rw [← jacobian_constant]; exact hv.1.2
  obtain ⟨Gi, hGi, hG1, -⟩ := inv_zero (fun m => (hv.1.1 m).1) hv.2 hdet
  let g : Fin j → G.O := fun m => ⟨Gi m, (G.O_eq _).2 (hGi.isBounded m)⟩
  have hg : ∀ m, σ (G.ψ (g m)) = G.ψ (G.u m) := fun m => hσ.2 _ _ (by
    rw [G.u_eq, ← comp_eq_subst hv.2]; exact (hG1 m).symm)
  have hgn : ∀ m, ‖G.ψ (g m)‖ ≤ 1 := fun m => by
    rw [G.iso]; exact supNorm_le zero_le_one (hGi m).1
  set M := Matrix.of fun a b => coeff (Finsupp.single b 1) (G.taylor (σ (G.ψ (G.u a))))
  set A := Matrix.of fun m c => coeff (Finsupp.single c 1) (G.taylor (G.ψ (g m)))
  have hW0 : ∀ c, constantCoeff (G.taylor (σ (G.ψ (G.u c))) - C (σ (G.ψ (G.u c)))) = 0 := fun c => by
    rw [map_sub, constantCoeff_taylor, constantCoeff_C, sub_self]
  have hmul : A.map σ * M = 1 := by
    ext m b
    have h1 := congrArg (coeff (Finsupp.single b 1)) (taylor_automorphism σ (G.ψ (g m)))
    rw [hg, G.taylor_unit, linearPart_subst hW0] at h1
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.map_apply, A, M, Matrix.of_apply]
    simp only [coeff_single_sub_C, coeff_map] at h1
    rw [← h1, map_add, coeff_C, if_neg (Finsupp.single_ne_zero.2 one_ne_zero), zero_add, coeff_X]
    by_cases hmb : m = b
    · subst hmb; simp
    · rw [if_neg (fun h => hmb (Finsupp.single_left_injective one_ne_zero h).symm), if_neg hmb]
  have hd := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_one, show (A.map σ).det = σ A.det from (RingHom.map_det σ A).symm] at hd
  have hn := congrArg norm hd
  rw [norm_mul, hσ.1, norm_one] at hn
  have hA : ‖A.det‖ ≤ 1 := det_le_one A fun m c => (G.taylor_le _ _).trans (hgn m)
  have hM : ‖M.det‖ ≤ 1 := det_le_one M fun a b => (G.taylor_le _ _).trans (by rw [hσ.1]; exact norm_unit_le G a)
  by_contra hne
  have : ‖M.det‖ < 1 := lt_of_le_of_ne hM hne
  nlinarith [norm_nonneg A.det, norm_nonneg M.det]

theorem automorphism_valuation (σ0 : G.E →+* G.E) (hσ0 : ∀ x, ‖σ0 x‖ = ‖x‖) (y : Fin j → G.E) (hy : ∀ m, ‖y m‖ ≤ 1)
    (hdet : ‖(Matrix.of fun a b => coeff (Finsupp.single b 1) (G.taylor (y a))).det‖ = 1) :
    autIdentityComponent (fun m => map σ0 (G.taylor (y m)) - C (σ0 (y m))) := by
  have hc : ∀ m, constantCoeff (map σ0 (G.taylor (y m)) - C (σ0 (y m))) = 0 := fun m => by
    rw [map_sub, constantCoeff_map, constantCoeff_taylor, constantCoeff_C, sub_self]
  refine ⟨⟨fun m => ⟨fun I => ?_, by rw [hc, norm_zero]; exact zero_lt_one⟩, ?_⟩, hc⟩
  · by_cases hI : I = 0
    · rw [hI, coeff_zero_eq_constantCoeff_apply, hc, norm_zero]; exact zero_le_one
    · rw [map_sub, coeff_C, if_neg hI, sub_zero, coeff_map, hσ0]
      exact (G.taylor_le _ _).trans (hy m)
  · rw [jacobian_constant]
    have : (Matrix.of fun a b => coeff (Finsupp.single b 1)
        (map σ0 (G.taylor (y a)) - C (σ0 (y a)))) =
        (Matrix.of fun a b => coeff (Finsupp.single b 1) (G.taylor (y a))).map σ0 := by
      ext a b; simp [coeff_single_sub_C, coeff_map]
    rw [this, show ((Matrix.of fun a b => coeff (Finsupp.single b 1) (G.taylor (y a))).map σ0).det =
      σ0 (Matrix.of fun a b => coeff (Finsupp.single b 1) (G.taylor (y a))).det from
      (RingHom.map_det σ0 _).symm, hσ0, hdet]

end Desingularization.SemistableReduction.RegularModels.HullDynamics.DifferenceSignature
