import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.RadiusEstimates
open Polynomial Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition
open scoped Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.PolynomialFactorizationApproximation.RootInRadius

noncomputable def polynomialY {P : Type u} [NormedField P] {j : ℕ} (β : Fin j → MvPowerSeries (Fin j) P)
    (i : Fin j) (lam : P) (q : ℕ) (m : Fin j) : P[X] :=
  C (MvPowerSeries.constantCoeff (β m)) + if m = i then C lam * X ^ q else 0

lemma eval₂_derivative_eq {P Q : Type u} [NormedField P] [NormedField Q] (ι : P →+* Q) {j : ℕ}
    (β : Fin j → MvPowerSeries (Fin j) P) (i : Fin j) (lam : P) (q : ℕ) (m : Fin j) (t : Q) :
    (polynomialY β i lam q m).eval₂ ι t =
      ι (MvPowerSeries.constantCoeff (β m)) + if m = i then ι lam * t ^ q else 0 := by
  unfold polynomialY; split_ifs <;> simp

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [IsAlgClosed P] [NormedField Q]
  [IsUltrametricDist Q] {ι : P →+* Q}

lemma norm_le_of_radius (hι : ∀ x, ‖ι x‖ = ‖x‖) {T : Q} (hT : associatedPolynomial ι T) (πR : P) (hR : 1 ≤ ‖πR‖) (H : P[X])
    (hH : H ≠ 0) (hr : ∀ z ∈ H.roots, ‖πR‖ < ‖z‖) (V : P[X]) (k : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hV : ‖πR‖ ^ V.natDegree ≤ C) :
    ‖V.eval₂ ι (ι πR * T) / H.eval₂ ι (ι πR * T) ^ k‖ ≤ C * ‖V.eval₂ ι T / H.eval₂ ι T ^ k‖ := by
  have hH0 : 0 < ‖H.eval₂ ι T‖ := norm_pos_iff.2 (hT.eval₂_ne_zero hι hH)
  have hHR := norm_le_radius hι hT πR hR H hr
  rw [norm_div, norm_div, norm_pow, norm_pow, mul_div_assoc']
  refine div_le_div₀ (mul_nonneg hC (norm_nonneg _)) ?_ (pow_pos hH0 _)
    (pow_le_pow_left₀ hH0.le hHR _)
  exact (norm_eval_le_radius hι hT πR hR V).trans (mul_le_mul_of_nonneg_right hV (norm_nonneg _))

variable [CompleteSpace Q]

theorem exists_root (hι : ∀ x, ‖ι x‖ = ‖x‖) {T : Q} {j : ℕ}
    (β : Fin j → MvPowerSeries (Fin j) P) {B : ℝ} (hB1 : 1 ≤ B)
    (hB : ∀ m I, ‖MvPowerSeries.coeff I (β m)‖ ≤ B) (hJ : GlobalFrames.IsLocallyConstant (GlobalFrames.jacobian β)) (i : Fin j)
    (lam : P) (hlam : ‖lam‖ ≤ B) (q : ℕ) (π₂ : P) (hπ0 : π₂ ≠ 0) (hπ1 : ‖π₂‖ < 1) (πR : P)
    (hT1 : ‖T‖ ≤ 1) (hRq : ‖πR‖ ^ q ≤ 2) (x : Fin j → Q) (hxS : ∀ m, x m ∈ initialDatum ι (ι πR * T))
    (hx : ∀ m, ‖x m‖ ≤ ‖π₂‖) {η : ℝ} (hη0 : 0 ≤ η)
    (hval : ∀ m, ‖evalAt x (MvPowerSeries.map ι (β m)) - (polynomialY β i lam q m).eval₂ ι (ι πR * T)‖ ≤ η)
    (h1 : (2 * B) ^ j / (‖π₂‖ ^ j * ‖MvPowerSeries.constantCoeff (GlobalFrames.jacobian β)‖) * η ≤ 1)
    (h2 : 2 * B * ((2 * B) ^ j / (‖π₂‖ ^ j * ‖MvPowerSeries.constantCoeff (GlobalFrames.jacobian β)‖)) ^ 2 * η
      ≤ 1 / 2) :
    ∃ z : Fin j → Q, (∀ m, z m ∈ initialDatum ι (ι πR * T)) ∧ (∀ m, ‖z m‖ ≤ ‖π₂‖) ∧
      ∀ m, evalAt z (MvPowerSeries.map ι (β m)) = (polynomialY β i lam q m).eval₂ ι (ι πR * T) := by
  set S := initialDatum ι (ι πR * T)
  have hcc : MvPowerSeries.constantCoeff (GlobalFrames.jacobian fun m => MvPowerSeries.map ι (β m)) =
      ι (MvPowerSeries.constantCoeff (GlobalFrames.jacobian β)) := by
    rw [jacobian_map, MvPowerSeries.constantCoeff_map]
  have hy : ∀ m, ‖(polynomialY β i lam q m).eval₂ ι (ι πR * T)‖ ≤ 2 * B := by
    intro m
    rw [eval₂_derivative_eq]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [hι, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]; linarith [hB m 0]
    · split_ifs
      · rw [norm_mul, hι, norm_pow, norm_mul, hι]
        calc ‖lam‖ * (‖πR‖ * ‖T‖) ^ q ≤ B * 2 := by
              refine mul_le_mul hlam ?_ (by positivity) (by linarith)
              calc (‖πR‖ * ‖T‖) ^ q ≤ ‖πR‖ ^ q := pow_le_pow_left₀ (by positivity)
                    (mul_le_of_le_one_right (norm_nonneg _) hT1) _
                _ ≤ 2 := hRq
          _ = 2 * B := by ring
      · rw [norm_zero]; linarith
  have hB2 : ∀ m I, ‖MvPowerSeries.coeff I (MvPowerSeries.map ι (β m))‖ ≤ 2 * B := fun m I => by
    rw [norm_coeff_map hι]; linarith [hB m I]
  obtain ⟨z, hzS, hz, hzv, -⟩ := newtonLimit_isRoot (fun m => MvPowerSeries.map ι (β m)) (by linarith) hB2
    (map_const hι hJ) S (isClosed_subring ι _)
    (fun m I => by rw [MvPowerSeries.coeff_map]; exact map_mem_subring ι _ _)
    (by rw [hcc, ← map_inv₀]; exact map_mem_subring ι _ _) (map_mem_subring ι _ π₂)
    (by rw [← map_inv₀]; exact map_mem_subring ι _ _) ((map_ne_zero ι).2 hπ0) (by rw [hι]; exact hπ1)
    hxS (fun m => eval₂_mem_subring ι _ _) (fun m => by rw [hι]; exact hx m) hy hη0 hval
    (by rw [hcc, hι, hι]; exact h1) (by rw [hcc, hι, hι]; exact h2)
  exact ⟨z, hzS, fun m => by rw [← hι]; exact hz m, hzv⟩

end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.PolynomialFactorizationApproximation.RootInRadius
