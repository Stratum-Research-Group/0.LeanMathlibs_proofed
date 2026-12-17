import Desingularization.SemistableReduction.PthRootSeries.JacobianMapIsometry
open Filter Polynomial
open scoped Topology

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.PolynomialClosureGaussPoint

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q] [IsUltrametricDist Q]

lemma norm_coeff_prod_X_sub_C_le (s : Multiset P) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hs : ∀ w ∈ s, ‖w‖ ≤ θ) :
    (∀ n < Multiset.card s, ‖(s.map fun w => X - C w).prod.coeff n‖ ≤ θ) ∧
      ∀ n, ‖(s.map fun w => X - C w).prod.coeff n‖ ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨fun n hn => by simp at hn, fun n => ?_⟩
    simp only [Multiset.map_zero, Multiset.prod_zero, coeff_one]
    split_ifs <;> simp
  | cons w s ih =>
    obtain ⟨ih1, ih2⟩ := ih fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    have hw := hs w (Multiset.mem_cons_self w s)
    set M := (s.map fun w => X - C w).prod
    have hc : ∀ n, ((X - C w) * M).coeff n =
        (if n = 0 then 0 else M.coeff (n - 1)) - w * M.coeff n := by
      intro n
      rw [sub_mul, coeff_sub, coeff_C_mul]
      rcases n with _ | n
      · simp
      · rw [coeff_X_mul]; simp
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    have hwM : ∀ n, ‖w * M.coeff n‖ ≤ θ := fun n => by
      rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (ih2 n)).trans hw
    refine ⟨fun n hn => ?_, fun n => ?_⟩
    · rw [hc]
      refine (Desingularization.SemistableReduction.ArtinSchreierDiscs.PolynomialClosureGaussPoint.norm_sub_le_max _ _).trans (max_le ?_ (hwM n))
      split_ifs with h0
      · rw [norm_zero]; exact hθ0
      · exact ih1 _ (by omega)
    · rw [hc]
      refine (Desingularization.SemistableReduction.ArtinSchreierDiscs.PolynomialClosureGaussPoint.norm_sub_le_max _ _).trans (max_le ?_ ((hwM n).trans hθ1))
      split_ifs
      · rw [norm_zero]; exact zero_le_one
      · exact ih2 _

variable (ι : P →+* Q)

lemma eval₂_prod_X_sub_C (t : Q) (s : Multiset P) :
    (s.map fun z => X - C z).prod.eval₂ ι t = (s.map fun z => t - ι z).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih => simp [eval₂_mul, ih]

lemma eq_C_leadingCoeff_mul_prod_roots [IsAlgClosed P] (H : P[X]) :
    H = C H.leadingCoeff * (H.roots.map fun z => X - C z).prod :=
  (C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree).symm

end

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [IsAlgClosed P] [NormedField Q]
  [IsUltrametricDist Q] {ι : P →+* Q}

theorem eval₂_ne_zero_and_norm_le_of_far_from_roots (hι : ∀ x, ‖ι x‖ = ‖x‖) {T : Q} (hT : IsGaussPoint ι T) {j : ℕ} (G W Y : Fin j → P[X])
    (H : P[X]) (hH : H ≠ 0) (N : ℕ) (F : Fin j → (Fin j → Q) → Q) {t : Q} (ht1 : ‖t‖ ≤ 1)
    {s' ρ₀ ρ₂ κ τ : ℝ} (hs' : 0 < s') (havoid : ∀ z ∈ H.roots, s' * max 1 ‖z‖ ≤ ‖t - ι z‖)
    (hAT : ∀ m, ‖(G m).eval₂ ι T / H.eval₂ ι T‖ ≤ ρ₀) (hsρ : ρ₀ ≤ s' ^ H.natDegree * ρ₂)
    (hET : ∀ m, ‖(W m - Y m * H ^ N).eval₂ ι T / H.eval₂ ι T ^ N‖ ≤ κ)
    (hsN : 1 / 2 ≤ s' ^ (H.natDegree * N))
    (htr : H.eval₂ ι t ≠ 0 → (∀ l, ‖(G l).eval₂ ι t / H.eval₂ ι t‖ ≤ ρ₂) → ∀ m,
      ‖F m (fun l => (G l).eval₂ ι t / H.eval₂ ι t) - (W m).eval₂ ι t / H.eval₂ ι t ^ N‖ ≤ τ) :
    H.eval₂ ι t ≠ 0 ∧ (∀ m, ‖(G m).eval₂ ι t / H.eval₂ ι t‖ ≤ ρ₂) ∧
      ∀ m, ‖F m (fun l => (G l).eval₂ ι t / H.eval₂ ι t) - (Y m).eval₂ ι t‖ ≤ max τ (2 * κ) := by
  have hgH : 0 < gaussNorm H := by
    rcases eq_or_lt_of_le (gaussNorm_nonneg H) with h | h
    · exact absurd (eq_zero_of_gaussNorm_eq_zero h.symm) hH
    · exact h
  have hlow : gaussNorm H * s' ^ H.natDegree ≤ ‖H.eval₂ ι t‖ := gaussNorm_mul_pow_le_norm_eval₂ hι hs' H havoid
  have hsd : 0 < s' ^ H.natDegree := pow_pos hs' _
  have hHt : 0 < ‖H.eval₂ ι t‖ := lt_of_lt_of_le (mul_pos hgH hsd) hlow
  have hH0 : H.eval₂ ι t ≠ 0 := norm_pos_iff.1 hHt
  have hup : ∀ V : P[X], ‖V.eval₂ ι t‖ ≤ gaussNorm V := fun V => by
    simpa using norm_eval₂_le_pow_mul_gaussNorm hι V le_rfl ht1
  have hNormEvalDenom : ‖H.eval₂ ι T‖ = gaussNorm H := hT.norm_eval₂_eq_gaussNorm hι H
  have hA : ∀ m, ‖(G m).eval₂ ι t / H.eval₂ ι t‖ ≤ ρ₂ := by
    intro m
    have h1 : gaussNorm (G m) / gaussNorm H ≤ ρ₀ := by
      rw [← hT.norm_eval₂_eq_gaussNorm hι, ← hNormEvalDenom, ← norm_div]; exact hAT m
    rw [norm_div, div_le_iff₀ hHt]
    calc ‖(G m).eval₂ ι t‖ ≤ gaussNorm (G m) := hup _
      _ ≤ ρ₀ * gaussNorm H := (div_le_iff₀ hgH).1 h1
      _ ≤ s' ^ H.natDegree * ρ₂ * gaussNorm H := mul_le_mul_of_nonneg_right hsρ hgH.le
      _ = ρ₂ * (gaussNorm H * s' ^ H.natDegree) := by ring
      _ ≤ ρ₂ * ‖H.eval₂ ι t‖ := by
        have hρ₂ : 0 ≤ ρ₂ := by
          have := (norm_nonneg _).trans (hAT m)
          nlinarith [mul_nonneg (le_of_lt hsd) (le_refl (0:ℝ))]
        exact mul_le_mul_of_nonneg_left hlow hρ₂
  refine ⟨hH0, hA, fun m => ?_⟩
  set E := W m - Y m * H ^ N
  have hE : ‖E.eval₂ ι t / H.eval₂ ι t ^ N‖ ≤ 2 * κ := by
    have h1 : gaussNorm E / gaussNorm H ^ N ≤ κ := by
      rw [← hT.norm_eval₂_eq_gaussNorm hι, ← hNormEvalDenom, ← norm_pow, ← norm_div]; exact hET m
    have hκ : 0 ≤ κ := (div_nonneg (gaussNorm_nonneg _) (pow_nonneg hgH.le _)).trans h1
    rw [norm_div, norm_pow, div_le_iff₀ (pow_pos hHt _)]
    calc ‖E.eval₂ ι t‖ ≤ gaussNorm E := hup _
      _ ≤ κ * gaussNorm H ^ N := (div_le_iff₀ (pow_pos hgH _)).1 h1
      _ = 2 * κ * ((1 / 2) * gaussNorm H ^ N) := by ring
      _ ≤ 2 * κ * (s' ^ (H.natDegree * N) * gaussNorm H ^ N) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsN (pow_nonneg hgH.le _))
            (by positivity)
      _ = 2 * κ * (gaussNorm H * s' ^ H.natDegree) ^ N := by rw [mul_pow, pow_mul]; ring
      _ ≤ 2 * κ * ‖H.eval₂ ι t‖ ^ N :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlow N) (by positivity)
  have e : F m (fun l => (G l).eval₂ ι t / H.eval₂ ι t) - (Y m).eval₂ ι t =
      (F m (fun l => (G l).eval₂ ι t / H.eval₂ ι t) - (W m).eval₂ ι t / H.eval₂ ι t ^ N) +
        E.eval₂ ι t / H.eval₂ ι t ^ N := by
    simp only [E, eval₂_sub, eval₂_mul, eval₂_pow]
    field_simp
    ring
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (htr hH0 hA m) hE)

end
end Desingularization.SemistableReduction.ArtinSchreierDiscs.PolynomialClosureGaussPoint
