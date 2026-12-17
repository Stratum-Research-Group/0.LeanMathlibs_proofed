import Desingularization.LogResolution.ContractionFlows.GaussNorm
open Filter Polynomial
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.GaussPointDecomposition

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q] [IsUltrametricDist Q]
variable (ι : P →+* Q)

noncomputable def polynomialClosure (t : Q) : Subring Q := ((Polynomial.eval₂RingHom ι t).range).topologicalClosure

lemma isClosed_polynomialClosure (t : Q) : IsClosed (polynomialClosure ι t : Set Q) := Subring.isClosed_topologicalClosure _

lemma eval₂_mem_polynomialClosure (t : Q) (W : P[X]) : W.eval₂ ι t ∈ polynomialClosure ι t :=
  Subring.le_topologicalClosure _ ⟨W, rfl⟩

lemma map_mem_polynomialClosure (t : Q) (c : P) : ι c ∈ polynomialClosure ι t := by
  simpa using eval₂_mem_polynomialClosure ι t (C c)

lemma exists_norm_sub_eval₂_lt_of_mem_polynomialClosure {t y : Q} (hy : y ∈ polynomialClosure ι t) {δ : ℝ} (hδ : 0 < δ) :
    ∃ W : P[X], ‖y - W.eval₂ ι t‖ < δ := by
  have hcl : y ∈ closure (((Polynomial.eval₂RingHom ι t).range : Subring Q) : Set Q) := hy
  obtain ⟨w, ⟨W, rfl⟩, hw⟩ := Metric.mem_closure_iff.1 hcl δ hδ
  refine ⟨W, ?_⟩
  rw [← dist_eq_norm]
  exact hw

variable [CompleteSpace Q]

lemma inv_mem_polynomialClosure_of_norm_sub_one_lt {t u : Q} (hu : u ∈ polynomialClosure ι t) (h1 : ‖u - 1‖ < 1) : u⁻¹ ∈ polynomialClosure ι t :=
  inv_mem_of_norm_sub_lt (polynomialClosure ι t) (isClosed_polynomialClosure ι t) (c₀ := 1) (by rw [inv_one]; exact (polynomialClosure ι t).one_mem) hu
    (by rwa [norm_one])

lemma inv_prod_mem_polynomialClosure (hι : ∀ x, ‖ι x‖ = ‖x‖) {t : Q} (α β : P → P)
    (s : Multiset P) (hs : ∀ z ∈ s, α z ≠ 0 ∧ ‖β z‖ * ‖t‖ < ‖α z‖) :
    (s.map fun z => ι (α z) + ι (β z) * t).prod⁻¹ ∈ polynomialClosure ι t := by
  induction s using Multiset.induction_on with
  | empty => simpa using (baseSubalgebra ι t).one_mem
  | cons z s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_inv]
    refine (polynomialClosure ι t).mul_mem ?_ (ih fun w hw => hs w (Multiset.mem_cons_of_mem hw))
    obtain ⟨hα, hβ⟩ := hs z (Multiset.mem_cons_self z s)
    set u := 1 + ι (β z / α z) * t with hu
    have e : ι (α z) + ι (β z) * t = ι (α z) * u := by
      rw [hu, mul_add, mul_one, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ hα]
    have huA : u ∈ polynomialClosure ι t := (polynomialClosure ι t).add_mem (polynomialClosure ι t).one_mem
      ((polynomialClosure ι t).mul_mem (map_mem_polynomialClosure ι t _) (by simpa using eval₂_mem_polynomialClosure ι t X))
    have hu1 : ‖u - 1‖ < 1 := by
      rw [hu, add_sub_cancel_left, norm_mul, hι, norm_div]
      rw [div_mul_eq_mul_div, div_lt_one (norm_pos_iff.2 hα)]
      exact hβ
    rw [e, mul_inv, ← map_inv₀]
    exact (polynomialClosure ι t).mul_mem (map_mem_polynomialClosure ι t _) (inv_mem_polynomialClosure_of_norm_sub_one_lt ι huA hu1)

end

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [IsAlgClosed P] [NormedField Q]
  [IsUltrametricDist Q] {ι : P →+* Q}

lemma gaussNorm_le_gaussNorm_add_mul_of_monic {G Q' W : P[X]} (hQm : Q'.Monic) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1)
    (hQc : ∀ n < Q'.natDegree, ‖Q'.coeff n‖ ≤ θ) (hG : G.natDegree < Q'.natDegree) :
    gaussNorm G ≤ gaussNorm (G + Q' * W) := by
  set d := Q'.natDegree
  rcases le_or_gt (gaussNorm W) (gaussNorm G) with hWG | hWG
  · obtain ⟨i, hi⟩ := exists_norm_coeff_eq_gaussNorm G
    rcases eq_or_lt_of_le (gaussNorm_nonneg G) with h0 | hpos
    · rw [← h0]; exact gaussNorm_nonneg _
    have hid : i < d := by
      by_contra hc; push_neg at hc
      rw [coeff_eq_zero_of_natDegree_lt (hG.trans_le hc), norm_zero] at hi; linarith
    have hsmall : ‖(Q' * W).coeff i‖ ≤ θ * gaussNorm G := by
      rw [coeff_mul]
      apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
      intro x hx
      rw [norm_mul]
      have hx1 : x.1 ≤ i := by rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx; omega
      exact mul_le_mul (hQc _ (lt_of_le_of_lt hx1 hid)) ((norm_coeff_le_gaussNorm W _).trans hWG) (norm_nonneg _) hθ0
    have hlt : ‖(Q' * W).coeff i‖ < ‖G.coeff i‖ := by
      rw [hi]; exact hsmall.trans_lt (mul_lt_of_lt_one_left hpos hθ)
    rw [← hi]
    refine le_of_eq_of_le ?_ (norm_coeff_le_gaussNorm _ i)
    rw [coeff_add, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le]
  · obtain ⟨n, hn⟩ := exists_norm_coeff_eq_gaussNorm W
    have hWpos : 0 < gaussNorm W := (gaussNorm_nonneg G).trans_lt hWG
    have hterm : ‖(Q' * W).coeff (d + n) - W.coeff n‖ ≤ θ * gaussNorm W := by
      rw [coeff_mul, ← Finset.add_sum_erase _ _ (Finset.HasAntidiagonal.mem_antidiagonal.2 (rfl : (d, n).1 + (d, n).2 = d + n)),
        hQm.coeff_natDegree, one_mul, add_sub_cancel_left]
      apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
      intro x hx
      obtain ⟨hne, hx⟩ := Finset.mem_erase.1 hx
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [norm_mul]
      rcases lt_trichotomy x.1 d with h | h | h
      · exact mul_le_mul (hQc _ h) (norm_coeff_le_gaussNorm W _) (norm_nonneg _) hθ0
      · exfalso; apply hne; ext
        · exact h
        · simp only; omega
      · rw [coeff_eq_zero_of_natDegree_lt h, norm_zero, zero_mul]; positivity
    have hbig : ‖(Q' * W).coeff (d + n)‖ = gaussNorm W := by
      have hlt : ‖(Q' * W).coeff (d + n) - W.coeff n‖ < ‖W.coeff n‖ := by
        rw [hn]; exact hterm.trans_lt (mul_lt_of_lt_one_left hWpos hθ)
      have e : (Q' * W).coeff (d + n) = ((Q' * W).coeff (d + n) - W.coeff n) + W.coeff n := by ring
      rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne, max_eq_right hlt.le, hn]
    have hG0 : G.coeff (d + n) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    refine hWG.le.trans (le_of_eq_of_le ?_ (norm_coeff_le_gaussNorm _ (d + n)))
    rw [coeff_add, hG0, zero_add, hbig]

lemma gaussNorm_eq_one_of_monic_of_norm_coeff_le {Q' : P[X]} (hQm : Q'.Monic) {θ : ℝ} (hθ : θ < 1)
    (hQc : ∀ n < Q'.natDegree, ‖Q'.coeff n‖ ≤ θ) : gaussNorm Q' = 1 := by
  refine le_antisymm (gaussNorm_le fun n => ?_) ?_
  · rcases lt_trichotomy n Q'.natDegree with h | h | h
    · exact (hQc n h).trans hθ.le
    · rw [h, hQm.coeff_natDegree, norm_one]
    · rw [coeff_eq_zero_of_natDegree_lt h, norm_zero]; exact zero_le_one
  · have hle := norm_coeff_le_gaussNorm Q' Q'.natDegree
    rwa [hQm.coeff_natDegree, norm_one] at hle

variable [CompleteSpace Q]

theorem gaussNorm_le_norm_div_add_of_mem_polynomialClosure (hι : ∀ x, ‖ι x‖ = ‖x‖) {T : Q} (hT : IsGaussPoint ι T) {G Q' : P[X]} (hQm : Q'.Monic)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1) (hQc : ∀ n < Q'.natDegree, ‖Q'.coeff n‖ ≤ θ)
    (hG : G.natDegree < Q'.natDegree) {y : Q} (hy : y ∈ polynomialClosure ι T) :
    gaussNorm G ≤ ‖G.eval₂ ι T / Q'.eval₂ ι T + y‖ := by
  rcases eq_or_lt_of_le (gaussNorm_nonneg G) with h0 | hpos
  · rw [← h0]; exact norm_nonneg _
  obtain ⟨W, hW⟩ := exists_norm_sub_eval₂_lt_of_mem_polynomialClosure ι hy hpos
  have hQ1 : ‖Q'.eval₂ ι T‖ = 1 := by rw [hT.norm_eval₂_eq_gaussNorm hι, gaussNorm_eq_one_of_monic_of_norm_coeff_le hQm hθ hQc]
  have hQ0 : Q'.eval₂ ι T ≠ 0 := by
    intro h; rw [h, norm_zero] at hQ1; exact zero_ne_one hQ1
  have h1 : gaussNorm G ≤ ‖G.eval₂ ι T / Q'.eval₂ ι T + W.eval₂ ι T‖ := by
    have e : G.eval₂ ι T / Q'.eval₂ ι T + W.eval₂ ι T = (G + Q' * W).eval₂ ι T / Q'.eval₂ ι T := by
      rw [eval₂_add, eval₂_mul]; field_simp
    rw [e, norm_div, hQ1, div_one, hT.norm_eval₂_eq_gaussNorm hι]
    exact gaussNorm_le_gaussNorm_add_mul_of_monic hQm hθ0 hθ hQc hG
  have e2 : G.eval₂ ι T / Q'.eval₂ ι T + y =
      (G.eval₂ ι T / Q'.eval₂ ι T + W.eval₂ ι T) + (y - W.eval₂ ι T) := by ring
  have hlt : ‖y - W.eval₂ ι T‖ < ‖G.eval₂ ι T / Q'.eval₂ ι T + W.eval₂ ι T‖ := hW.trans_le h1
  rw [e2, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le]
  exact h1

end
end Desingularization.LogResolution.ArtinSchreierFlows.GaussPointDecomposition
