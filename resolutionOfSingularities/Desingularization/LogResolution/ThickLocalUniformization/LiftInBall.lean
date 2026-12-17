import Desingularization.LogResolution.ThickLocalUniformization.WeightedTaylorBounds
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.DualDerivations
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Matrix

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem norm_det_le_one (M : Matrix ι ι F) (h : ∀ i j, ‖M i j‖ ≤ 1) : ‖M.det‖ ≤ 1 := by
  have : M = (unitBallSubring F).subtype.mapMatrix (Matrix.of fun i j => (⟨M i j, h i j⟩ : unitBallSubring F)) := by ext i j; rfl
  rw [this, ← RingHom.map_det]; exact (Matrix.of fun i j => (⟨M i j, h i j⟩ : unitBallSubring F)).det.2

theorem norm_adjugate_le_one (M : Matrix ι ι F) (h : ∀ i j, ‖M i j‖ ≤ 1) (i j : ι) : ‖M.adjugate i j‖ ≤ 1 := by
  have : M = (unitBallSubring F).subtype.mapMatrix (Matrix.of fun i j => (⟨M i j, h i j⟩ : unitBallSubring F)) := by ext i j; rfl
  rw [this, ← RingHom.map_adjugate]; exact ((Matrix.of fun i j => (⟨M i j, h i j⟩ : unitBallSubring F)).adjugate i j).2

omit [DecidableEq ι] in
theorem norm_mulVec_le (M : Matrix ι ι F) (h : ∀ i j, ‖M i j‖ ≤ 1) (z : ι → F) {c : ℝ} (hc : 0 ≤ c) (hz : ∀ i, ‖z i‖ ≤ c) (i : ι) :
    ‖(M *ᵥ z) i‖ ≤ c := norm_sum_le_of_le _ _ hc fun j _ => (norm_mul_le_of_le (h i j) (hz j)).trans (one_mul _).le

theorem exists_norm_le_and_eq_of_linearPart [CompleteSpace F] (M : Matrix ι ι F) (hM : ∀ i j, ‖M i j‖ ≤ 1) (G : (ι → F) → ι → F) (q : ι → F) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ < ‖M.det‖ ^ 2) (hq : ∀ i, ‖q i‖ ≤ δ)
    (h0 : ∀ z, ‖z‖ ≤ δ / ‖M.det‖ → ∀ i, ‖G z i - (M *ᵥ z) i‖ ≤ δ / ‖M.det‖ * ‖z‖)
    (h1 : ∀ z z', ‖z‖ ≤ δ / ‖M.det‖ → ‖z'‖ ≤ δ / ‖M.det‖ →
      ∀ i, ‖G z i - G z' i - (M *ᵥ (z - z')) i‖ ≤ δ / ‖M.det‖ * ‖z - z'‖) :
    ∃ z, ‖z‖ ≤ δ / ‖M.det‖ ∧ G z = q := by
  set j := M.det with hj
  have hj0 : 0 < ‖j‖ := by
    rcases (norm_nonneg j).lt_or_eq with h | h
    · exact h
    · rw [← h] at hδ; norm_num at hδ; linarith
  have hjne : j ≠ 0 := norm_pos_iff.1 hj0
  set r := δ / ‖j‖ with hr
  have hr0 : 0 ≤ r := by positivity
  have hrj : r < ‖j‖ := by rw [hr, div_lt_iff₀ hj0]; nlinarith
  have hadj : ∀ z, M.adjugate *ᵥ (M *ᵥ z) = j • z := fun z => by
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  let T : (ι → F) → ι → F := fun z => z - j⁻¹ • (M.adjugate *ᵥ (G z - q))
  have bound : ∀ (y : ι → F) (c : ℝ), 0 ≤ c → (∀ i, ‖y i‖ ≤ c) → ‖j⁻¹ • (M.adjugate *ᵥ y)‖ ≤ c / ‖j‖ := by
    intro y c hc hy
    rw [norm_smul, norm_inv, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hc).2 (norm_mulVec_le _ (norm_adjugate_le_one M hM) y hc hy)) (by positivity)
  have hT0 : ∀ z, T z = -(j⁻¹ • (M.adjugate *ᵥ (G z - M *ᵥ z - q))) := fun z => by
    simp only [T, mulVec_sub, hadj, smul_sub, smul_smul, inv_mul_cancel₀ hjne, one_smul]; abel
  have hT1 : ∀ z z', T z - T z' = -(j⁻¹ • (M.adjugate *ᵥ (G z - G z' - M *ᵥ (z - z')))) := fun z z' => by
    simp only [T, mulVec_sub, hadj, smul_sub, smul_smul, inv_mul_cancel₀ hjne, one_smul]; abel
  have hmem : ∀ z : ι → F, z ∈ Metric.closedBall (0 : ι → F) r ↔ ‖z‖ ≤ r := fun z => mem_closedBall_zero_iff
  have hm : Set.MapsTo T (Metric.closedBall 0 r) (Metric.closedBall 0 r) := fun z hz => by
    rw [hmem] at hz ⊢
    rw [hT0, norm_neg]
    refine bound _ δ hδ0 fun i => norm_sub_le_of_le ((h0 z hz i).trans ?_) (hq i)
    have : r * ‖j‖ = δ := div_mul_cancel₀ _ hj0.ne'
    nlinarith [norm_nonneg z]
  let K : NNReal := ⟨r / ‖j‖, by positivity⟩
  have hc : ContractingWith K (hm.restrict T _ _) := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun y y' => ?_⟩
    · show (K : ℝ) < 1
      exact (div_lt_one hj0).2 hrj
    · show dist (T y) (T y') ≤ r / ‖j‖ * dist (y : ι → F) y'
      rw [dist_eq_norm, dist_eq_norm, hT1, norm_neg, div_mul_eq_mul_div]
      exact bound _ _ (by positivity) fun i => h1 _ _ ((hmem _).1 y.2) ((hmem _).1 y'.2) i
  obtain ⟨z, hz, hfix, -⟩ := hc.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hm
    (Metric.mem_closedBall_self hr0) (edist_ne_top _ _)
  refine ⟨z, (hmem z).1 hz, ?_⟩
  have h2 : j⁻¹ • (M.adjugate *ᵥ (G z - q)) = 0 := sub_eq_self.1 hfix
  have h3 : M.adjugate *ᵥ (G z - q) = 0 := (smul_eq_zero.1 h2).resolve_left (inv_ne_zero hjne)
  have h4 : j • (G z - q) = 0 := by
    have := congrArg (M *ᵥ ·) h3
    simpa only [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, mulVec_zero] using this
  exact sub_eq_zero.1 ((smul_eq_zero.1 h4).resolve_left hjne)
end

theorem existsLiftInBall (p : ℕ) [Fact p.Prime] : ExistsLiftInBall.{u} p := by
  intro R R' F _ _ _ _ _ _ _ _ ι ι' _ _ _ _ φ t ν t' ν' e d' A ht ht' hd hν hA P Q θ δ hP hQ hν0 hθ hQP hδ0 hco hδ
  have hsp : SpansByPMonomials p t' := fun f => (ht' f).exists
  let M : Matrix ι ι F := P.mapMatrix A
  have hM : ∀ i j, ‖M i j‖ ≤ 1 := fun i j => hP _
  have hdet : P A.det = M.det := RingHom.map_det P A
  rw [hdet] at hδ ⊢
  have hj1 : ‖M.det‖ ≤ 1 := norm_det_le_one M hM
  have hj0 : 0 < ‖M.det‖ := by
    rcases (norm_nonneg M.det).lt_or_eq with h | h
    · exact h
    · rw [← h] at hδ; norm_num at hδ; linarith
  set r := δ / ‖M.det‖ with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [hr, div_lt_iff₀ hj0]; nlinarith
  have hrd : r * ‖M.det‖ = δ := div_mul_cancel₀ _ hj0.ne'
  let Pt : (ι → F) → (R' →+* F) → Prop := fun z σ =>
    (∀ j, σ (t' j) = P (t' j) + P (ν' j) * z (e.symm j)) ∧ (∀ f, ‖σ f‖ ≤ 1) ∧ ∀ f, ‖σ f - P f‖ ≤ r
  have hz : ∀ (z : ι → F) (c : ℝ), ‖z‖ ≤ c → ∀ j, ‖P (ν' j) * z (e.symm j)‖ ≤ c * ‖P (ν' j)‖ := fun z c h j => by
    rw [mul_comm c]; exact norm_mul_le_of_le le_rfl ((norm_le_pi_norm z _).trans h)
  have hle : ∀ (c : ℝ) j, 0 ≤ c → c * ‖P (ν' j)‖ ≤ c := fun c j hc => by nlinarith [hP (ν' j), norm_nonneg (P (ν' j))]
  have hex : ∀ z : ι → F, ∃ σ, ‖z‖ ≤ r → Pt z σ := fun z => by
    by_cases h : ‖z‖ ≤ r
    · obtain ⟨σ, h1⟩ := existsPointWithCoordinates p R' F t' ht' P hP (fun j => P (t' j) + P (ν' j) * z (e.symm j)) r hr0 hr1 fun j => by
        rw [add_sub_cancel_left]; exact (hz z r h j).trans (hle r j hr0)
      exact ⟨σ, fun _ => h1⟩
    · exact ⟨P, fun h' => absurd h' h⟩
  choose σ hσ using hex
  have hP0 : Pt 0 P := ⟨fun j => by simp, hP, fun f => by simpa using hr0⟩
  have key : ∀ z z' s s', ‖z‖ ≤ r → ‖z'‖ ≤ r → Pt z s → Pt z' s' → ∀ i,
      ‖(s (φ (t i)) - s' (φ (t i))) / P (φ (ν i)) - (M *ᵥ (z - z')) i‖ ≤ r * ‖z - z'‖ := by
    intro z z' s s' h h' hs hs' i
    have hε : ‖z - z'‖ ≤ r := (pi_norm_le_iff_of_nonneg hr0).2 fun i =>
      norm_sub_le_of_le ((norm_le_pi_norm z i).trans h) ((norm_le_pi_norm z' i).trans h')
    have hdiff : ∀ j, s (t' j) - s' (t' j) = P (ν' j) * (z - z') (e.symm j) := fun j => by
      rw [hs.1, hs'.1, Pi.sub_apply]; ring
    have c3 : ∀ j, ‖s (t' j) - s' (t' j)‖ ≤ ‖z - z'‖ * ‖P (ν' j)‖ := fun j => by rw [hdiff]; exact hz _ _ le_rfl j
    have h3 : ∀ f, ‖s f - s' f‖ ≤ ‖z - z'‖ := normSubLeOfCoordinates p R' F t' hsp s' s hs'.2.1 hs.2.1 r _ hr1 (norm_nonneg _)
      (fun f => by
        have : s f - s' f = (s f - P f) - (s' f - P f) := by ring
        rw [this]; exact norm_sub_le_of_le (hs.2.2 f) (hs'.2.2 f))
      fun j => (c3 j).trans (hle _ j (norm_nonneg _))
    have hrel : ‖s (φ (t i)) - s' (φ (t i)) - linearTerm t' d' P s s' (φ (t i))‖ ≤ r * ‖z - z'‖ * ‖P (φ (ν i))‖ := by
      rcases hν i with h1 | ⟨h1, h2⟩
      · rw [h1, map_one, map_one, norm_one]
        exact (weightedTaylorBounds_one hsp hd hP (norm_nonneg _) hε hr1.le hs.2.2 hs'.2.2 h3 _).hx
      · rw [h1]
        exact (weightedTaylorBounds_of_mem_logMonomialSubmonoid hsp hd hP (norm_nonneg _) hε hr1.le hs.2.2 hs'.2.2 h3
          (fun j => by rw [hs.1, add_sub_cancel_left]; exact hz _ _ h j)
          (fun j => by rw [hs'.1, add_sub_cancel_left]; exact hz _ _ h' j) c3 h2).hx
    have hlin : linearTerm t' d' P s s' (φ (t i)) = P (φ (ν i)) * (M *ᵥ (z - z')) i := by
      unfold linearTerm
      rw [← e.sum_comp, mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := congrArg P (hA i j)
      rw [map_mul, map_mul] at this
      rw [hdiff, Equiv.symm_apply_apply, ← mul_assoc, ← mul_assoc, mul_comm (P (d' _ _)), ← this]; rfl
    have hpos : 0 < ‖P (φ (ν i))‖ := norm_pos_iff.2 (hν0 i)
    have : (s (φ (t i)) - s' (φ (t i))) / P (φ (ν i)) - (M *ᵥ (z - z')) i =
        (s (φ (t i)) - s' (φ (t i)) - linearTerm t' d' P s s' (φ (t i))) / P (φ (ν i)) := by
      rw [hlin]; field_simp [hν0 i]
    rw [this, norm_div, div_le_iff₀ hpos]; exact hrel
  obtain ⟨z, hzr, hG⟩ := exists_norm_le_and_eq_of_linearPart M hM (fun z i => (σ z (φ (t i)) - P (φ (t i))) / P (φ (ν i)))
    (fun i => (Q (t i) - P (φ (t i))) / P (φ (ν i))) hδ0 hδ
    (fun i => by rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (hν0 i))]; exact hco i)
    (fun z h i => by simpa using key z 0 _ _ h (by simpa using hr0) (hσ z h) hP0 i)
    (fun z z' h h' i => by
      have := key z z' _ _ h h' (hσ z h) (hσ z' h') i
      rwa [← sub_div, sub_sub_sub_cancel_right])
  obtain ⟨h1, h2, h3⟩ := hσ z hzr
  refine ⟨σ z, ?_, h2, fun f => ?_, fun j => ?_⟩
  · ext f
    have hm : max θ r < 1 := max_lt hθ hr1
    have := normSubLeOfCoordinates p R F t ht Q ((σ z).comp φ) hQ (fun f => h2 _) (max θ r) 0 hm le_rfl (fun f => by
      have : (σ z).comp φ f - Q f = (σ z (φ f) - P (φ f)) - (Q f - P (φ f)) := by simp
      rw [this]; exact norm_sub_le_of_le ((h3 _).trans (le_max_right _ _)) ((hQP f).trans (le_max_left _ _))) (fun i => by
      have := (div_left_inj' (hν0 i)).1 (congrFun hG i)
      rw [RingHom.comp_apply, sub_left_inj.1 this]; simp) f
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  · rw [← hrd]; exact mul_le_mul_of_nonneg_right (h3 f) hj0.le
  · rw [h1, add_sub_cancel_left, ← hrd, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (hz z r hzr j) hj0.le

section
variable (p : ℕ) [Fact p.Prime] {R F : Type u} [CommRing R] [CharP R p] [NormedField F] [IsUltrametricDist F] [CharP F p]
  {ι : Type} [Fintype ι] [DecidableEq ι] {t ν : ι → R}

theorem eq_of_coordinates_eq (ht : SpansByPMonomials p t) {P Q : R →+* F} (hP : ∀ f, ‖P f‖ ≤ 1) (hQ : ∀ f, ‖Q f‖ ≤ 1) {θ : ℝ} (hθ : θ < 1)
    (hc : ∀ f, ‖Q f - P f‖ ≤ θ) (h : ∀ i, Q (t i) = P (t i)) : Q = P := by
  ext f
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (normSubLeOfCoordinates p R F t ht P Q hP hQ θ 0 hθ le_rfl hc (fun i => by simp [h i]) f))

end

end Desingularization.LogResolution.ThickLocalUniformization.DualDerivations
