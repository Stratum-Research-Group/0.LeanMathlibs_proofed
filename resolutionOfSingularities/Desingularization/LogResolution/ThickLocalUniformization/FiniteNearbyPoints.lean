import Desingularization.LogResolution.ThickLocalUniformization.CountableNearbyFiberDefs
import Desingularization.LogResolution.ThickLocalUniformization.ApproximatingPolynomials
import Desingularization.LogResolution.ThickLocalUniformization.ContractionInvariantPoints
import Desingularization.LogResolution.ThickLocalUniformization.FrobeniusPresentation
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Finset

universe u v w

namespace Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.ThickLocalUniformization.FrobeniusPresentationApprox Desingularization.AbsorbingWords

theorem finiteNearbyPointsAgreeingOnPBasis : FiniteNearbyPointsAgreeingOnPBasis.{u, v} := by
  intro p hp κ K Ω _ _ _ _ _ _ _ _ hκ D t ht Q ρ hρ hQ
  classical
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap κ K).injective p
  haveI : CharP Ω p := charP_of_injective_ringHom Q.injective p
  have hp2 : 2 ≤ p := hp.out.two_le
  set S := {Q' : K →+* Ω | (∀ f, ‖Q' f‖ = ‖Q f‖) ∧ (∀ c : κ, ‖Q' (algebraMap κ K c) - Q (algebraMap κ K c)‖ ≤ ρ) ∧
      ∀ i, Q' (t i) = Q (t i)} with hS
  rcases S.eq_empty_or_nonempty with h0 | ⟨Q₁, hQ₁⟩
  · rw [h0]; exact Set.finite_empty
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans (hQ₁.2.1 0)
  obtain ⟨s, f, M, h, σ, P, hf, hσ, hP, hfr⟩ := exists_generators_frobenius_presentation p κ K hκ t ht
  obtain ⟨R, hR1, hR⟩ : ∃ R : ℝ, 1 ≤ R ∧ ∀ i, ‖Q (h i)‖ ≤ R :=
    ⟨1 + ∑ i, ‖Q (h i)‖, le_add_of_nonneg_right (by positivity), fun i =>
      (single_le_sum (f := fun i => ‖Q (h i)‖) (fun _ _ => norm_nonneg _) (mem_univ i)).trans (by linarith)⟩
  let τ : (Fin D → Fin p) → Ω := fun I => Q (pMonomial p t I)
  obtain ⟨T, hT1, hT⟩ : ∃ T : ℝ, 1 ≤ T ∧ ∀ I, ‖τ I‖ ≤ T :=
    ⟨1 + ∑ I, ‖τ I‖, le_add_of_nonneg_right (by positivity), fun I =>
      (single_le_sum (f := fun I => ‖τ I‖) (fun _ _ => norm_nonneg _) (mem_univ I)).trans (by linarith)⟩
  choose L0 hL01 hL0 using fun z : Fin M × (Fin D → Fin p) => exists_norm_evalVia_sub_le_mul (Ω := Ω) (P z.1 z.2) hR1
  obtain ⟨L, hL1, hL⟩ : ∃ L : ℝ, 1 ≤ L ∧ ∀ z, L0 z ≤ L :=
    ⟨1 + ∑ z, L0 z, le_add_of_nonneg_right (sum_nonneg fun z _ => by linarith [hL01 z]), fun z =>
      (single_le_sum (f := L0) (fun z _ => by linarith [hL01 z]) (mem_univ z)).trans (by linarith)⟩
  have hTL : 1 ≤ T * L ^ p := one_le_mul_of_one_le_of_one_le hT1 (one_le_pow₀ hL1)
  set r : ℝ := 1 / (2 * (T * L ^ p)) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := by rw [hr, div_le_one (by positivity)]; linarith
  let Φ : (κ → Ω) → (Fin M → Ω) → Fin M → Ω := fun χ y i => ∑ I, τ I * evalVia χ y (P i I) ^ p
  have key : ∀ (χ χ' : κ → Ω) (y y' : Fin M → Ω) (θ : ℝ), 0 ≤ θ → θ ≤ r → (∀ c, ‖χ c‖ ≤ 1) → (∀ c, ‖χ c - χ' c‖ ≤ θ) →
      (∀ i, ‖y i‖ ≤ R) → (∀ i, ‖y' i‖ ≤ R) → (∀ i, ‖y i - y' i‖ ≤ θ) → ∀ i, ‖Φ χ y i - Φ χ' y' i‖ ≤ θ / 2 := by
    intro χ χ' y y' θ h0 h1 h2 h3 h4 h5 h6 i
    simp only [Φ]
    rw [← sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun I _ => ?_
    rw [← mul_sub, ← sub_pow_char, norm_mul, norm_pow]
    have e1 : ‖evalVia χ y (P i I) - evalVia χ' y' (P i I)‖ ≤ L * θ :=
      (hL0 (i, I) χ χ' y y' θ h0 h2 h3 h4 h5 h6).trans (mul_le_mul_of_nonneg_right (hL _) h0)
    have e2 : θ ^ p ≤ θ * r :=
      (pow_le_pow_of_le_one h0 (h1.trans hr1) hp2).trans (by rw [sq]; exact mul_le_mul_of_nonneg_left h1 h0)
    calc _ ≤ T * (L * θ) ^ p := mul_le_mul (hT I) (pow_le_pow_left₀ (norm_nonneg _) e1 p) (by positivity) (by linarith)
      _ = T * L ^ p * θ ^ p := by rw [mul_pow, mul_assoc]
      _ ≤ T * L ^ p * (θ * r) := mul_le_mul_of_nonneg_left e2 (by linarith)
      _ = θ / 2 := by rw [hr]; field_simp
  let q : κ → Ω := fun c => Q (algebraMap κ K c)
  have hy : ∀ Q' ∈ S, ∀ i, ‖Q' (h i)‖ ≤ R := fun Q' hQ' i => (hQ'.1 _).trans_le (hR i)
  have hc1 : ∀ Q' ∈ S, ∀ c, ‖Q' (algebraMap κ K c)‖ ≤ 1 := fun Q' hQ' c => (hQ'.1 _).trans_le (hQ c)
  have hs1 : ∀ Q' ∈ S, ∀ u ∈ s, ‖Q' (h (σ u))‖ ≤ 1 := fun Q' hQ' u hu => by rw [hσ u hu]; exact hc1 Q' hQ' u
  have hfix : ∀ Q' ∈ S, ∀ i, Q' (h i) = Φ (fun c => Q' (algebraMap κ K c)) (fun i => Q' (h i)) i := by
    intro Q' hQ' i
    conv_lhs => rw [hP i]
    simp only [Φ, map_sum, map_mul, map_pow]
    refine sum_congr rfl fun I _ => ?_
    have e1 : Q' (pMonomial p t I) = τ I := by simp only [τ, pMonomial, map_prod, map_pow, hQ'.2.2]
    have e2 := evalVia_eq_eval₂ (Q'.comp (algebraMap κ K)) (fun i => Q' (h i)) (P i I)
    rw [e1, MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left]
    exact congrArg (fun z => τ I * z ^ p) e2.symm
  have happ : ∀ Q' ∈ S, ∀ n c, ‖Q' (algebraMap κ K c) - MvPolynomial.eval (fun i => Q' (h i)) (approxPoly p s σ f q n c)‖ ≤ ρ ^ (n + 1) :=
    fun Q' hQ' n c => norm_sub_eval_approxPoly_le_pow hf (Q'.comp (algebraMap κ K)) hρ0 hρ.le hQ'.2.1 (fun i => Q' (h i)) (fun u hu => by simp [hσ u hu])
      (hs1 Q' hQ') n c
  have hsep : ∀ Q' ∈ S, ∀ Q'' ∈ S, (∀ i, ‖Q' (h i) - Q'' (h i)‖ ≤ r) → Q' = Q'' := by
    intro Q' hQ' Q'' hQ'' hd
    let δ : Fin M → Ω := fun i => Q' (h i) - Q'' (h i)
    have hδ : ∀ i, ‖Q' (h i) - Q'' (h i)‖ ≤ ‖δ‖ := fun i => norm_le_pi_norm δ i
    have hδr : ‖δ‖ ≤ r := (pi_norm_le_iff_of_nonneg hr0.le).2 hd
    have hk : ∀ c, ‖Q' (algebraMap κ K c) - Q'' (algebraMap κ K c)‖ ≤ ‖δ‖ := by
      intro c
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hρ
      have hn' : ρ ^ (n + 1) ≤ ‖δ‖ + ε :=
        (pow_le_pow_of_le_one hρ0 hρ.le (Nat.le_succ n)).trans (by linarith [norm_nonneg δ])
      have a1 := happ Q' hQ' n c
      have a2 := happ Q'' hQ'' n c
      have a3 := norm_eval_approxPoly_sub_eval_le (p := p) (f := f) (Q := q) (σ := σ) hQ (fun i => Q' (h i)) (fun i => Q'' (h i))
        (hs1 Q' hQ') (hs1 Q'' hQ'') (norm_nonneg δ) hδ n c
      rw [norm_sub_rev] at a2
      exact (norm_sub_le_max_norm_sub _ _ _).trans (max_le (a1.trans hn')
        ((norm_sub_le_max_norm_sub _ _ _).trans (max_le (a3.trans (by linarith)) (a2.trans hn'))))
    have h2 : ‖δ‖ ≤ ‖δ‖ / 2 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
      simp only [δ]
      rw [hfix Q' hQ' i, hfix Q'' hQ'' i]
      exact key _ _ _ _ _ (norm_nonneg δ) hδr (hc1 Q' hQ') hk (hy Q' hQ') (hy Q'' hQ'') hδ i
    have h0 : ‖δ‖ ≤ 0 := by linarith
    have hA : ∀ a ∈ Algebra.adjoin κ (Set.range h), Q' a = Q'' a := by
      intro a ha
      induction ha using Algebra.adjoin_induction with
      | mem x hx => obtain ⟨i, rfl⟩ := hx; exact sub_eq_zero.1 (norm_le_zero_iff.1 ((hδ i).trans h0))
      | algebraMap c => exact sub_eq_zero.1 (norm_le_zero_iff.1 ((hk c).trans h0))
      | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
      | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
    ext x
    obtain ⟨a, ha, b, hb, hb0, e⟩ := hfr x
    have : Q' x * Q' b = Q'' x * Q' b := by rw [← map_mul, e, hA a ha, hA b hb, ← map_mul, e]
    exact mul_right_cancel₀ ((map_ne_zero Q').2 hb0) this
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr0 hρ
  have hn' : ρ ^ (n + 1) ≤ r := (pow_le_pow_of_le_one hρ0 hρ.le (Nat.le_succ n)).trans hn.le
  let G : Fin M → (Fin D → Fin p) → MvPolynomial (Fin M) Ω := fun i I =>
    ∑ d ∈ (P i I).support, approxPoly p s σ f q n ((P i I).coeff d) * ∏ l, MvPolynomial.X l ^ d l
  let Ψ : (Fin M → Ω) → Fin M → Ω := fun y => Φ (fun c => MvPolynomial.eval y (approxPoly p s σ f q n c)) y
  have hΨ : ∀ y i, Ψ y i = MvPolynomial.eval y (∑ I, MvPolynomial.C (τ I) * G i I ^ p) := by
    intro y i
    simp only [Ψ, Φ, G, evalVia, map_sum, map_mul, map_pow, map_prod, MvPolynomial.eval_C, MvPolynomial.eval_X]
  have hex : ∀ Q' ∈ S, ∃ z, Ψ z = z ∧ ∀ i, ‖z i - Q' (h i)‖ ≤ r := by
    intro Q' hQ'
    have hb : ∀ y ∈ Metric.closedBall (fun i => Q' (h i)) r, ∀ i, ‖y i - Q' (h i)‖ ≤ r := fun y hy i => by
      rw [Metric.mem_closedBall, dist_pi_le_iff hr0.le] at hy
      simpa only [dist_eq_norm] using hy i
    have hle : ∀ (a b : Ω) (C : ℝ), 1 ≤ C → ‖a - b‖ ≤ r → ‖b‖ ≤ C → ‖a‖ ≤ C := fun a b C hC h1 h2 => by
      have := norm_sub_le_max_norm_sub a b 0
      rw [sub_zero, sub_zero] at this
      exact this.trans (max_le (h1.trans (hr1.trans hC)) h2)
    obtain ⟨z, hz, hz'⟩ := exists_mem_closedBall_apply_eq_self_of_half_contraction Ψ (fun i => Q' (h i)) hr0.le (fun y hy₁ y' hy₂ => by
      have b1 : ∀ u ∈ s, ‖y (σ u)‖ ≤ 1 := fun u hu => hle _ _ 1 le_rfl (hb y hy₁ _) (hs1 Q' hQ' u hu)
      have b2 : ∀ u ∈ s, ‖y' (σ u)‖ ≤ 1 := fun u hu => hle _ _ 1 le_rfl (hb y' hy₂ _) (hs1 Q' hQ' u hu)
      have b3 : ∀ i, ‖y i - y' i‖ ≤ dist y y' := fun i => by rw [← dist_eq_norm]; exact dist_le_pi_dist y y' i
      have b4 : dist y y' ≤ r := (dist_pi_le_iff hr0.le).2 fun i => by
        rw [dist_eq_norm]
        exact (norm_sub_le_max_norm_sub _ (Q' (h i)) _).trans (max_le (hb y hy₁ i) (by rw [norm_sub_rev]; exact hb y' hy₂ i))
      refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
      rw [dist_eq_norm]
      exact key _ _ _ _ _ dist_nonneg b4 (norm_eval_approxPoly_le_one hQ y b1 n) (norm_eval_approxPoly_sub_eval_le hQ y y' b1 b2 dist_nonneg b3 n)
        (fun i => hle _ _ R hR1 (hb y hy₁ i) (hy Q' hQ' i)) (fun i => hle _ _ R hR1 (hb y' hy₂ i) (hy Q' hQ' i)) b3 i)
      ((dist_pi_le_iff (by positivity)).2 fun i => by
        rw [dist_eq_norm, norm_sub_rev]
        conv_lhs => rw [hfix Q' hQ' i]
        exact key _ _ _ _ r hr0.le le_rfl (hc1 Q' hQ') (fun c => (happ Q' hQ' n c).trans hn') (hy Q' hQ') (hy Q' hQ')
          (fun i => by simpa using hr0.le) i)
    exact ⟨z, hz', hb z hz⟩
  choose! z hz1 hz2 using hex
  refine Set.Finite.of_finite_image (f := z) ((finite_setOf_eq_eval_sum_C_mul_pow_char p τ G).subset ?_) fun Q' hQ' Q'' hQ'' e => ?_
  · rintro _ ⟨Q', hQ', rfl⟩ i
    rw [← hΨ, hz1 Q' hQ']
  · refine hsep Q' hQ' Q'' hQ'' fun i => (norm_sub_le_max_norm_sub _ (z Q' i) _).trans (max_le ?_ ?_)
    · rw [norm_sub_rev]; exact hz2 Q' hQ' i
    · rw [e]; exact hz2 Q'' hQ'' i

theorem countableNearbyFiberOfFinite : CountableNearbyFiberOfEssFiniteType.{u, v, w} := by
  intro p _ k g K Ω _ _ _ _ _ _ _ _ _ _ _ hg D t ht Q hQ
  have hfin : ∀ m : ℕ, {Q' : K →ₐ[k] Ω | (∀ f, ‖Q' f‖ = ‖Q f‖) ∧
      (∀ c : g, ‖Q' (algebraMap g K c) - Q (algebraMap g K c)‖ ≤ 1 - 1 / ((m : ℝ) + 1)) ∧ ∀ i, Q' (t i) = Q (t i)}.Finite := by
    intro m
    have := finiteNearbyPointsAgreeingOnPBasis p g K Ω hg D t ht (Q : K →+* Ω) (1 - 1 / ((m : ℝ) + 1)) (sub_lt_self _ (by positivity)) hQ
    exact Set.Finite.of_finite_image (f := fun Q' : K →ₐ[k] Ω => (Q' : K →+* Ω))
      (this.subset (by rintro _ ⟨Q', hQ', rfl⟩; exact hQ')) (AlgHom.coe_ringHom_injective.injOn)
  refine (Set.countable_iUnion fun m => (hfin m).countable).mono ?_
  rintro Q' ⟨hN, hQt⟩
  obtain ⟨θ, hθ, hb⟩ := id hN
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (K := ℝ) (sub_pos.2 (max_lt hθ zero_lt_one))
  refine Set.mem_iUnion.2 ⟨m, hN.norm_eq, fun c => (hb _).trans ?_, hQt⟩
  calc θ * ‖Q (algebraMap g K c)‖ ≤ max θ 0 * 1 :=
        mul_le_mul (le_max_left _ _) (hQ c) (norm_nonneg _) (le_max_right _ _)
    _ ≤ _ := by linarith

end Desingularization.LogResolution.ThickLocalUniformization
