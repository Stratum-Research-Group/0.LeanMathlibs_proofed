import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ThickLocalUniformization.UniformPolynomialLimit
open MvPolynomial
open scoped NNReal

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.GaussBounds
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions Desingularization.LogResolution.ThickLocalUniformization.CoefficientNormBounds

theorem exists_ne_zero_valuation_lt_of_exists {K : Type u} [Field K] (v : Valuation K ℝ≥0) (hx : ∃ x : K, x ≠ 0 ∧ v x < 1) {a b c : ℝ≥0} (hc : 0 < c) :
    ∃ μ : K, μ ≠ 0 ∧ v μ < 1 ∧ a * v μ < 1 ∧ b * v μ < c := by
  obtain ⟨x, h0, h1⟩ := hx
  have hδ : 0 < min 1 (min (a + 1)⁻¹ (c * (b + 1)⁻¹)) := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ h1
  rw [lt_min_iff, lt_min_iff, ← map_pow] at hn
  obtain ⟨k1, k2, k3⟩ := hn
  refine ⟨x ^ n, pow_ne_zero _ h0, k1, ?_, ?_⟩
  · rw [lt_inv_comm₀ ((Valuation.pos_iff v).2 (pow_ne_zero _ h0)) (by positivity), ← one_div,
      lt_div_iff₀ ((Valuation.pos_iff v).2 (pow_ne_zero _ h0))] at k2
    exact lt_of_le_of_lt (mul_le_mul_left le_self_add _) k2
  · rw [← div_eq_mul_inv, lt_div_iff₀ (by positivity), mul_comm] at k3
    exact lt_of_le_of_lt (mul_le_mul_left le_self_add _) k3

set_option maxHeartbeats 1600000 in
theorem exists_act_eq_mul_isPresentedFunctionWithResidue_one (p e' : ℕ) [hp : Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (t₀ : TaylorDatum κ p e') (K : Type u) [Field K]
    [Algebra κ K] [CharP K p] (v : Valuation K ℝ≥0) [Algebra κ v.integer]
    (hκ : ∀ c : κ, ((algebraMap κ v.integer c : v.integer) : K) = algebraMap κ K c) (hx : ∃ x : K, x ≠ 0 ∧ v x < 1)
    {D : ℕ} (t : Fin D → K) (F : Type u) [NormedField F] [IsUltrametricDist F] [CompleteSpace F] (e : ℕ)
    (act : (K →+* F) → (Fin e → F) → (K →+* F)) (τ : Fin D → MvPolynomial (Fin e) K)
    (P₀ : K →+* F) (s₀ : Fin e → F) (g₀ : IsIsometricPolydiscPoint v P₀ s₀)
    (hG₀ : ∀ (q : MvPolynomial (Fin e) K) d, ‖P₀ (q.coeff d)‖ ≤ ‖eval₂ P₀ s₀ q‖)
    (hτ : ∀ P s, IsIsometricPolydiscPoint v P s → ∀ i, act P s (t i) = eval₂ P s (τ i))
    (hl : ∀ P s, IsIsometricPolydiscPoint v P s → ∃ ρ : ℝ, ρ < 1 ∧ ∀ c : κ, ‖act P s (algebraMap κ K c) - P (algebraMap κ K c)‖ ≤ ρ)
    (hA : ∀ f, IsUniformPolynomialLimit v act f) (hT : ∀ f, IsUniformlyGradedTrivial v act f) {M : ℕ} (H : Fin M ⊕ Fin e' → K)
    (hHs : ∀ b, H (.inr b) = algebraMap κ K (t₀.s b)) (P' : Fin M ⊕ Fin e' → (Fin D → Fin p) → MvPolynomial (Fin M) κ)
    (hH : ∀ j, H j = ∑ I, (∏ i, t i ^ (I i : ℕ)) * aeval (H ∘ .inl) (P' j I) ^ p)
    (G : MvPolynomial (Fin M) κ) (f : K) (hfG : f = aeval (H ∘ .inl) G) (hf : f ≠ 0) :
    ∃ g : (MvPolynomial (Fin e) v.integer →+* F) → F, IsPresentedFunctionWithResidue κ (smallConstantsIdeal v e) g 1 ∧
      ∀ P s, IsIsometricPolydiscPoint v P s → act P s f = P f * g (eval₂Hom (P.comp v.integer.subtype) s) := by
  classical
  have hvκ : ∀ c : κ, v (algebraMap κ K c) ≤ 1 := fun c => by rw [← hκ]; exact (algebraMap κ v.integer c).2
  have B1 := isUltrametricBoundFamily_gaussBound v (e := e)
  choose θb hθ0 hθ1 hθ using fun b : Fin e' => exists_norm_act_sub_le_mul_of_isUniformlyGradedTrivial (hT (H (.inr b)))
  obtain ⟨θf, hf0, hf1, hf2⟩ := exists_norm_act_sub_le_mul_of_isUniformlyGradedTrivial (hT f)
  let θ : ℝ≥0 := Finset.univ.sup fun b => (⟨θb b, hθ0 b⟩ : ℝ≥0)
  have hθlt : θ < 1 := (Finset.sup_lt_iff (by simp)).2 fun b _ => by exact_mod_cast hθ1 b
  have hZ : ∀ P s, IsIsometricPolydiscPoint v P s → ∀ b, ‖act P s (H (.inr b)) - P (H (.inr b))‖ ≤ θ := fun P s g b => by
    refine (hθ b P s g).trans ((mul_le_of_le_one_right (hθ0 b) ?_).trans ?_)
    · rw [hHs]; exact_mod_cast hvκ _
    · exact_mod_cast (Finset.le_sup (f := fun b => (⟨θb b, hθ0 b⟩ : ℝ≥0)) (Finset.mem_univ b) : (⟨θb b, hθ0 b⟩ : ℝ≥0) ≤ θ)
  let c0 : ℝ≥0 := 1 + ∑ j, v (H j)
  have hc0 : 1 ≤ c0 := le_self_add
  have hcH : ∀ j, v (H j) ≤ c0 := fun j =>
    (Finset.single_le_sum (f := fun j => v (H j)) (fun _ _ => zero_le) (Finset.mem_univ j)).trans le_add_self
  let nn : ℕ := max G.totalDegree (Finset.univ.sup fun x : (Fin M ⊕ Fin e') × (Fin D → Fin p) => (P' x.1 x.2).totalDegree)
  let τI : (Fin D → Fin p) → MvPolynomial (Fin e) K := fun I => ∏ i, τ i ^ (I i : ℕ)
  choose rI hrI using fun I => exists_gaussBound (v := v) (τI I)
  let cτ : ℝ≥0 := Finset.univ.sup rI
  have hcτ : ∀ I, gaussBound v e cτ (τI I) := fun I => B1.mono (hrI I) (Finset.le_sup (Finset.mem_univ I))
  have hvf : 0 < v f := (Valuation.pos_iff v).2 hf
  obtain ⟨μ, hμ0, hm1, hm2, hm3⟩ := exists_ne_zero_valuation_lt_of_exists v hx (a := cτ * (c0 ^ nn) ^ p) (b := c0 ^ nn) hvf
  have hm0 : 0 < v μ := (Valuation.pos_iff v).2 hμ0
  have hθ' : max θ (v μ) < 1 := max_lt hθlt hm1
  obtain ⟨M', hM'⟩ := exists_pow_lt_of_lt_one hm0 hθ'
  have hM1 : max θ (v μ) ^ (M' + 1) ≤ v μ := by
    rw [pow_succ]; exact (mul_le_of_le_one_right zero_le hθ'.le).trans hM'.le
  have hε : (0 : ℝ) < (v μ / 2 : ℝ≥0) := by exact_mod_cast half_pos hm0
  have hεm : v μ / 2 < v μ := half_lt_self hm0
  choose H0 hH0 using fun j => hA (H j) _ hε
  let Cs : Finset κ := G.coeffs ∪ Finset.univ.biUnion fun x : (Fin M ⊕ Fin e') × (Fin D → Fin p) => (P' x.1 x.2).coeffs
  let α := (Fin M ⊕ Fin e') ⊕ Fin e'
  let ρ := Cs × Fin e'
  let B := MvPolynomial (Fin e) K
  have B2 := B1.coeffBound (α ⊕ ρ)
  let φ : ρ → MvPowerSeries (Fin e') κ := fun l => tailSeries M' (t₀.T l.1) l.2
  let arg : ∀ _ : ρ, Fin e' → α := fun _ b => .inr b
  let W : Fin M ⊕ Fin e' → MvPolynomial (α ⊕ ρ) B := fun j => C (C μ) * X (.inl (.inl j))
  let Hp : Fin M ⊕ Fin e' → MvPolynomial (α ⊕ ρ) B := fun j => C (H0 j) + W j
  let z0 : Fin e' → B := fun b => H0 (.inr b) - C (H (.inr b))
  let Zp : Fin e' → MvPolynomial (α ⊕ ρ) B := fun b => C (z0 b) + W (.inr b)
  let cst0 : κ → B := fun c => ∑ d ∈ box e' M', C (algebraMap κ K (t₀.T c d)) * ∏ b, z0 b ^ d b
  let cst : κ → MvPolynomial (α ⊕ ρ) B := fun c => if h : c ∈ Cs then
    ∑ d ∈ box e' M', C (C (algebraMap κ K (t₀.T c d))) * ∏ b, Zp b ^ d b + ∑ i, Zp i ^ (M' + 1) * X (.inr (⟨c, h⟩, i)) else 0
  let Q : MvPolynomial (Fin M) κ → MvPolynomial (α ⊕ ρ) B := fun G' => evalWithConstants cst (Hp ∘ .inl) G'
  let Q0 : MvPolynomial (Fin M) κ → B := fun G' => evalWithConstants cst0 (H0 ∘ .inl) G'
  have bW : ∀ j, coeffBound (gaussBound v e) _ (v μ) (W j) := fun j => by
    simpa using B2.mul (coeffBound_C B1 (coeffBound_C (isUltrametricBoundFamily_valuation_le v) (le_refl (v μ)))) (coeffBound_X B1 _)
  have bH0 : ∀ j, gaussBound v e c0 (H0 j) := fun j => gaussBound_of_norm_eval₂Hom_le g₀ hG₀ (by
    have : eval₂Hom P₀ s₀ (H0 j) = act P₀ s₀ (H j) - (act P₀ s₀ (H j) - eval₂ P₀ s₀ (H0 j)) :=
      (sub_sub_cancel _ _).symm
    rw [this]
    exact norm_sub_le_of_norm_le (by rw [norm_act_eq_of_isUniformlyGradedTrivial (hT _) g₀]; exact_mod_cast hcH j)
      ((hH0 j _ _ g₀).trans (by exact_mod_cast (hεm.le.trans hm1.le).trans hc0)))
  have bz0 : ∀ b, gaussBound v e (max θ (v μ)) (z0 b) := fun b => gaussBound_of_norm_eval₂Hom_le g₀ hG₀ (by
    have : eval₂Hom P₀ s₀ (z0 b) = (act P₀ s₀ (H (.inr b)) - P₀ (H (.inr b))) -
        (act P₀ s₀ (H (.inr b)) - eval₂ P₀ s₀ (H0 (.inr b))) := by
      simp only [z0]; rw [map_sub, coe_eval₂Hom, eval₂_C]; ring
    rw [this]
    exact norm_sub_le_of_norm_le ((hZ _ _ g₀ b).trans (by exact_mod_cast le_max_left _ _))
      ((hH0 _ _ _ g₀).trans (by exact_mod_cast hεm.le.trans (le_max_right _ _))))
  have bZp : ∀ b, coeffBound (gaussBound v e) _ (max θ (v μ)) (Zp b) := fun b =>
    B2.add (coeffBound_C B1 (bz0 b)) (B2.mono (bW _) (le_max_right _ _))
  have dH : ∀ j, BoundedWithCloseDifference (coeffBound (gaussBound v e) _) c0 (v μ) (Hp j) (C (H0 j)) := fun j =>
    ⟨B2.add (coeffBound_C B1 (bH0 j)) (B2.mono (bW j) (hm1.le.trans hc0)), coeffBound_C B1 (bH0 j), by
      simpa [Hp] using B2.mono (bW j) (le_mul_of_one_le_left zero_le hc0)⟩
  have dZ : ∀ b, BoundedWithCloseDifference (coeffBound (gaussBound v e) _) 1 (v μ) (Zp b) (C (z0 b)) := fun b =>
    ⟨B2.mono (bZp b) hθ'.le, coeffBound_C B1 (B1.mono (bz0 b) hθ'.le), by simpa [Zp] using bW (.inr b)⟩
  have dC : ∀ c ∈ Cs, BoundedWithCloseDifference (coeffBound (gaussBound v e) _) 1 (v μ) (cst c) (C (cst0 c)) := fun c hc => by
    have d1 : BoundedWithCloseDifference (coeffBound (gaussBound v e) (α ⊕ ρ)) 1 (v μ) (∑ d ∈ box e' M', C (C (algebraMap κ K (t₀.T c d))) * ∏ b, Zp b ^ d b)
        (C (cst0 c)) := by
      simp only [cst0, map_sum, map_mul, map_prod, map_pow]
      refine BoundedWithCloseDifference.sum B2 _ _ _ fun d _ => ?_
      exact ((BoundedWithCloseDifference.refl B2 (coeffBound_C B1 (coeffBound_C (isUltrametricBoundFamily_valuation_le v) (hvκ _)))).mul B2 (BoundedWithCloseDifference.prod_pow B2 Finset.univ _ _ d dZ)).mono B2
        (le_of_eq (by simp))
    have d2 : coeffBound (gaussBound v e) (α ⊕ ρ) (v μ) (∑ i, Zp i ^ (M' + 1) * X (.inr (⟨c, hc⟩, i))) :=
      B2.sum _ _ fun i _ => B2.mono (B2.mul (B2.pow (bZp i) _) (coeffBound_X B1 _)) (by simpa using hM1)
    simp only [cst, dif_pos hc]
    refine ⟨B2.add d1.1 (B2.mono d2 hm1.le), d1.2.1, ?_⟩
    rw [add_sub_right_comm]; exact B2.add d1.2.2 (by simpa using d2)
  have dQ : ∀ G' : MvPolynomial (Fin M) κ, G'.coeffs ⊆ Cs → G'.totalDegree ≤ nn →
      coeffBound (gaussBound v e) _ (c0 ^ nn * v μ) (Q G' - C (Q0 G')) := fun G' h1 h2 => by
    simp only [Q, Q0, map_evalWithConstants]
    exact (BoundedWithCloseDifference.evalWithConstants B2 hc0 cst (C ∘ cst0) (Hp ∘ Sum.inl)
      (C ∘ H0 ∘ Sum.inl) G' (fun i => dH (Sum.inl i))
      (fun d hd => dC (G'.coeff d) (h1 (coeff_mem_coeffs d (mem_support_iff.1 hd)))) h2).2.2
  have sP : ∀ j I, (P' j I).coeffs ⊆ Cs := fun j I => (Finset.subset_biUnion_of_mem
    (fun x : (Fin M ⊕ Fin e') × (Fin D → Fin p) => (P' x.1 x.2).coeffs) (Finset.mem_univ (j, I))).trans Finset.subset_union_right
  have tP : ∀ j I, (P' j I).totalDegree ≤ nn := fun j I => (Finset.le_sup
    (f := fun x : (Fin M ⊕ Fin e') × (Fin D → Fin p) => (P' x.1 x.2).totalDegree) (Finset.mem_univ (j, I))).trans (le_max_right _ _)
  let Y : (K →+* F) → (Fin e → F) → α → F := fun P s =>
    Sum.elim (fun j => (act P s (H j) - eval₂ P s (H0 j)) / P μ) fun b => act P s (H (.inr b)) - P (H (.inr b))
  let val : (K →+* F) → (Fin e → F) → α ⊕ ρ → F := fun P s =>
    Sum.elim (Y P s) (seriesValue (fun _ => e') arg φ (eval₂Hom (P.comp v.integer.subtype) s) (Y P s))
  let ev : (K →+* F) → (Fin e → F) → MvPolynomial (α ⊕ ρ) B →+* F := fun P s => eval₂Hom (eval₂Hom P s) (val P s)
  have hπκ : ∀ (P : K →+* F) (s : Fin e → F) (c : κ), eval₂Hom (P.comp v.integer.subtype) s
      (algebraMap κ (MvPolynomial (Fin e) v.integer) c) = P (algebraMap κ K c) := fun P s c => by
    simp [MvPolynomial.algebraMap_apply, hκ]
  have hPκ : ∀ (P : K →+* F) (s : Fin e → F), IsIsometricPolydiscPoint v P s → ∀ c : κ, ‖P (algebraMap κ K c)‖ ≤ 1 := fun P s g c => by
    rw [g.1]; exact_mod_cast hvκ c
  have hY : ∀ P s, IsIsometricPolydiscPoint v P s → ∀ j, ‖Y P s j‖ < 1 := fun P s g j => by
    rcases j with j | b
    · simp only [Y, Sum.elim_inl]
      rw [norm_div, g.1, div_lt_one (by exact_mod_cast hm0)]
      exact (hH0 j P s g).trans_lt (by exact_mod_cast hεm)
    · exact (hZ P s g b).trans_lt (by exact_mod_cast hθlt)
  have hval : ∀ P s, IsIsometricPolydiscPoint v P s → ∀ x, ‖val P s x‖ ≤ 1 := fun P s g x => by
    rcases x with j | l
    · exact (hY P s g j).le
    · refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg zero_le_one fun d => ?_
      rw [hπκ]
      simpa using norm_mul_le_mul_of_norm_le (hPκ P s g (φ l d)) (norm_prod_pow_le_pow_sum (θ := 1) (fun i => Y P s (arg l i)) (fun i => (hY P s g _).le) d)
  have evb : ∀ P s, IsIsometricPolydiscPoint v P s → ∀ r Q', coeffBound (gaussBound v e) (α ⊕ ρ) r Q' → ‖ev P s Q'‖ ≤ r := fun P s g r Q' h =>
    norm_eval₂_le_of_coeffBound (eval₂Hom P s) (norm_eval₂Hom_le_of_gaussBound g) _ (hval P s g) h
  have eC : ∀ P s (b : B), ev P s (C b) = eval₂ P s b := fun P s b => eval₂Hom_C _ _ _
  have eW : ∀ P s j, ev P s (W j) = act P s (H j) - eval₂ P s (H0 j) := fun P s j => by
    have : P μ ≠ 0 := (map_ne_zero _).2 hμ0
    simp only [W, map_mul, eC, eval₂_C]; simp only [ev, val, Y, eval₂Hom_X', Sum.elim_inl]; field_simp
  have eH : ∀ P s j, ev P s (Hp j) = act P s (H j) := fun P s j => by simp only [Hp, map_add, eC, eW]; ring
  have eZ : ∀ P s b, ev P s (Zp b) = Y P s (.inr b) := fun P s b => by
    simp only [Zp, map_add, eC, eW, z0, Y, Sum.elim_inr]
    rw [← coe_eval₂Hom, map_sub, coe_eval₂Hom, eval₂_C]; ring
  have eK : ∀ P s, IsIsometricPolydiscPoint v P s → ∀ c ∈ Cs, ev P s (cst c) = act P s (algebraMap κ K c) := fun P s g c hc => by
    obtain ⟨r, hr, hr'⟩ := hl P s g
    have h1 := eq_tsum_taylorMap_of_norm_sub_le t₀ (P.comp (algebraMap κ K)) ((act P s).comp (algebraMap κ K)) (hPκ P s g) r hr hr' c
    simp only [RingHom.comp_apply, ← hHs] at h1
    have h2 := tsum_eq_sum_box_add_tailSeries θ.2 (by exact_mod_cast hθlt) (fun d => P (algebraMap κ K (t₀.T c d))) (fun d => hPκ P s g _) _
      (hZ P s g) M'
    refine Eq.trans ?_ (h1.trans h2).symm
    simp only [cst, dif_pos hc, map_add, map_sum, map_mul, map_prod, map_pow, eZ, eC, eval₂_C]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    simp only [ev, val, eval₂Hom_X', Sum.elim_inr, seriesValue, hπκ]
    refine tsum_congr fun d => ?_
    congr 1
    simp only [φ, tailSeries]; split_ifs <;> simp
  have eQ : ∀ P s, IsIsometricPolydiscPoint v P s → ∀ G' : MvPolynomial (Fin M) κ, G'.coeffs ⊆ Cs →
      ev P s (Q G') = act P s (aeval (H ∘ .inl) G') := fun P s g G' h1 => by
    rw [aeval_eq_evalWithConstants, map_evalWithConstants, map_evalWithConstants, evalWithConstants_congr (cst' := act P s ∘ algebraMap κ K) _ _
      fun d hd => eK P s g _ (h1 (coeff_mem_coeffs d (mem_support_iff.1 hd)))]
    congr 1; funext i; exact eH P s _
  let S : Fin M ⊕ Fin e' → MvPolynomial (α ⊕ ρ) B := fun j => C (H0 j) - ∑ I, C (τI I) * Q (P' j I) ^ p
  have eS : ∀ P s, IsIsometricPolydiscPoint v P s → ∀ j, ev P s (S j) = -(act P s (H j) - eval₂ P s (H0 j)) := fun P s g j => by
    have : ∀ I, eval₂ P s (τI I) = act P s (∏ i, t i ^ (I i : ℕ)) := fun I => by
      rw [← coe_eval₂Hom]; simp only [τI, map_prod, map_pow, coe_eval₂Hom, hτ P s g]
    simp only [S, map_sub, map_sum, map_mul, map_pow, eC, eQ P s g _ (sP _ _), this]
    conv_rhs => rw [hH j]
    simp only [map_sum, map_mul, map_pow]; ring
  let r : ℝ≥0 := max (v μ / 2) (cτ * (c0 ^ nn * v μ) ^ p)
  have hr : r < v μ := max_lt hεm (by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hp.out.two_le
    calc cτ * (c0 ^ nn * v μ) ^ p = (cτ * (c0 ^ nn) ^ p * v μ) * v μ * v μ ^ k := by rw [mul_pow, hk]; ring
      _ ≤ (cτ * (c0 ^ nn) ^ p * v μ) * v μ := mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hm1.le)
      _ < v μ := mul_lt_of_lt_one_left hm0 hm2)
  have bS : ∀ j, coeffBound (gaussBound v e) _ r (S j) := fun j => by
    have b1 : coeffBound (gaussBound v e) (α ⊕ ρ) r (∑ I, C (τI I) * (Q (P' j I) - C (Q0 (P' j I))) ^ p) :=
      B2.sum _ _ fun I _ => B2.mono (B2.mul (coeffBound_C B1 (hcτ I)) (B2.pow (dQ _ (sP j I) (tP j I)) p)) (le_max_right _ _)
    have e1 : S j + ∑ I, C (τI I) * (Q (P' j I) - C (Q0 (P' j I))) ^ p = C (H0 j - ∑ I, τI I * Q0 (P' j I) ^ p) := by
      simp only [S, sub_pow_char, mul_sub, Finset.sum_sub_distrib, map_sub, map_sum, map_mul, map_pow]; ring
    have b2 : gaussBound v e r (H0 j - ∑ I, τI I * Q0 (P' j I) ^ p) := gaussBound_of_norm_eval₂Hom_le g₀ hG₀ (by
      rw [coe_eval₂Hom, ← eC, ← e1, map_add, eS _ _ g₀]
      exact norm_add_le_of_norm_le (by rw [norm_neg]; exact (hH0 j _ _ g₀).trans (by exact_mod_cast le_max_left _ _)) (evb _ _ g₀ _ _ b1))
    rw [← eq_sub_iff_add_eq] at e1
    rw [e1]; exact B2.sub (coeffBound_C B1 b2) b1
  have sc : ∀ {x : K} {r' : ℝ≥0} {Q'}, x ≠ 0 → r' < v x → coeffBound (gaussBound v e) (α ⊕ ρ) r' Q' →
      ∃ Q'' : MvPolynomial (α ⊕ ρ) (MvPolynomial (Fin e) v.integer),
        map (map v.integer.subtype) Q'' = C (C x⁻¹) * Q' ∧ ∀ d, coeff d Q'' ∈ smallConstantsIdeal v e := fun {x r' Q'} h0 h1 h2 =>
    exists_integer_coeff_lift_mem_smallConstantsIdeal (r := v x⁻¹ * r') (by rw [map_inv₀, inv_mul_lt_one₀ ((Valuation.pos_iff v).2 h0)]; exact h1) _
      (B2.mul (coeffBound_C B1 (coeffBound_C (isUltrametricBoundFamily_valuation_le v) le_rfl)) h2)
  choose E1 hE1 mE1 using fun j => sc hμ0 hr (bS j)
  choose E2 hE2 mE2 using fun b => exists_integer_coeff_lift_mem_smallConstantsIdeal hθ' _ (B2.neg (bZp b))
  have sG : G.coeffs ⊆ Cs := Finset.subset_union_left
  let r2 : ℝ≥0 := max (c0 ^ nn * v μ) (⟨θf, hf0⟩ * v f)
  have hr2 : r2 < v f := max_lt hm3 (mul_lt_of_lt_one_left hvf (by exact_mod_cast hf1))
  have bQ : coeffBound (gaussBound v e) (α ⊕ ρ) r2 (Q G - C (C f)) := by
    have b1 := B2.mono (dQ G sG (le_max_left _ _)) (le_max_left _ _ : _ ≤ r2)
    have b2 : gaussBound v e r2 (Q0 G - C f) := gaussBound_of_norm_eval₂Hom_le g₀ hG₀ (by
      have : eval₂Hom P₀ s₀ (Q0 G - C f) = (act P₀ s₀ f - P₀ f) - ev P₀ s₀ (Q G - C (Q0 G)) := by
        rw [map_sub (ev P₀ s₀), eC, eQ _ _ g₀ G sG, ← hfG, map_sub, coe_eval₂Hom, eval₂_C]; ring
      rw [this]
      exact norm_sub_le_of_norm_le ((hf2 _ _ g₀).trans (by exact_mod_cast (le_max_right _ _ : _ ≤ r2))) (evb _ _ g₀ _ _ b1))
    have : Q G - C (C f) = (Q G - C (Q0 G)) + C (Q0 G - C f) := by rw [map_sub]; ring
    rw [this]; exact B2.add b1 (coeffBound_C B1 b2)
  obtain ⟨z, hz, mz⟩ := sc hf hr2 bQ
  obtain ⟨g, hg, hgv⟩ := exists_isPresentedFunctionWithResidue_eq_eval_at_zero (κ := κ) (smallConstantsIdeal v e) F (fun _ : ρ => e') arg φ (Sum.elim E1 E2)
    (by rintro (j | b) d; exacts [mE1 j d, mE2 b d]) (z + C 1) 1 (by simpa using mz)
  have evm : ∀ P s Q', eval₂ (eval₂Hom (P.comp v.integer.subtype) s) (val P s) Q' =
      ev P s (map (map v.integer.subtype) Q') := fun P s Q' => by
    simp only [ev, coe_eval₂Hom (eval₂Hom P s), eval₂_map, eval₂Hom_comp_map]
  refine ⟨g, hg, fun P s gp => ?_⟩
  have hPf : P f ≠ 0 := (map_ne_zero _).2 hf
  rw [hgv _ (isAdmissible_smallConstantsIdeal_eval₂Hom gp) (Y P s) (hY P s gp), evm, map_add, hz]
  · simp only [map_add, map_mul, map_sub, map_one, eC, eval₂_C, eQ P s gp G sG, ← hfG, map_inv₀]
    field_simp; ring
  · rintro (j | b)
    · rw [evm, Sum.elim_inl, hE1, map_mul, eS P s gp, eC, eval₂_C, map_inv₀]
      simp only [Y, Sum.elim_inl]; ring
    · rw [evm, Sum.elim_inr, hE2, map_neg, eZ]; ring

end Desingularization.LogResolution.ThickLocalUniformization.GaussBounds
