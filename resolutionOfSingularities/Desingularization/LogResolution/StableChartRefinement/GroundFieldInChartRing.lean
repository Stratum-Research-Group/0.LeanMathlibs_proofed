import Desingularization.LogResolution.StableChartRefinement.ChartAtlas
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionIdentityPrinciple
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0} (𝒜 : ChartAtlas k K v)

theorem groundField_le_chartRing (j : 𝒜.ι) : 𝒜.gr.toSubring ≤ 𝒜.R j := fun c hc => 𝒜.gr_mem j c hc

theorem valuation_eq_one_of_forall_le_one {γ : Subfield K} (h : ∀ c ∈ γ, v c ≤ 1) : ∀ c ∈ γ, c ≠ 0 → v c = 1 := fun c hc h0 => by
  refine le_antisymm (h c hc) ?_
  have h1 := h _ (γ.inv_mem hc)
  have hv : 0 < v c := zero_lt_iff.2 ((map_ne_zero v).2 h0)
  rwa [map_inv₀, inv_le_one₀ hv] at h1

theorem valuation_eq_one_of_mem_groundField (j : 𝒜.ι) : ∀ c ∈ 𝒜.gr, c ≠ 0 → v c = 1 := valuation_eq_one_of_forall_le_one fun c hc => 𝒜.R_le j (𝒜.gr_mem j c hc)

theorem exists_eq_div_chartRing (i : 𝒜.ι) (f : K) : ∃ a ∈ 𝒜.R i, ∃ b ∈ 𝒜.R i, b ≠ 0 ∧ f = a / b := by
  classical
  have key : ∀ f : K, f ≠ 0 → v f ≤ 1 → ∃ b ∈ 𝒜.R i, b ≠ 0 ∧ f * b ∈ 𝒜.R i := fun f h0 h1 => by
    obtain ⟨j, hij, hj⟩ := 𝒜.elu i {f} (by simpa using h0.symm)
    obtain ⟨b, hb, hfb, u, -, hu, a, hba⟩ := 𝒜.den i j hij f ((hj f (Finset.mem_singleton_self f)).1 h1)
    refine ⟨b, hb, ?_, hfb⟩
    rw [hba]
    refine mul_ne_zero (by rintro rfl; simp at hu) (Finset.prod_ne_zero_iff.2 fun y hy => ?_)
    exact zpow_ne_zero _ (𝒜.X_mem j y hy).2
  by_cases h0 : f = 0
  · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp [h0]⟩
  rcases le_total (v f) 1 with h | h
  · obtain ⟨b, hb, hb0, hfb⟩ := key f h0 h
    exact ⟨_, hfb, b, hb, hb0, by field_simp⟩
  · obtain ⟨b, hb, hb0, hfb⟩ := key f⁻¹ (inv_ne_zero h0) (by
      rw [map_inv₀]; exact inv_le_one_of_one_le₀ h)
    exact ⟨b, hb, _, hfb, mul_ne_zero (inv_ne_zero h0) hb0, by field_simp⟩

theorem exists_isThickPBasisRing_chartRing (hg : IsFFiniteSubfield 𝒜.gr) (j : 𝒜.ι) : ∃ (p : ℕ) (_ : Fact p.Prime) (_ : CharP K p),
    Desingularization.LogResolution.ThickLocalUniformization.IsThickPBasisRing p v (𝒜.R j) (𝒜.t j) := by
  classical
  have hp : (ringChar 𝒜.gr).Prime := hg.2.1
  haveI : Fact (ringChar 𝒜.gr).Prime := ⟨hp⟩
  haveI hc : CharP K (ringChar 𝒜.gr) := (𝒜.gr.subtype.charP_iff_charP _).1 (ringChar.charP _)
  have hq : ringExpChar K = ringChar 𝒜.gr := ringExpChar.eq K _
  have hpb := 𝒜.pb j
  have hth := 𝒜.thick
  rw [hq] at hpb hth
  generalize ringChar 𝒜.gr = p at *
  refine ⟨p, inferInstance, hc, hth, fun f => ?_, hpb.2, 𝒜.t_mem j, 𝒜.R_le j, 𝒜.noetherian j⟩
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := exists_eq_div_chartRing 𝒜 j f
  obtain ⟨c, -, hc'⟩ := hpb.2 (a * b ^ (p - 1)) (mul_mem ha (pow_mem hb _))
  have hbp : b ^ p = b ^ (p - 1) * b := by rw [← pow_succ, Nat.sub_add_cancel hp.one_le]
  have hex : a / b = ∑ I, (∏ i, 𝒜.t j i ^ (I i : ℕ)) * (c I / b) ^ p := by
    have : a / b = a * b ^ (p - 1) / b ^ p := by rw [hbp]; field_simp
    rw [this, hc', Finset.sum_div]
    exact Finset.sum_congr rfl fun I _ => by rw [div_pow, mul_div_assoc]; rfl
  refine ⟨fun I => c I / b, hex, fun y hy => funext fun I => sub_eq_zero.1 (hpb.1 (fun I => y I - c I / b) ?_ I)⟩
  simp only [sub_pow_char, mul_sub, Finset.sum_sub_distrib]
  exact sub_eq_zero.2 (hy.symm.trans hex)

variable {F : Type u} [NormedField F] [IsUltrametricDist F]

theorem exists_uniform_bound_of_groundField_bound (i : 𝒜.ι) (Q Q' : 𝒜.R i →+* F) (hQ : ∀ f, ‖Q f‖ ≤ 1) (hQ' : ∀ f, ‖Q' f‖ ≤ 1)
    (h1 : ∀ f, ‖Q' f - Q f‖ < 1)
    (h2 : ∃ θ : ℝ, θ < 1 ∧ ∀ c (hc : c ∈ 𝒜.gr), ‖Q' ⟨c, 𝒜.gr_mem i c hc⟩ - Q ⟨c, 𝒜.gr_mem i c hc⟩‖ ≤ θ) :
    ∃ θ : ℝ, θ < 1 ∧ ∀ f, ‖Q' f - Q f‖ ≤ θ := by
  classical
  obtain ⟨θ₀, hθ₀, h2⟩ := h2
  obtain ⟨s, hs, hgen⟩ := 𝒜.gensG i
  obtain ⟨θ, hθ, hθ0, hθs⟩ : ∃ θ : ℝ, θ < 1 ∧ θ₀ ≤ θ ∧ ∀ x : s, ‖Q' ⟨x, hs x.2⟩ - Q ⟨x, hs x.2⟩‖ ≤ θ := by
    obtain ⟨θ, hθ, hall⟩ := (Set.finite_range fun x : s => ‖Q' ⟨x, hs x.2⟩ - Q ⟨x, hs x.2⟩‖).insert θ₀ |>.exists_maximal
      ⟨θ₀, Set.mem_insert _ _⟩
    refine ⟨θ, ?_, le_of_not_gt fun h => (hall (Set.mem_insert _ _) h.le).not_gt h, fun x => le_of_not_gt fun h =>
      (hall (Set.mem_insert_of_mem _ ⟨x, rfl⟩) h.le).not_gt h⟩
    rcases hθ with rfl | ⟨x, rfl⟩
    · exact hθ₀
    · exact h1 _
  have hθn : 0 ≤ θ := le_trans (le_trans (norm_nonneg _) (h2 0 (zero_mem _))) hθ0
  have hmul : ∀ a b : 𝒜.R i, ‖Q' a - Q a‖ ≤ θ → ‖Q' b - Q b‖ ≤ θ → ‖Q' (a * b) - Q (a * b)‖ ≤ θ := fun a b ha hb => by
    have e : Q' (a * b) - Q (a * b) = Q' a * (Q' b - Q b) + (Q' a - Q a) * Q b := by rw [map_mul, map_mul]; ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul]
    · exact (mul_le_of_le_one_left (norm_nonneg _) (hQ' a)).trans hb
    · exact (mul_le_of_le_one_right (norm_nonneg _) (hQ b)).trans ha
  have hcl : ∀ x ∈ Subring.closure ((𝒜.gr : Set K) ∪ ↑s), ∃ h : x ∈ 𝒜.R i, ‖Q' ⟨x, h⟩ - Q ⟨x, h⟩‖ ≤ θ := by
    intro x hx
    induction hx using Subring.closure_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · exact ⟨_, (h2 x hx).trans hθ0⟩
      · exact ⟨_, hθs ⟨x, hx⟩⟩
    | zero => exact ⟨zero_mem _, by rw [show (⟨0, _⟩ : 𝒜.R i) = 0 from rfl]; simpa using hθn⟩
    | one => exact ⟨one_mem _, by rw [show (⟨1, _⟩ : 𝒜.R i) = 1 from rfl]; simpa using hθn⟩
    | add x y _ _ hx hy =>
      obtain ⟨hx, ex⟩ := hx; obtain ⟨hy, ey⟩ := hy
      refine ⟨add_mem hx hy, ?_⟩
      rw [show (⟨x + y, _⟩ : 𝒜.R i) = ⟨x, hx⟩ + ⟨y, hy⟩ from rfl, map_add, map_add, add_sub_add_comm]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ex ey)
    | neg x _ hx =>
      obtain ⟨hx, ex⟩ := hx
      refine ⟨neg_mem hx, ?_⟩
      rw [show (⟨-x, _⟩ : 𝒜.R i) = -⟨x, hx⟩ from rfl, map_neg, map_neg, neg_sub_neg, norm_sub_rev]
      exact ex
    | mul x y _ _ hx hy =>
      obtain ⟨hx, ex⟩ := hx; obtain ⟨hy, ey⟩ := hy
      exact ⟨mul_mem hx hy, hmul ⟨x, hx⟩ ⟨y, hy⟩ ex ey⟩
  refine ⟨θ, hθ, fun f => ?_⟩
  obtain ⟨a, ha, b, hb, hb1, hf⟩ := hgen f f.2
  obtain ⟨ha', ea⟩ := hcl a ha
  obtain ⟨hb', eb⟩ := hcl b hb
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb1
  have hi := 𝒜.inv_mem i b hb' hb1
  have hone : (⟨b, hb'⟩ : 𝒜.R i) * ⟨b⁻¹, hi⟩ = 1 := Subtype.ext (by simp [hb0])
  have ei : ‖Q' ⟨b⁻¹, hi⟩ - Q ⟨b⁻¹, hi⟩‖ ≤ θ := by
    have e : Q' ⟨b⁻¹, hi⟩ - Q ⟨b⁻¹, hi⟩ = Q' ⟨b⁻¹, hi⟩ * Q ⟨b⁻¹, hi⟩ * (Q ⟨b, hb'⟩ - Q' ⟨b, hb'⟩) := by
      have e1 := congrArg Q hone; have e2 := congrArg Q' hone
      rw [map_mul, map_one] at e1 e2
      linear_combination (-Q' ⟨b⁻¹, hi⟩) * e1 + Q ⟨b⁻¹, hi⟩ * e2
    rw [e, norm_mul, norm_mul, norm_sub_rev]
    exact (mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (hQ' _) (norm_nonneg _) (hQ _))).trans eb
  have : f = ⟨a, ha'⟩ * ⟨b⁻¹, hi⟩ := Subtype.ext (by simp [hf, div_eq_mul_inv])
  rw [this]
  exact hmul _ _ ea ei
end
end Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
