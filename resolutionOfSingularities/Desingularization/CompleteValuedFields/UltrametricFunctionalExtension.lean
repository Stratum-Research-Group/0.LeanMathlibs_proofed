import Desingularization.CompleteValuedFields.IsometricAlgClosedExtension
open scoped NNReal

namespace Desingularization.NonarchimedeanAnalysis.Amalgamation

section
variable {K : Type*} [NormedField K] [CompleteSpace K] {E : Type*} [NormedAddCommGroup E]
  [Module K E]

theorem exists_pos_le_norm_sub_of_not_mem_span (hsm : ∀ (c : K) (x : E), ‖c • x‖ = ‖c‖ * ‖x‖) (s : Finset E) :
    ∀ x : E, x ∉ Submodule.span K (s : Set E) →
      ∃ δ > 0, ∀ u ∈ Submodule.span K (s : Set E), δ ≤ ‖x - u‖ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro x hx
    simp only [Finset.coe_empty, Submodule.span_empty, Submodule.mem_bot] at hx ⊢
    refine ⟨‖x‖, norm_pos_iff.2 hx, fun u hu => by rw [hu, sub_zero]⟩
  | insert y s hys ih =>
    intro x hx
    rw [Finset.coe_insert] at hx ⊢
    by_cases hy : y ∈ Submodule.span K (s : Set E)
    · rw [Submodule.span_insert_eq_span hy] at hx ⊢
      exact ih x hx
    obtain ⟨δy, hδy, hy'⟩ := ih y hy
    by_contra hno
    push Not at hno
    have hch : ∀ n : ℕ, ∃ c : K, ∃ w ∈ Submodule.span K (s : Set E),
        ‖x - (c • y + w)‖ < 1 / ((n : ℝ) + 1) := by
      intro n
      obtain ⟨u, hu, hlt⟩ := hno (1 / ((n : ℝ) + 1)) (by positivity)
      rw [Submodule.span_insert, Submodule.mem_sup] at hu
      obtain ⟨z, hz, w, hw, rfl⟩ := hu
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
      exact ⟨c, w, hw, hlt⟩
    choose c w hw hcw using hch
    have hlow : ∀ (d : K) (w' : E), w' ∈ Submodule.span K (s : Set E) → ‖d‖ * δy ≤ ‖d • y + w'‖ := by
      intro d w' hw'
      by_cases hd : d = 0
      · simp [hd]
      have : d • y + w' = d • (y - (-(d⁻¹ • w'))) := by
        rw [smul_sub, smul_neg, smul_smul, mul_inv_cancel₀ hd, one_smul, sub_neg_eq_add]
      rw [this, hsm]
      exact mul_le_mul_of_nonneg_left
        (hy' _ (Submodule.neg_mem _ (Submodule.smul_mem _ _ hw'))) (norm_nonneg _)
    have hcc : ∀ n m : ℕ, ‖c n - c m‖ * δy ≤ 1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1) := by
      intro n m
      refine (hlow (c n - c m) (w n - w m) (Submodule.sub_mem _ (hw n) (hw m))).trans ?_
      have : (c n - c m) • y + (w n - w m) = (x - (c m • y + w m)) - (x - (c n • y + w n)) := by
        rw [sub_smul]; abel
      rw [this]
      refine (norm_sub_le _ _).trans ?_
      linarith [hcw n, hcw m]
    have hcauchy : CauchySeq c := by
      rw [Metric.cauchySeq_iff']
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / (ε * δy))
      refine ⟨N, fun n hn => ?_⟩
      rw [dist_eq_norm]
      have h1 := hcc n N
      have hn' : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have h2 : 2 / ((N : ℝ) + 1) < ε * δy := by
        rw [div_lt_iff₀ hNpos]
        have := (div_lt_iff₀ (mul_pos hε hδy)).1 hN
        nlinarith
      have h3 : ‖c n - c N‖ * δy < ε * δy := by
        calc ‖c n - c N‖ * δy ≤ 1 / ((n : ℝ) + 1) + 1 / ((N : ℝ) + 1) := h1
          _ ≤ 2 / ((N : ℝ) + 1) := by
              rw [show (2 : ℝ) / ((N : ℝ) + 1) = 1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) by ring]
              linarith
          _ < ε * δy := h2
      exact lt_of_mul_lt_mul_right h3 hδy.le
    obtain ⟨c₀, hc₀⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hx0 : x - c₀ • y ∉ Submodule.span K (s : Set E) := by
      intro hmem
      apply hx
      rw [Submodule.span_insert, Submodule.mem_sup]
      exact ⟨c₀ • y, Submodule.mem_span_singleton.2 ⟨c₀, rfl⟩, x - c₀ • y, hmem, by abel⟩
    obtain ⟨δ₀, hδ₀, h₀⟩ := ih (x - c₀ • y) hx0
    have hev : ∀ᶠ n in Filter.atTop, ‖c n - c₀‖ * ‖y‖ < δ₀ / 2 := by
      have ht : Filter.Tendsto (fun n => ‖c n - c₀‖ * ‖y‖) Filter.atTop (nhds (0 * ‖y‖)) :=
        (tendsto_iff_norm_sub_tendsto_zero.1 hc₀).mul_const _
      rw [zero_mul] at ht
      exact ht.eventually (gt_mem_nhds (half_pos hδ₀))
    obtain ⟨n₁, hn₁⟩ := Filter.eventually_atTop.1 hev
    obtain ⟨n₂, hn₂⟩ := exists_nat_gt (2 / δ₀)
    set n := max n₁ n₂
    have hA := hn₁ n (le_max_left _ _)
    have hB : 1 / ((n : ℝ) + 1) < δ₀ / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      have : (n₂ : ℝ) ≤ n := by exact_mod_cast le_max_right n₁ n₂
      have := (div_lt_iff₀ hδ₀).1 hn₂
      nlinarith
    have hC := h₀ (w n) (hw n)
    have : x - c₀ • y - w n = (x - (c n • y + w n)) + (c n - c₀) • y := by rw [sub_smul]; abel
    rw [this] at hC
    have := (norm_add_le _ _).trans_lt (add_lt_add (hcw n) (by rw [hsm]; exact hA))
    linarith [hC, this, hB]

end

section
variable {K : Type*} [NormedField K] [CompleteSpace K] {E : Type*} [NormedAddCommGroup E]
  [IsUltrametricDist E] [Module K E]

theorem exists_linearPMap_span_insert_eq_one_norm_le (hsm : ∀ (c : K) (x : E), ‖c • x‖ = ‖c‖ * ‖x‖) (e : E) (he : ‖e‖ = 1)
    (s : Finset E) : ∀ C : ℝ, 1 < C → ∃ f : E →ₗ.[K] K,
      f.domain = Submodule.span K (insert e (s : Set E)) ∧ (∀ y : f.domain, (y : E) = e → f y = 1) ∧
      ∀ y : f.domain, ‖f y‖ ≤ C * ‖(y : E)‖ := by
  classical
  have he0 : e ≠ 0 := by intro h; rw [h, norm_zero] at he; exact zero_ne_one he
  induction s using Finset.induction_on with
  | empty =>
    intro C hC
    have H : ∀ c : K, c • e = 0 → (RingHom.id K) c • (1 : K) = 0 := fun c hc => by
      rcases smul_eq_zero.1 hc with h | h
      · rw [h, map_zero, zero_smul]
      · exact absurd h he0
    refine ⟨LinearPMap.mkSpanSingleton' e (1 : K) H, ?_, ?_, ?_⟩
    · rw [LinearPMap.domain_mkSpanSingleton]; simp
    all_goals
      intro y
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
        (show (y : E) ∈ K ∙ e by rw [← LinearPMap.domain_mkSpanSingleton e (1 : K) H]; exact y.2)
      have hy : y = ⟨c • e, hc ▸ y.2⟩ := Subtype.ext hc.symm
      rw [hy, LinearPMap.mkSpanSingleton'_apply, RingHom.id_apply, smul_eq_mul, mul_one]
    · intro h
      have h' : c • e = e := h
      have h2 : (c - 1) • e = 0 := by rw [sub_smul, one_smul, h', sub_self]
      rcases smul_eq_zero.1 h2 with h3 | h3
      · exact sub_eq_zero.1 h3
      · exact absurd h3 he0
    · show ‖c‖ ≤ C * ‖c • e‖
      rw [hsm, he, mul_one]
      exact le_mul_of_one_le_left (norm_nonneg _) hC.le
  | insert x s hxs ih =>
    intro C hC
    set C₀ := (1 + C) / 2 with hC₀
    have hC₀1 : 1 < C₀ := by rw [hC₀]; linarith
    have hC₀C : C₀ < C := by rw [hC₀]; linarith
    have hC₀p : 0 < C₀ := by linarith
    obtain ⟨f, hfd, hf1, hfb⟩ := ih C₀ hC₀1
    have hspan : Submodule.span K (insert e ((insert x s : Finset E) : Set E)) =
        f.domain ⊔ K ∙ x := by
      rw [Finset.coe_insert, Set.insert_comm, Submodule.span_insert, hfd, sup_comm]
    by_cases hx : x ∈ f.domain
    · refine ⟨f, ?_, hf1, fun y => (hfb y).trans (by gcongr)⟩
      rw [hspan, sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem _ _).2 hx)]
    have hx' : x ∉ Submodule.span K (((insert e s : Finset E)) : Set E) := by
      rw [Finset.coe_insert, ← hfd]; exact hx
    obtain ⟨δ, hδ, hδx⟩ := exists_pos_le_norm_sub_of_not_mem_span hsm (insert e s) x hx'
    set R := Set.range fun u : f.domain => ‖x - (u : E)‖ with hR
    have hRne : R.Nonempty := ⟨_, ⟨0, rfl⟩⟩
    have hRbdd : BddBelow R := ⟨0, by rintro _ ⟨u, rfl⟩; exact norm_nonneg _⟩
    set d := sInf R with hd
    have hdδ : δ ≤ d := le_csInf hRne (by
      rintro _ ⟨u, rfl⟩; exact hδx u (by rw [Finset.coe_insert, ← hfd]; exact u.2))
    have hdpos : 0 < d := lt_of_lt_of_le hδ hdδ
    have hlt : d < d * (C / C₀) := by
      have : 1 < C / C₀ := (one_lt_div hC₀p).2 hC₀C
      nlinarith
    obtain ⟨_, ⟨u₀, rfl⟩, hu₀⟩ := exists_lt_of_csInf_lt hRne hlt
    have hdle : ∀ u : f.domain, d ≤ ‖x - (u : E)‖ := fun u => csInf_le hRbdd ⟨u, rfl⟩
    refine ⟨f.supSpanSingleton x (f u₀) hx, ?_, ?_, ?_⟩
    · rw [LinearPMap.domain_supSpanSingleton, hspan]
    · intro y hy
      have he' : e ∈ f.domain := by rw [hfd]; exact Submodule.subset_span (Set.mem_insert _ _)
      have : y = ⟨e, Submodule.mem_sup_left he'⟩ := Subtype.ext hy
      rw [this, LinearPMap.supSpanSingleton_apply_mk_of_mem _ _ hx he']
      exact hf1 ⟨e, he'⟩ rfl
    · intro y
      obtain ⟨u, hu, z, hz, hyz⟩ := Submodule.mem_sup.1
        (show (y : E) ∈ f.domain ⊔ K ∙ x by
          rw [← LinearPMap.domain_supSpanSingleton f x (f u₀) hx]; exact y.2)
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
      have hy : y = ⟨u + c • x, hyz ▸ y.2⟩ := Subtype.ext hyz.symm
      rw [hy, LinearPMap.supSpanSingleton_apply_mk _ _ _ hx _ hu, RingHom.id_apply]
      have hsum : f ⟨u, hu⟩ + c • f u₀ = f (⟨u, hu⟩ + c • u₀) := by
        rw [LinearPMap.map_add, LinearPMap.map_smul]
      rw [hsum]
      refine (hfb _).trans ?_
      simp only [Submodule.coe_add, Submodule.coe_smul]
      by_cases hc : c = 0
      · simp only [hc, zero_smul, add_zero]
        exact mul_le_mul_of_nonneg_right hC₀C.le (norm_nonneg _)
      set Y := u + c • x with hY
      have h1 : ‖c • (x - (u₀ : E))‖ ≤ ‖Y‖ * (C / C₀) := by
        have hm : -(c⁻¹ • u) ∈ f.domain := Submodule.neg_mem _ (Submodule.smul_mem _ _ hu)
        have h2 := hdle ⟨_, hm⟩
        have hYe : Y = c • (x - (-(c⁻¹ • u))) := by
          rw [hY, sub_neg_eq_add, smul_add, smul_smul, mul_inv_cancel₀ hc, one_smul, add_comm]
        rw [hsm, hYe, hsm]
        have hcn : 0 ≤ ‖c‖ := norm_nonneg c
        have hCC : 0 ≤ C / C₀ := by positivity
        calc ‖c‖ * ‖x - (u₀ : E)‖ ≤ ‖c‖ * (d * (C / C₀)) := by gcongr
          _ ≤ ‖c‖ * (‖x - -(c⁻¹ • u)‖ * (C / C₀)) := by gcongr
          _ = ‖c‖ * ‖x - -(c⁻¹ • u)‖ * (C / C₀) := by ring
      have hsplit : u + c • (u₀ : E) = Y - c • (x - (u₀ : E)) := by rw [hY, smul_sub]; abel
      rw [hsplit]
      have hmax := IsUltrametricDist.norm_add_le_max Y (-(c • (x - (u₀ : E))))
      rw [← sub_eq_add_neg, norm_neg] at hmax
      have hCC1 : 1 ≤ C / C₀ := ((one_lt_div hC₀p).2 hC₀C).le
      have h3 : ‖Y - c • (x - (u₀ : E))‖ ≤ ‖Y‖ * (C / C₀) :=
        hmax.trans (max_le (le_mul_of_one_le_right (norm_nonneg _) hCC1) h1)
      calc C₀ * ‖Y - c • (x - (u₀ : E))‖ ≤ C₀ * (‖Y‖ * (C / C₀)) := by gcongr
        _ = C * ‖Y‖ := by field_simp

theorem exists_linearMap_eq_one_norm_le (hsm : ∀ (c : K) (x : E), ‖c • x‖ = ‖c‖ * ‖x‖) (e : E) (he : ‖e‖ = 1)
    {ι : Type*} [Fintype ι] (a : ι → E) (C : ℝ) (hC : 1 < C) :
    ∃ φ : E →ₗ[K] K, φ e = 1 ∧ ∀ i, ‖φ (a i)‖ ≤ C * ‖a i‖ := by
  classical
  obtain ⟨f, hfd, hf1, hfb⟩ := exists_linearPMap_span_insert_eq_one_norm_le hsm e he (Finset.univ.image a) C hC
  obtain ⟨g, hg⟩ := LinearMap.exists_extend f.toFun
  have hmem : ∀ y (hy : y ∈ f.domain), g y = f ⟨y, hy⟩ := fun y hy => by
    have := LinearMap.congr_fun hg ⟨y, hy⟩
    simpa using this
  refine ⟨g, ?_, fun i => ?_⟩
  · rw [hmem e (hfd ▸ Submodule.subset_span (Set.mem_insert _ _))]
    exact hf1 _ rfl
  · have hi : a i ∈ Submodule.span K (insert e ((Finset.univ.image a : Finset E) : Set E)) :=
      Submodule.subset_span (Set.mem_insert_of_mem _ (by simp))
    rw [hmem _ (hfd ▸ hi)]
    exact hfb _

end

end Desingularization.NonarchimedeanAnalysis.Amalgamation
