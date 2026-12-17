import Desingularization.SemistableReduction.ValuedFields.HahnSeriesFields.GeometricClosureSystem
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.HasseDerivatives

variable {F V : Type*} [NormedField F] [IsUltrametricDist F] [AddCommGroup V] [Module F V]
  {N : V → ℝ}

lemma norm_zero (hsmul : ∀ (c : F) (x : V), N (c • x) = ‖c‖ * N x) : N 0 = 0 := by
  have := hsmul 0 0; simpa using this

lemma norm_neg (hsmul : ∀ (c : F) (x : V), N (c • x) = ‖c‖ * N x) (x : V) : N (-x) = N x := by
  have := hsmul (-1) x; simpa using this

lemma norm_nonneg (hadd : ∀ x y : V, N (x + y) ≤ max (N x) (N y))
    (hsmul : ∀ (c : F) (x : V), N (c • x) = ‖c‖ * N x) (x : V) : 0 ≤ N x := by
  have h := hadd x (-x)
  rw [add_neg_cancel, norm_zero hsmul, norm_neg hsmul, max_self] at h
  exact h

lemma norm_sub (hadd : ∀ x y : V, N (x + y) ≤ max (N x) (N y))
    (hsmul : ∀ (c : F) (x : V), N (c • x) = ‖c‖ * N x) (x y : V) : N (x - y) ≤ max (N x) (N y) := by
  rw [sub_eq_add_neg, ← norm_neg hsmul y]; exact hadd _ _

lemma norm_sum_le (hadd : ∀ x y : V, N (x + y) ≤ max (N x) (N y))
    (hsmul : ∀ (c : F) (x : V), N (c • x) = ‖c‖ * N x) {ι : Type*} (s : Finset ι) (v : ι → V)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (h : ∀ i ∈ s, N (v i) ≤ ρ) : N (∑ i ∈ s, v i) ≤ ρ := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, norm_zero hsmul]; exact hρ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hadd _ _).trans (max_le (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma exists_minimal (hadd : ∀ x y : V, N (x + y) ≤ max (N x) (N y))
    (hsmul : ∀ (c : F) (x : V), N (c • x) = ‖c‖ * N x) (hsph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete F) {k : ℕ}
    (z : Fin k → V) (hz1 : ∀ i, N (z i) ≤ 1) (hon : ∀ (d : Fin k → F) i, ‖d i‖ ≤ N (∑ i, d i • z i))
    (x0 : V) : ∃ c : Fin k → F, ∀ c' : Fin k → F,
      N (x0 - ∑ i, c i • z i) ≤ N (x0 - ∑ i, c' i • z i) := by
  classical
  let f : (Fin k → F) → ℝ := fun c => N (x0 - ∑ i, c i • z i)
  have f0 : ∀ c, 0 ≤ f c := fun c => norm_nonneg hadd hsmul _
  let d := sInf (Set.range f)
  have hbdd : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨c, rfl⟩; exact f0 c⟩
  have hd : ∀ c, d ≤ f c := fun c => csInf_le hbdd ⟨c, rfl⟩
  have hlt : ∀ ρ, d < ρ → ∃ c, f c < ρ := by
    intro ρ hρ
    obtain ⟨_, ⟨c, rfl⟩, hc⟩ := exists_lt_of_csInf_lt (Set.range_nonempty f) hρ
    exact ⟨c, hc⟩
  have hi : ∀ c c' ρ, f c ≤ ρ → f c' ≤ ρ → ∀ i, ‖c i - c' i‖ ≤ ρ := by
    intro c c' ρ hc hc' i
    have h1 := hon (c - c') i
    have h2 : ∑ i, (c - c') i • z i = (x0 - ∑ i, c' i • z i) - (x0 - ∑ i, c i • z i) := by
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]; abel
    rw [h2] at h1
    simp only [Pi.sub_apply] at h1
    exact h1.trans ((norm_sub hadd hsmul _ _).trans (max_le hc' hc))
  have hii : ∀ c c' ρ, f c ≤ ρ → (∀ i, ‖c' i - c i‖ ≤ ρ) → f c' ≤ ρ := by
    intro c c' ρ hc hcc
    have hρ : 0 ≤ ρ := (f0 c).trans hc
    have h2 : x0 - ∑ i, c' i • z i = (x0 - ∑ i, c i • z i) + ∑ i, (c i - c' i) • z i := by
      simp only [sub_smul, Finset.sum_sub_distrib]; abel
    show N _ ≤ ρ
    rw [h2]
    refine (hadd _ _).trans (max_le hc (norm_sum_le hadd hsmul _ _ hρ fun i _ => ?_))
    rw [hsmul]
    calc ‖c i - c' i‖ * N (z i) ≤ ρ * 1 :=
          mul_le_mul (by rw [norm_sub_rev]; exact hcc i) (hz1 i) (norm_nonneg hadd hsmul _) hρ
      _ = ρ := mul_one ρ
  have hcoord : ∀ i, ∃ q : F, ∀ c ρ, f c ≤ ρ → d < ρ → ‖q - c i‖ ≤ ρ := by
    intro i
    let S : Set (F × ℝ) := {w | ∃ c ρ, f c ≤ ρ ∧ d < ρ ∧ w = (c i, ρ)}
    have hne : S.Nonempty := by
      obtain ⟨c, hc⟩ := hlt (d + 1) (by linarith)
      exact ⟨(c i, d + 1), c, d + 1, hc.le, by linarith, rfl⟩
    have hpair : ∀ a ∈ S, ∀ b ∈ S,
        (Metric.closedBall a.1 a.2 ∩ Metric.closedBall b.1 b.2).Nonempty := by
      rintro _ ⟨c, ρ, hc, hρ, rfl⟩ _ ⟨c', ρ', hc', hρ', rfl⟩
      rcases le_total ρ ρ' with h | h
      · refine ⟨c i, Metric.mem_closedBall_self ((f0 c).trans hc), ?_⟩
        rw [Metric.mem_closedBall, dist_eq_norm]; exact hi c c' ρ' (hc.trans h) hc' i
      · refine ⟨c' i, ?_, Metric.mem_closedBall_self ((f0 c').trans hc')⟩
        rw [Metric.mem_closedBall, dist_eq_norm]; exact hi c' c ρ (hc'.trans h) hc i
    obtain ⟨q, hq⟩ := hsph S hne hpair
    refine ⟨q, fun c ρ hc hρ => ?_⟩
    have := Set.mem_iInter₂.1 hq (c i, ρ) ⟨c, ρ, hc, hρ, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at this
    exact this
  choose q hq using hcoord
  refine ⟨q, fun c' => ?_⟩
  have hfq : f q ≤ d := by
    refine le_of_forall_gt_imp_ge_of_dense fun ρ hρ => ?_
    obtain ⟨c, hc⟩ := hlt ρ hρ
    exact hii c q ρ hc.le fun i => hq i c ρ hc.le hρ
  exact hfq.trans (hd c')

theorem sum_formula (hadd : ∀ x y : V, N (x + y) ≤ max (N x) (N y))
    (hsmul : ∀ (c : F) (x : V), N (c • x) = ‖c‖ * N x) (hsph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete F)
    (hval : ∀ d : ℝ, 0 < d → ∃ μ : F, ‖μ‖ = d) :
    ∀ (k : ℕ) (x : Fin k → V), (∀ (c : Fin k → F) i, ‖c i‖ ≤ N (∑ i, c i • x i)) →
    ∃ z : Fin k → V, (∀ i, z i ∈ Submodule.span F (Set.range x)) ∧
      (∀ b, x b ∈ Submodule.span F (Set.range z)) ∧ (∀ i, N (z i) ≤ 1) ∧
      ∀ (d : Fin k → F) i, ‖d i‖ ≤ N (∑ i, d i • z i) := by
  intro k
  induction k with
  | zero => intro x _; exact ⟨x, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun _ i => i.elim0⟩
  | succ k ih =>
    intro x hx
    obtain ⟨z', hz'x, hxz', hz'1, hz'on⟩ := ih (fun i => x (Fin.castSucc i)) (by
      intro c i
      have := hx (Fin.snoc (α := fun _ => F) c 0) (Fin.castSucc i)
      simpa [Fin.sum_univ_castSucc] using this)
    obtain ⟨c, hc⟩ := exists_minimal hadd hsmul hsph z' hz'1 hz'on (x (Fin.last k))
    have hlow : ∀ c' : Fin k → F, 1 ≤ N (x (Fin.last k) - ∑ i, c' i • z' i) := by
      intro c'
      have hmem : ∑ i, c' i • z' i ∈ Submodule.span F (Set.range fun i => x (Fin.castSucc i)) :=
        Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hz'x i)
      obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hmem
      have key : ∑ b, (Fin.snoc (α := fun _ => F) (-e) 1 b) • x b =
          x (Fin.last k) - ∑ i, c' i • z' i := by
        rw [Fin.sum_univ_castSucc, ← he]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib,
          one_smul]
        abel
      have := hx (Fin.snoc (α := fun _ => F) (-e) 1) (Fin.last k)
      rwa [Fin.snoc_last, norm_one, key] at this
    set u := x (Fin.last k) - ∑ i, c i • z' i with hu
    have hNu : 1 ≤ N u := hlow c
    have hNu0 : 0 < N u := by linarith
    obtain ⟨μ, hμ⟩ := hval (N u)⁻¹ (inv_pos.2 hNu0)
    have hμ0 : μ ≠ 0 := by
      intro h; rw [h, _root_.norm_zero] at hμ; exact (inv_pos.2 hNu0).ne' hμ.symm
    have hsub : Set.range z' ⊆ Set.range (Fin.snoc (α := fun _ => V) z' (μ • u)) := by
      rintro _ ⟨j, rfl⟩; exact ⟨Fin.castSucc j, Fin.snoc_castSucc _ _ _⟩
    have hsubx : Set.range (fun i => x (Fin.castSucc i)) ⊆ Set.range x := by
      rintro _ ⟨j, rfl⟩; exact ⟨Fin.castSucc j, rfl⟩
    refine ⟨Fin.snoc (α := fun _ => V) z' (μ • u), ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last]
        apply Submodule.smul_mem
        apply Submodule.sub_mem _ (Submodule.subset_span (Set.mem_range_self (Fin.last k)))
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.span_mono hsubx (hz'x i))
      · rw [Fin.snoc_castSucc]
        exact Submodule.span_mono hsubx (hz'x i)
    · intro b
      refine Fin.lastCases ?_ (fun b => ?_) b
      · have : x (Fin.last k) = μ⁻¹ • (μ • u) + ∑ i, c i • z' i := by
          rw [smul_smul, inv_mul_cancel₀ hμ0, one_smul, hu, sub_add_cancel]
        rw [this]
        refine Submodule.add_mem _ (Submodule.smul_mem _ _
          (Submodule.subset_span ⟨Fin.last k, Fin.snoc_last _ _⟩)) ?_
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span (hsub ⟨i, rfl⟩))
      · exact Submodule.span_mono hsub (hxz' b)
    · intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last, hsmul, hμ, inv_mul_cancel₀ hNu0.ne']
      · rw [Fin.snoc_castSucc]; exact hz'1 i
    · intro d i
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      set s := ∑ i : Fin k, d (Fin.castSucc i) • z' i with hs
      set t := d (Fin.last k) • μ • u with ht
      have hNt : N t = ‖d (Fin.last k)‖ := by
        rw [ht, hsmul, hsmul, hμ, inv_mul_cancel₀ hNu0.ne', mul_one]
      have hLastCoeffBound : ‖d (Fin.last k)‖ ≤ N (s + t) := by
        by_cases hd : d (Fin.last k) = 0
        · rw [hd, _root_.norm_zero]; exact norm_nonneg hadd hsmul _
        · have hl : d (Fin.last k) * μ ≠ 0 := mul_ne_zero hd hμ0
          have hst : s + t = (d (Fin.last k) * μ) • (x (Fin.last k) -
              ∑ i, (c i - (d (Fin.last k) * μ)⁻¹ * d (Fin.castSucc i)) • z' i) := by
            have e1 : (d (Fin.last k) * μ) • ∑ i, (c i - (d (Fin.last k) * μ)⁻¹ * d (Fin.castSucc i)) • z' i
                = (d (Fin.last k) * μ) • ∑ i, c i • z' i - s := by
              rw [Finset.smul_sum, Finset.smul_sum, hs, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [smul_smul, smul_smul, mul_sub, ← mul_assoc, mul_inv_cancel₀ hl, one_mul, sub_smul]
            rw [smul_sub, e1, ht, hu, smul_sub, smul_sub, smul_smul, smul_smul]
            abel
          rw [hst, hsmul, norm_mul, hμ]
          calc ‖d (Fin.last k)‖ = ‖d (Fin.last k)‖ * (N u)⁻¹ * N u := by
                field_simp
            _ ≤ ‖d (Fin.last k)‖ * (N u)⁻¹ * N (x (Fin.last k) -
                ∑ i, (c i - (d (Fin.last k) * μ)⁻¹ * d (Fin.castSucc i)) • z' i) :=
                mul_le_mul_of_nonneg_left (hc _) (by positivity)
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using hLastCoeffBound
      · calc ‖d (Fin.castSucc i)‖ ≤ N s := hz'on (fun i => d (Fin.castSucc i)) i
          _ ≤ N (s + t) := by
            have h1 := norm_sub hadd hsmul (s + t) t
            rw [add_sub_cancel_right] at h1
            exact h1.trans (max_le le_rfl (hNt ▸ hLastCoeffBound))

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.HasseDerivatives
