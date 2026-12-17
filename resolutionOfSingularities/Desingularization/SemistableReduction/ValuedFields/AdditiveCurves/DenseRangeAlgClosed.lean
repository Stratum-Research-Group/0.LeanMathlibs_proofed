import Mathlib.Analysis.Normed.Field.Dense
import Mathlib.FieldTheory.Perfect

theorem Desingularization.SemistableReduction.RegularModels.AdditiveCurves.ClopenSpectrum.perfectField_of_denseRange {K : Type*} {L : Type*} [Field K] [NormedField L]
    [CompleteSpace L] (p : ℕ) [Fact (Nat.Prime p)] [CharP L p] [Algebra K L]
    (hd : DenseRange (algebraMap K L)) [IsAlgClosed K] : PerfectRing L p := by
  have hL : IsAlgClosed L := by
    refine IsAlgClosed.of_exists_root L ?_
    intro f hf hirr
    obtain ⟨n, hn⟩ : ∃ n, f.natDegree = n := ⟨_, rfl⟩
    have hn0 : n ≠ 0 := by
      rw [← hn]
      exact (Polynomial.natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible hirr)).ne'
    have hA : ∀ η : ℝ, 0 < η → ∀ r : ℝ, 0 ≤ r → ∃ g : Polynomial K, g.Monic ∧ g.natDegree = n ∧
        ∀ x : L, ‖x‖ ≤ r → ‖f.eval x - (g.map (algebraMap K L)).eval x‖ ≤ η := by
      intro η hη r hr
      obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = ∑ i ∈ Finset.range n, r ^ i := ⟨_, rfl⟩
      have hS : 0 ≤ S := by rw [hSdef]; exact Finset.sum_nonneg (fun i _ => pow_nonneg hr i)
      have hδ : 0 < η / (S + 1) := div_pos hη (by linarith)
      have hex : ∀ i : ℕ, ∃ a : K, dist (f.coeff i) (algebraMap K L a) < η / (S + 1) :=
        fun i => Metric.denseRange_iff.mp hd (f.coeff i) _ hδ
      choose a ha using hex
      have hq : (∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ (i : ℕ)).degree < (n : WithBot ℕ) :=
        Polynomial.degree_sum_fin_lt _
      refine ⟨Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ (i : ℕ),
        Polynomial.monic_X_pow_add hq, ?_, ?_⟩
      · rw [Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
          Polynomial.natDegree_X_pow]
      · intro x hx
        have hfx : f.eval x = x ^ n + ∑ i ∈ Finset.range n, f.coeff i * x ^ i := by
          conv_lhs => rw [hf.as_sum]
          simp [Polynomial.eval_finsetSum, hn]
        have hgx : ((Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ (i : ℕ)).map
            (algebraMap K L)).eval x = x ^ n + ∑ i ∈ Finset.range n, algebraMap K L (a i) * x ^ i := by
          simp
          exact Fin.sum_univ_eq_sum_range (fun i => algebraMap K L (a i) * x ^ i) n
        rw [hfx, hgx, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        calc ‖∑ i ∈ Finset.range n, (f.coeff i * x ^ i - algebraMap K L (a i) * x ^ i)‖
            ≤ ∑ i ∈ Finset.range n, ‖f.coeff i * x ^ i - algebraMap K L (a i) * x ^ i‖ := norm_sum_le _ _
          _ ≤ ∑ i ∈ Finset.range n, η / (S + 1) * r ^ i := by
            apply Finset.sum_le_sum
            intro i _
            rw [← sub_mul, norm_mul, norm_pow, ← dist_eq_norm]
            exact mul_le_mul (ha i).le (pow_le_pow_left₀ (norm_nonneg x) hx i)
              (pow_nonneg (norm_nonneg x) i) hδ.le
          _ = η / (S + 1) * S := by rw [← Finset.mul_sum, ← hSdef]
          _ ≤ η := by
            rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
            nlinarith
    have hB : ∀ g : Polynomial K, g.Monic → g.natDegree = n → ∀ β : L, ∃ γ : L,
        (g.map (algebraMap K L)).eval γ = 0 ∧ ‖β - γ‖ ^ n ≤ ‖(g.map (algebraMap K L)).eval β‖ := by
      intro g hg hgn β
      have hcard : Multiset.card g.roots = n := by
        rw [← hgn]
        exact IsAlgClosed.card_roots_eq_natDegree
      have hprod : (g.roots.map (fun a => Polynomial.X - Polynomial.C a)).prod = g :=
        Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hg (by rw [hcard, hgn])
      have hne : g.roots ≠ 0 := by
        intro h
        rw [h, Multiset.card_zero] at hcard
        exact hn0 hcard.symm
      obtain ⟨a, ha, hmin⟩ := Multiset.exists_min_image (fun a => ‖β - algebraMap K L a‖) hne
      refine ⟨algebraMap K L a, ?_, ?_⟩
      · rw [Polynomial.eval_map, Polynomial.eval₂_at_apply,
          ((Polynomial.mem_roots hg.ne_zero).mp ha).eq_zero, map_zero]
      · have hev : (g.map (algebraMap K L)).eval β = (g.roots.map (fun b => β - algebraMap K L b)).prod := by
          conv_lhs => rw [← hprod]
          rw [Polynomial.map_multiset_prod, Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.map_map]
          congr 1
          apply Multiset.map_congr rfl
          intro b _
          simp
        have key : ∀ s : Multiset K, (∀ b ∈ s, ‖β - algebraMap K L a‖ ≤ ‖β - algebraMap K L b‖) →
            ‖β - algebraMap K L a‖ ^ Multiset.card s ≤ ‖(s.map (fun b => β - algebraMap K L b)).prod‖ := by
          intro s
          induction s using Multiset.induction_on with
          | empty => intro _; simp
          | cons c s ih =>
            intro h
            rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons, norm_mul]
            exact mul_le_mul (h c (by simp)) (ih (fun b hb => h b (Multiset.mem_cons_of_mem hb)))
              (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)
        rw [hev, ← hcard]
        exact key _ (fun b hb => hmin b hb)
    choose r hr using hB
    obtain ⟨C, hC⟩ : ∃ C : ℝ, C = ‖f.eval 0‖ + 1 := ⟨_, rfl⟩
    have hC1 : 1 ≤ C := by rw [hC]; linarith [norm_nonneg (f.eval (0 : L))]
    have hηpos : ∀ k : ℕ, 0 < ((1 / 2 : ℝ) ^ (k + 1)) ^ n / 2 := fun k => by positivity
    have hex : ∀ k : ℕ, ∃ g : Polynomial K, g.Monic ∧ g.natDegree = n ∧ ∀ x : L, ‖x‖ ≤ C + 1 →
        ‖f.eval x - (g.map (algebraMap K L)).eval x‖ ≤ ((1 / 2 : ℝ) ^ (k + 1)) ^ n / 2 :=
      fun k => hA _ (hηpos k) _ (by linarith)
    choose G hGm hGn hGa using hex
    obtain ⟨b, hb0, hbs⟩ : ∃ b : ℕ → L, b 0 = 0 ∧ ∀ k, b (k + 1) = r (G k) (hGm k) (hGn k) (b k) :=
      ⟨fun k => Nat.rec (0 : L) (fun j bj => r (G j) (hGm j) (hGn j) bj) k, rfl, fun k => rfl⟩
    have hroot : ∀ k, ((G k).map (algebraMap K L)).eval (b (k + 1)) = 0 := fun k => by
      rw [hbs k]; exact (hr _ _ _ _).1
    have hstep : ∀ k, ‖b k - b (k + 1)‖ ^ n ≤ ‖((G k).map (algebraMap K L)).eval (b k)‖ := fun k => by
      rw [hbs k]; exact (hr _ _ _ _).2
    have hhalf : ∀ k : ℕ, (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := fun k => pow_le_one₀ (by norm_num) (by norm_num)
    have hη1 : ∀ k : ℕ, ((1 / 2 : ℝ) ^ (k + 1)) ^ n / 2 ≤ (1 / 2 : ℝ) ^ (k + 1) := fun k => by
      have h1 : ((1 / 2 : ℝ) ^ (k + 1)) ^ n ≤ (1 / 2 : ℝ) ^ (k + 1) :=
        pow_le_of_le_one (by positivity) (hhalf k) hn0
      have h2 : 0 ≤ ((1 / 2 : ℝ) ^ (k + 1)) ^ n := by positivity
      linarith
    have hGx : ∀ k (x : L), ‖x‖ ≤ C + 1 →
        ‖((G k).map (algebraMap K L)).eval x‖ ≤ ‖f.eval x‖ + ((1 / 2 : ℝ) ^ (k + 1)) ^ n / 2 := by
      intro k x hx
      have h := hGa k x hx
      have h3 : ‖((G k).map (algebraMap K L)).eval x‖ ≤
          ‖f.eval x‖ + ‖f.eval x - ((G k).map (algebraMap K L)).eval x‖ := by
        calc ‖((G k).map (algebraMap K L)).eval x‖
            = ‖f.eval x - (f.eval x - ((G k).map (algebraMap K L)).eval x)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖f.eval x‖ + ‖f.eval x - ((G k).map (algebraMap K L)).eval x‖ := norm_sub_le _ _
      linarith
    have hfs : ∀ k, ‖b (k + 1)‖ ≤ C + 1 → ‖f.eval (b (k + 1))‖ ≤ ((1 / 2 : ℝ) ^ (k + 1)) ^ n / 2 := by
      intro k hk
      have h := hGa k (b (k + 1)) hk
      rwa [hroot k, sub_zero] at h
    have hb1 : ‖b 1‖ ≤ C := by
      have h := hstep 0
      simp only [zero_add, hb0, zero_sub, norm_neg] at h
      have h0 := hGx 0 0 (by rw [norm_zero]; linarith)
      have h5 := hη1 0
      have h6 := hhalf 0
      have h' : ‖b 1‖ ^ n ≤ C := by rw [hC]; linarith
      by_cases h1 : ‖b 1‖ ≤ 1
      · linarith
      · exact le_trans (le_self_pow₀ (not_le.mp h1).le hn0) h'
    have hdist : ∀ k, ‖b (k + 1)‖ ≤ C + 1 → ‖b (k + 1) - b (k + 1 + 1)‖ ≤ (1 / 2 : ℝ) ^ (k + 1) := by
      intro k hk
      have h := hstep (k + 1)
      have h2 := hGx (k + 1) (b (k + 1)) hk
      have h3 := hfs k hk
      have h4 : (1 / 2 : ℝ) ^ (k + 1 + 1) ≤ (1 / 2 : ℝ) ^ (k + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have h5 : ((1 / 2 : ℝ) ^ (k + 1 + 1)) ^ n ≤ ((1 / 2 : ℝ) ^ (k + 1)) ^ n :=
        pow_le_pow_left₀ (by positivity) h4 n
      have h6 : ‖b (k + 1) - b (k + 1 + 1)‖ ^ n ≤ ((1 / 2 : ℝ) ^ (k + 1)) ^ n := by linarith
      exact le_of_pow_le_pow_left₀ hn0 (by positivity) h6
    have hbound : ∀ k, ‖b (k + 1)‖ ≤ C + 1 - (1 / 2 : ℝ) ^ k := by
      intro k
      induction k with
      | zero => rw [pow_zero]; linarith
      | succ k ih =>
        have hk : ‖b (k + 1)‖ ≤ C + 1 := by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
        have hd1 := hdist k hk
        have htri : ‖b (k + 1 + 1)‖ ≤ ‖b (k + 1)‖ + ‖b (k + 1) - b (k + 1 + 1)‖ := by
          calc ‖b (k + 1 + 1)‖ = ‖b (k + 1) - (b (k + 1) - b (k + 1 + 1))‖ := by rw [sub_sub_cancel]
            _ ≤ ‖b (k + 1)‖ + ‖b (k + 1) - b (k + 1 + 1)‖ := norm_sub_le _ _
        have hp : (1 / 2 : ℝ) ^ k = 2 * (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
        linarith
    have hbR : ∀ k, ‖b (k + 1)‖ ≤ C + 1 := fun k => by
      linarith [hbound k, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
    have hcs : CauchySeq (fun k => b (k + 1)) := by
      refine cauchySeq_of_le_geometric (1 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) (fun k => ?_)
      rw [dist_eq_norm, ← pow_succ']
      exact hdist k (hbR k)
    obtain ⟨β, hβ⟩ := cauchySeq_tendsto_of_complete hcs
    have hlim1 : Filter.Tendsto (fun k => f.eval (b (k + 1))) Filter.atTop (nhds (f.eval β)) :=
      ((show Continuous (fun x : L => f.eval x) by
        have hfe : (fun x : L => f.eval x) = fun x => ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * x ^ i :=
          funext fun x => Polynomial.eval_eq_sum_range x
        rw [hfe]
        exact continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_pow i))).tendsto β).comp hβ
    have hlim0 : Filter.Tendsto (fun k => f.eval (b (k + 1))) Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm (fun k => ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
      have h1 := hfs k (hbR k)
      have h2 := hη1 k
      have h3 : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ k :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith
    exact ⟨β, tendsto_nhds_unique hlim1 hlim0⟩
  infer_instance

theorem Desingularization.SemistableReduction.RegularModels.AdditiveCurves.ClopenSpectrum.isAlgClosed_of_denseRange {K : Type*} {L : Type*} [Field K]
    [NontriviallyNormedField L] [CompleteSpace L] [IsUltrametricDist L] (p : ℕ) [Fact (Nat.Prime p)]
    [CharP L p] [Algebra K L] (hd : DenseRange (algebraMap K L)) [IsAlgClosed K] : IsAlgClosed L := by
  refine IsAlgClosed.of_exists_root L ?_
  intro f hf hirr
  obtain ⟨n, hn⟩ : ∃ n, f.natDegree = n := ⟨_, rfl⟩
  have hn0 : n ≠ 0 := by
    rw [← hn]
    exact (Polynomial.natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible hirr)).ne'
  have hA : ∀ η : ℝ, 0 < η → ∀ r : ℝ, 0 ≤ r → ∃ g : Polynomial K, g.Monic ∧ g.natDegree = n ∧
      ∀ x : L, ‖x‖ ≤ r → ‖f.eval x - (g.map (algebraMap K L)).eval x‖ ≤ η := by
    intro η hη r hr
    obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = ∑ i ∈ Finset.range n, r ^ i := ⟨_, rfl⟩
    have hS : 0 ≤ S := by rw [hSdef]; exact Finset.sum_nonneg (fun i _ => pow_nonneg hr i)
    have hδ : 0 < η / (S + 1) := div_pos hη (by linarith)
    have hex : ∀ i : ℕ, ∃ a : K, dist (f.coeff i) (algebraMap K L a) < η / (S + 1) :=
      fun i => Metric.denseRange_iff.mp hd (f.coeff i) _ hδ
    choose a ha using hex
    have hq : (∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ (i : ℕ)).degree < (n : WithBot ℕ) :=
      Polynomial.degree_sum_fin_lt _
    refine ⟨Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ (i : ℕ),
      Polynomial.monic_X_pow_add hq, ?_, ?_⟩
    · rw [Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
        Polynomial.natDegree_X_pow]
    · intro x hx
      have hfx : f.eval x = x ^ n + ∑ i ∈ Finset.range n, f.coeff i * x ^ i := by
        conv_lhs => rw [hf.as_sum]
        simp [Polynomial.eval_finsetSum, hn]
      have hgx : ((Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ (i : ℕ)).map
          (algebraMap K L)).eval x = x ^ n + ∑ i ∈ Finset.range n, algebraMap K L (a i) * x ^ i := by
        simp
        exact Fin.sum_univ_eq_sum_range (fun i => algebraMap K L (a i) * x ^ i) n
      rw [hfx, hgx, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      calc ‖∑ i ∈ Finset.range n, (f.coeff i * x ^ i - algebraMap K L (a i) * x ^ i)‖
          ≤ ∑ i ∈ Finset.range n, ‖f.coeff i * x ^ i - algebraMap K L (a i) * x ^ i‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.range n, η / (S + 1) * r ^ i := by
          apply Finset.sum_le_sum
          intro i _
          rw [← sub_mul, norm_mul, norm_pow, ← dist_eq_norm]
          exact mul_le_mul (ha i).le (pow_le_pow_left₀ (norm_nonneg x) hx i)
            (pow_nonneg (norm_nonneg x) i) hδ.le
        _ = η / (S + 1) * S := by rw [← Finset.mul_sum, ← hSdef]
        _ ≤ η := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
          nlinarith
  have hB : ∀ g : Polynomial K, g.Monic → g.natDegree = n → ∀ β : L, ∃ γ : L,
      (g.map (algebraMap K L)).eval γ = 0 ∧ ‖β - γ‖ ^ n ≤ ‖(g.map (algebraMap K L)).eval β‖ := by
    intro g hg hgn β
    have hcard : Multiset.card g.roots = n := by
      rw [← hgn]
      exact IsAlgClosed.card_roots_eq_natDegree
    have hprod : (g.roots.map (fun a => Polynomial.X - Polynomial.C a)).prod = g :=
      Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hg (by rw [hcard, hgn])
    have hne : g.roots ≠ 0 := by
      intro h
      rw [h, Multiset.card_zero] at hcard
      exact hn0 hcard.symm
    obtain ⟨a, ha, hmin⟩ := Multiset.exists_min_image (fun a => ‖β - algebraMap K L a‖) hne
    refine ⟨algebraMap K L a, ?_, ?_⟩
    · rw [Polynomial.eval_map, Polynomial.eval₂_at_apply,
        ((Polynomial.mem_roots hg.ne_zero).mp ha).eq_zero, map_zero]
    · have hev : (g.map (algebraMap K L)).eval β = (g.roots.map (fun b => β - algebraMap K L b)).prod := by
        conv_lhs => rw [← hprod]
        rw [Polynomial.map_multiset_prod, Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.map_map]
        congr 1
        apply Multiset.map_congr rfl
        intro b _
        simp
      have key : ∀ s : Multiset K, (∀ b ∈ s, ‖β - algebraMap K L a‖ ≤ ‖β - algebraMap K L b‖) →
          ‖β - algebraMap K L a‖ ^ Multiset.card s ≤ ‖(s.map (fun b => β - algebraMap K L b)).prod‖ := by
        intro s
        induction s using Multiset.induction_on with
        | empty => intro _; simp
        | cons c s ih =>
          intro h
          rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons, norm_mul]
          exact mul_le_mul (h c (by simp)) (ih (fun b hb => h b (Multiset.mem_cons_of_mem hb)))
            (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)
      rw [hev, ← hcard]
      exact key _ (fun b hb => hmin b hb)
  choose r hr using hB
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = ‖f.eval 0‖ + 1 := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := by rw [hC]; linarith [norm_nonneg (f.eval (0 : L))]
  have hηpos : ∀ k : ℕ, 0 < ((1 / 2 : ℝ) ^ (k + 1)) ^ n / 2 := fun k => by positivity
  have hex : ∀ k : ℕ, ∃ g : Polynomial K, g.Monic ∧ g.natDegree = n ∧ ∀ x : L, ‖x‖ ≤ C + 1 →
      ‖f.eval x - (g.map (algebraMap K L)).eval x‖ ≤ ((1 / 2 : ℝ) ^ (k + 1)) ^ n / 2 :=
    fun k => hA _ (hηpos k) _ (by linarith)
  choose G hGm hGn hGa using hex
  obtain ⟨b, hb0, hbs⟩ : ∃ b : ℕ → L, b 0 = 0 ∧ ∀ k, b (k + 1) = r (G k) (hGm k) (hGn k) (b k) :=
    ⟨fun k => Nat.rec (0 : L) (fun j bj => r (G j) (hGm j) (hGn j) bj) k, rfl, fun k => rfl⟩
  have hroot : ∀ k, ((G k).map (algebraMap K L)).eval (b (k + 1)) = 0 := fun k => by
    rw [hbs k]; exact (hr _ _ _ _).1
  have hstep : ∀ k, ‖b k - b (k + 1)‖ ^ n ≤ ‖((G k).map (algebraMap K L)).eval (b k)‖ := fun k => by
    rw [hbs k]; exact (hr _ _ _ _).2
  have hhalf : ∀ k : ℕ, (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := fun k => pow_le_one₀ (by norm_num) (by norm_num)
  have hη1 : ∀ k : ℕ, ((1 / 2 : ℝ) ^ (k + 1)) ^ n / 2 ≤ (1 / 2 : ℝ) ^ (k + 1) := fun k => by
    have h1 : ((1 / 2 : ℝ) ^ (k + 1)) ^ n ≤ (1 / 2 : ℝ) ^ (k + 1) :=
      pow_le_of_le_one (by positivity) (hhalf k) hn0
    have h2 : 0 ≤ ((1 / 2 : ℝ) ^ (k + 1)) ^ n := by positivity
    linarith
  have hGx : ∀ k (x : L), ‖x‖ ≤ C + 1 →
      ‖((G k).map (algebraMap K L)).eval x‖ ≤ ‖f.eval x‖ + ((1 / 2 : ℝ) ^ (k + 1)) ^ n / 2 := by
    intro k x hx
    have h := hGa k x hx
    have h3 : ‖((G k).map (algebraMap K L)).eval x‖ ≤
        ‖f.eval x‖ + ‖f.eval x - ((G k).map (algebraMap K L)).eval x‖ := by
      calc ‖((G k).map (algebraMap K L)).eval x‖
          = ‖f.eval x - (f.eval x - ((G k).map (algebraMap K L)).eval x)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖f.eval x‖ + ‖f.eval x - ((G k).map (algebraMap K L)).eval x‖ := norm_sub_le _ _
    linarith
  have hfs : ∀ k, ‖b (k + 1)‖ ≤ C + 1 → ‖f.eval (b (k + 1))‖ ≤ ((1 / 2 : ℝ) ^ (k + 1)) ^ n / 2 := by
    intro k hk
    have h := hGa k (b (k + 1)) hk
    rwa [hroot k, sub_zero] at h
  have hb1 : ‖b 1‖ ≤ C := by
    have h := hstep 0
    simp only [zero_add, hb0, zero_sub, norm_neg] at h
    have h0 := hGx 0 0 (by rw [norm_zero]; linarith)
    have h5 := hη1 0
    have h6 := hhalf 0
    have h' : ‖b 1‖ ^ n ≤ C := by rw [hC]; linarith
    by_cases h1 : ‖b 1‖ ≤ 1
    · linarith
    · exact le_trans (le_self_pow₀ (not_le.mp h1).le hn0) h'
  have hdist : ∀ k, ‖b (k + 1)‖ ≤ C + 1 → ‖b (k + 1) - b (k + 1 + 1)‖ ≤ (1 / 2 : ℝ) ^ (k + 1) := by
    intro k hk
    have h := hstep (k + 1)
    have h2 := hGx (k + 1) (b (k + 1)) hk
    have h3 := hfs k hk
    have h4 : (1 / 2 : ℝ) ^ (k + 1 + 1) ≤ (1 / 2 : ℝ) ^ (k + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h5 : ((1 / 2 : ℝ) ^ (k + 1 + 1)) ^ n ≤ ((1 / 2 : ℝ) ^ (k + 1)) ^ n :=
      pow_le_pow_left₀ (by positivity) h4 n
    have h6 : ‖b (k + 1) - b (k + 1 + 1)‖ ^ n ≤ ((1 / 2 : ℝ) ^ (k + 1)) ^ n := by linarith
    exact le_of_pow_le_pow_left₀ hn0 (by positivity) h6
  have hbound : ∀ k, ‖b (k + 1)‖ ≤ C + 1 - (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => rw [pow_zero]; linarith
    | succ k ih =>
      have hk : ‖b (k + 1)‖ ≤ C + 1 := by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
      have hd1 := hdist k hk
      have htri : ‖b (k + 1 + 1)‖ ≤ ‖b (k + 1)‖ + ‖b (k + 1) - b (k + 1 + 1)‖ := by
        calc ‖b (k + 1 + 1)‖ = ‖b (k + 1) - (b (k + 1) - b (k + 1 + 1))‖ := by rw [sub_sub_cancel]
          _ ≤ ‖b (k + 1)‖ + ‖b (k + 1) - b (k + 1 + 1)‖ := norm_sub_le _ _
      have hp : (1 / 2 : ℝ) ^ k = 2 * (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
      linarith
  have hbR : ∀ k, ‖b (k + 1)‖ ≤ C + 1 := fun k => by
    linarith [hbound k, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
  have hcs : CauchySeq (fun k => b (k + 1)) := by
    refine cauchySeq_of_le_geometric (1 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) (fun k => ?_)
    rw [dist_eq_norm, ← pow_succ']
    exact hdist k (hbR k)
  obtain ⟨β, hβ⟩ := cauchySeq_tendsto_of_complete hcs
  have hlim1 : Filter.Tendsto (fun k => f.eval (b (k + 1))) Filter.atTop (nhds (f.eval β)) :=
    ((show Continuous (fun x : L => f.eval x) by
      have hfe : (fun x : L => f.eval x) = fun x => ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * x ^ i :=
        funext fun x => Polynomial.eval_eq_sum_range x
      rw [hfe]
      exact continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_pow i))).tendsto β).comp hβ
  have hlim0 : Filter.Tendsto (fun k => f.eval (b (k + 1))) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm (fun k => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
    have h1 := hfs k (hbR k)
    have h2 := hη1 k
    have h3 : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  exact ⟨β, tendsto_nhds_unique hlim1 hlim0⟩
