import LargeCharacteristic.Foundations.FiniteAlgebraRank

namespace LargeCharacteristic

open Module Cardinal

variable {R : Type*} [CommRing R] [IsDomain R] {M : Type*} [AddCommGroup M] [Module R M]

theorem genericRankFamily_eq_card {ι : Type*} [Fintype ι] {d : ι → M}
    (hd : LinearIndependent R d)
    (ht : ∀ m : M, ∃ a : R, a ≠ 0 ∧ a • m ∈ Submodule.span R (Set.range d)) :
    genericRank R M = Fintype.card ι := by
  rw [finiteAlgebraRank_genericRank_eq_finrank]
  have h0 : Module.rank R (M ⧸ Submodule.span R (Set.range d)) = 0 := by
    rw [rank_eq_zero_iff]
    intro q
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨a, ha, hm⟩ := ht m
    exact ⟨a, ha, by rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]; exact hm⟩
  have h1 := rank_quotient_add_rank_of_isDomain (Submodule.span R (Set.range d))
  rw [h0, zero_add, rank_span hd] at h1
  classical
  rw [Module.finrank, ← h1, Cardinal.mk_fintype, Cardinal.toNat_natCast,
    Set.card_range_of_injective hd.injective]

theorem genericRankFamily_exists [IsNoetherianRing R] [Module.Finite R M] :
    ∃ d : Fin (genericRank R M) → M, LinearIndependent R d ∧
      ∀ m : M, ∃ a : R, a ≠ 0 ∧ a • m ∈ Submodule.span R (Set.range d) := by
  classical
  obtain ⟨s, hs, hmax⟩ := exists_maximal_linearIndepOn R (id : M → M)
  have hli : LinearIndependent R (fun x : s => (x : M)) := hs
  have : Finite s := hli.finite_of_isNoetherian
  have := Fintype.ofFinite s
  have ht : ∀ m : M, ∃ a : R, a ≠ 0 ∧ a • m ∈ Submodule.span R (Set.range fun x : s => (x : M)) := by
    intro m
    have hr : Set.range (fun x : s => (x : M)) = id '' s := by simp
    rw [hr]
    by_cases hm : m ∈ s
    · exact ⟨1, one_ne_zero, by rw [one_smul]; exact Submodule.subset_span ⟨m, hm, rfl⟩⟩
    · exact hmax m hm
  have hcard := genericRankFamily_eq_card hli ht
  let e : s ≃ Fin (genericRank R M) := (Fintype.equivFin s).trans (finCongr hcard.symm)
  refine ⟨fun i => (e.symm i : M), hli.comp _ e.symm.injective, fun m => ?_⟩
  obtain ⟨a, ha, hm⟩ := ht m
  refine ⟨a, ha, ?_⟩
  have hr : Set.range (fun i => (e.symm i : M)) = Set.range (fun x : s => (x : M)) :=
    (e.symm.surjective.range_comp _)
  rw [hr]
  exact hm

theorem genericRankFamily_exists_of_bound (n : ℕ)
    (hb : ∀ s : Finset M, LinearIndependent R (fun x : s => (x : M)) → s.card ≤ n) :
    ∃ d : Fin (genericRank R M) → M, LinearIndependent R d ∧
      ∀ m : M, ∃ a : R, a ≠ 0 ∧ a • m ∈ Submodule.span R (Set.range d) := by
  classical
  obtain ⟨s, hs, hmax⟩ := exists_maximal_linearIndepOn R (id : M → M)
  have hli : LinearIndependent R (fun x : s => (x : M)) := hs
  have hfin : s.Finite := by
    by_contra hinf
    obtain ⟨t, hts, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (n + 1)
    have := hb t (hli.comp (fun x : (t : Set M) => (⟨x, hts x.2⟩ : s))
      (fun x y h => Subtype.ext (congrArg Subtype.val h :)))
    omega
  have := hfin.fintype
  have ht : ∀ m : M, ∃ a : R, a ≠ 0 ∧ a • m ∈ Submodule.span R (Set.range fun x : s => (x : M)) := by
    intro m
    have hr : Set.range (fun x : s => (x : M)) = id '' s := by simp
    rw [hr]
    by_cases hm : m ∈ s
    · exact ⟨1, one_ne_zero, by rw [one_smul]; exact Submodule.subset_span ⟨m, hm, rfl⟩⟩
    · exact hmax m hm
  have hcard := genericRankFamily_eq_card hli ht
  let e : s ≃ Fin (genericRank R M) := (Fintype.equivFin s).trans (finCongr hcard.symm)
  refine ⟨fun i => (e.symm i : M), hli.comp _ e.symm.injective, fun m => ?_⟩
  obtain ⟨a, ha, hm⟩ := ht m
  refine ⟨a, ha, ?_⟩
  have hr : Set.range (fun i => (e.symm i : M)) = Set.range (fun x : s => (x : M)) :=
    (e.symm.surjective.range_comp _)
  rw [hr]
  exact hm

theorem genericRankFamily_torsion_mem_of_mem_span {N : Submodule R M} {S : Set M}
    (hS : ∀ s ∈ S, ∃ a : R, a ≠ 0 ∧ a • s ∈ N) {m : M} (hm : m ∈ Submodule.span R S) :
    ∃ a : R, a ≠ 0 ∧ a • m ∈ N := by
  induction hm using Submodule.span_induction with
  | mem s hs => exact hS s hs
  | zero => exact ⟨1, one_ne_zero, by rw [smul_zero]; exact zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, hax⟩ := hx
    obtain ⟨b, hb, hby⟩ := hy
    refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
    rw [smul_add, mul_comm a b, mul_smul, mul_comm b a, mul_smul a b y]
    exact add_mem (N.smul_mem _ hax) (N.smul_mem _ hby)
  | smul r x _ hx =>
    obtain ⟨a, ha, hax⟩ := hx
    exact ⟨a, ha, by rw [smul_comm]; exact N.smul_mem _ hax⟩

theorem genericRankFamily_isIntegral_of_relation {S E : Type*} [CommRing S] [CommRing E] [Algebra S E]
    {x : E} {μ : ℕ} (a : ℕ → E) (ha : ∀ l ∈ Finset.Icc 1 μ, IsIntegral S (a l))
    (h : x ^ μ + ∑ l ∈ Finset.Icc 1 μ, a l * x ^ (μ - l) = 0) : IsIntegral S x := by
  classical
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ⟨Polynomial.X, Polynomial.monic_X, Subsingleton.elim _ _⟩
  have hx : IsIntegral (integralClosure S E) x := by
    let a' : ℕ → integralClosure S E := fun l =>
      if hl : l ∈ Finset.Icc 1 μ then ⟨a l, ha l hl⟩ else 0
    refine ⟨Polynomial.X ^ μ + ∑ l ∈ Finset.Icc 1 μ, Polynomial.C (a' l) * Polynomial.X ^ (μ - l),
      ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos μ with hμ | hμ
      · subst hμ
        simp
      apply Polynomial.Monic.add_of_left (Polynomial.monic_X_pow μ)
      rw [Polynomial.degree_X_pow]
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe μ)).mpr fun l hl => ?_
      refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) ?_
      rw [Finset.mem_Icc] at hl
      have h1 : μ - l < μ := by omega
      exact WithBot.coe_lt_coe.mpr (by exact_mod_cast h1)
    · rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum]
      simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
      rw [← h]
      congr 1
      refine Finset.sum_congr rfl fun l hl => ?_
      simp only [a', dif_pos hl]
      rfl
  exact isIntegral_trans x hx

end LargeCharacteristic
