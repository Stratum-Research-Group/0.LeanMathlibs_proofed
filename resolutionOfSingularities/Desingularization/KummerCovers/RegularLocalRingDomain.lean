import Mathlib

open IsLocalRing Pointwise

universe u

namespace Desingularization.SemistableModelConstruction.ToricModels.KummerCovers

theorem smul_top_eq_span_singleton {R : Type u} [CommRing R] (x : R) :
    x • (⊤ : Submodule R R) = Ideal.span {x} := by
  rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top]

theorem ringKrullDim_nonpos_of_forall_isPrime_eq {R : Type u} [CommRing R] [IsLocalRing R]
    (h : ∀ I : Ideal R, I.IsPrime → I = maximalIdeal R) : ringKrullDim R ≤ 0 := by
  have : Ring.KrullDimLE 0 R := Ring.krullDimLE_zero_iff.2 fun I hI => (h I hI) ▸ inferInstance
  exact Ring.krullDimLE_iff.1 this

theorem natCast_le_of_succ_le {n : ℕ} {d : WithBot ℕ∞} (h : ((n + 1 : ℕ) : WithBot ℕ∞) ≤ d + 1) :
    (n : WithBot ℕ∞) ≤ d := by
  induction d using WithBot.recBotCoe with
  | bot => simp at h
  | coe d =>
    induction d using ENat.recTopCoe with
    | top => exact le_top
    | coe k =>
      have h' : n + 1 ≤ k + 1 := by exact_mod_cast h
      exact_mod_cast Nat.le_of_succ_le_succ h'

theorem isDomain_of_gens : ∀ (n : ℕ) (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (g : Fin n → R), Ideal.span (Set.range g) = maximalIdeal R → (n : WithBot ℕ∞) ≤ ringKrullDim R →
    IsDomain R := by
  intro n
  induction n with
  | zero =>
    intro R _ _ _ g hg _
    have : maximalIdeal R = ⊥ := by rw [← hg]; simp [Set.range_eq_empty]
    exact (isField_iff_maximalIdeal_eq.2 this).isDomain
  | succ n ih =>
    intro R _ _ _ g hg hd
    classical
    have hfin := minimalPrimes.finite_of_isNoetherianRing R
    have hdim : ¬ ringKrullDim R ≤ 0 := fun h0 => by
      have h1 : ((n + 1 : ℕ) : WithBot ℕ∞) ≤ ((0 : ℕ) : WithBot ℕ∞) := hd.trans (by simpa using h0)
      have h2 : n + 1 ≤ 0 := by exact_mod_cast h1
      omega
    let s : Finset (Ideal R) := insert (maximalIdeal R ^ 2) hfin.toFinset
    have hnot : ¬ ((maximalIdeal R : Set R) ⊆ ⋃ i ∈ (s : Set (Ideal R)), ((id i : Ideal R) : Set R)) := by
      rw [Ideal.subset_union_prime (f := id) (maximalIdeal R ^ 2) (maximalIdeal R ^ 2)]
      · rintro ⟨i, hi, hle⟩
        rcases Finset.mem_insert.1 hi with rfl | hi
        · have hbot : maximalIdeal R = ⊥ := by
            refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) (maximalIdeal R)
              (IsNoetherian.noetherian _) ?_ (jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
            simpa [smul_eq_mul, pow_two] using hle
          exact hdim (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ringKrullDim_nonpos_of_forall_isPrime_eq fun I hI =>
            le_antisymm (le_maximalIdeal hI.ne_top) (hbot ▸ bot_le))
        · have hmin := hfin.mem_toFinset.1 hi
          have hi_eq : (id i : Ideal R) = maximalIdeal R := le_antisymm (le_maximalIdeal hmin.1.1.ne_top) hle
          exact hdim (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ringKrullDim_nonpos_of_forall_isPrime_eq fun I hI => by
            have hI' : I ≤ maximalIdeal R := le_maximalIdeal hI.ne_top
            rw [← hi_eq] at hI' ⊢
            exact le_antisymm hI' (hmin.2 ⟨hI, bot_le⟩ hI'))
      · intro i hi h1 _
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact absurd rfl h1
        · exact (hfin.mem_toFinset.1 hi).1.1
    obtain ⟨x, hxm, hxU⟩ := Set.not_subset.1 hnot
    simp only [Set.mem_iUnion, not_exists, s, Finset.coe_insert, Set.mem_insert_iff, id] at hxU
    have hx2 : x ∉ maximalIdeal R ^ 2 := fun h => hxU _ (Or.inl rfl) h
    have hxp : ∀ p ∈ minimalPrimes R, x ∉ p := fun p hp h =>
      hxU p (Or.inr (by simpa using hp)) h

    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 (hg ▸ hxm)
    obtain ⟨j, hj⟩ : ∃ j, c j ∉ maximalIdeal R := by
      by_contra hcon
      push Not at hcon
      apply hx2
      rw [← hc, pow_two]
      refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul (hcon i) ?_
      rw [← hg]; exact Ideal.subset_span ⟨i, rfl⟩
    have hcu : IsUnit (c j) := by simpa using hj

    let I : Ideal R := Ideal.span {x}
    have hI : I ≠ ⊤ := fun h => by
      have : x ∈ maximalIdeal R := hxm
      exact (maximalIdeal.isMaximal R).ne_top (by
        rw [eq_top_iff, ← h]; exact Ideal.span_le.2 (Set.singleton_subset_iff.2 this))
    have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI
    have : IsLocalRing (R ⧸ I) := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    let g' : Fin n → R ⧸ I := fun i => Ideal.Quotient.mk I (g (j.succAbove i))
    have hg' : Ideal.span (Set.range g') = maximalIdeal (R ⧸ I) := by
      rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective, ← hg,
        Ideal.map_span, ← Set.range_comp]
      apply le_antisymm
      · refine Ideal.span_mono ?_
        rintro _ ⟨i, rfl⟩
        exact ⟨j.succAbove i, rfl⟩
      · refine Ideal.span_le.2 ?_
        rintro _ ⟨i, rfl⟩
        show Ideal.Quotient.mk I (g i) ∈ _
        by_cases hij : i = j
        · subst hij
          have hsum : Ideal.Quotient.mk I (c i) * Ideal.Quotient.mk I (g i) =
              - ∑ k : Fin n, Ideal.Quotient.mk I (c (i.succAbove k)) * g' k := by
            have h0 : Ideal.Quotient.mk I x = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
            rw [← hc, Fin.sum_univ_succAbove _ i] at h0
            simp only [smul_eq_mul, map_add, map_mul, map_sum] at h0
            rw [eq_neg_iff_add_eq_zero]; exact h0
          have hu : IsUnit (Ideal.Quotient.mk I (c i)) := hcu.map _
          have : Ideal.Quotient.mk I (g i) = hu.unit⁻¹ * (- ∑ k : Fin n, Ideal.Quotient.mk I (c (i.succAbove k)) * g' k) := by
            rw [← hsum, ← mul_assoc, IsUnit.val_inv_mul, one_mul]
          rw [this]
          refine Ideal.mul_mem_left _ _ ((Ideal.neg_mem_iff _).2 (Ideal.sum_mem _ fun k _ =>
            Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)))
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
          exact Ideal.subset_span ⟨k, rfl⟩
    have hd' : (n : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ I) := by
      have h1 := ringKrullDim_le_ringKrullDim_quotSMulTop_succ (R := R) hxm
      rw [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.smul_top_eq_span_singleton] at h1
      exact Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.natCast_le_of_succ_le (hd.trans h1)
    have := ih (R ⧸ I) g' hg' hd'
    have hIp : I.IsPrime := (Ideal.Quotient.isDomain_iff_prime I).1 inferInstance
    obtain ⟨p, hp, hpI⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal R)) (J := I) bot_le
    have hxp' : x ∉ p := hxp p hp
    have hpp : p ≤ maximalIdeal R • p := by
      intro y hy
      obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.1 (hpI hy)
      have hz : z ∈ p := (hp.1.1.mem_or_mem hy).resolve_right hxp'
      rw [mul_comm]
      exact Submodule.smul_mem_smul hxm hz
    have hp0 : p = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) p
      (IsNoetherian.noetherian _) hpp (jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
    have hbot : (⊥ : Ideal R).IsPrime := hp0 ▸ hp.1.1
    exact (RingEquiv.quotientBot R).isDomain_iff.1 ((Ideal.Quotient.isDomain_iff_prime _).2 hbot)

theorem isDomain_of_isRegularLocalRing (R : Type u) [CommRing R] [IsRegularLocalRing R] : IsDomain R := by
  obtain ⟨s, hs, hspan⟩ := (IsNoetherian.noetherian (maximalIdeal R)).exists_span_set_encard_eq_spanFinrank
  have hsf : s.Finite := Set.finite_of_encard_eq_coe hs
  have hcard : hsf.toFinset.card = (maximalIdeal R).spanFinrank := by
    have := hsf.encard_eq_coe_toFinset_card
    rw [this] at hs
    exact_mod_cast hs
  refine isDomain_of_gens hsf.toFinset.card R (fun i => ((hsf.toFinset.equivFin.symm i : hsf.toFinset) : R))
    ?_ ?_
  · rw [← hspan]; congr 1; ext y; constructor
    · rintro ⟨i, rfl⟩; exact hsf.mem_toFinset.1 (hsf.toFinset.equivFin.symm i).2
    · intro hy
      exact ⟨hsf.toFinset.equivFin ⟨y, hsf.mem_toFinset.2 hy⟩, by simp⟩
  · rw [hcard]; exact (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).le

end Desingularization.SemistableModelConstruction.ToricModels.KummerCovers
