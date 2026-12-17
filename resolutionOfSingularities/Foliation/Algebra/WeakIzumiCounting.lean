import Foliation.Algebra.WeakIzumiLength

namespace Foliation.Algebra

open IsLocalRing Module Algebra

variable {R : Type*} [CommRing R] [IsLocalRing R]

lemma exists_generators_extending_of_notMem_sq [IsNoetherianRing R] (t : ℕ)
    (hemb : finrank (ResidueField R) (CotangentSpace R) ≤ t + 1)
    {x : R} (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2) :
    ∃ y : Fin t → R, Ideal.span {x} ⊔ Ideal.span (Set.range y) = maximalIdeal R := by
  classical
  set k := ResidueField R
  set V := CotangentSpace R
  set v0 : V := (maximalIdeal R).toCotangent ⟨x, hx⟩ with hv0
  have hv0ne : v0 ≠ 0 := by
    rw [hv0, Ne, Ideal.toCotangent_eq_zero]; exact hx2
  have hfinV : FiniteDimensional k V := inferInstance
  set L := Submodule.span k {v0}
  have hL : finrank k L = 1 := finrank_span_singleton hv0ne
  have hW : finrank k (V ⧸ L) ≤ t := by
    have := Submodule.finrank_quotient_add_finrank L
    have hemb' : finrank k V ≤ t + 1 := hemb
    omega
  let bW := Module.finBasis k (V ⧸ L)
  let w' : Fin t → V ⧸ L := fun i =>
    if h : (i : ℕ) < finrank k (V ⧸ L) then bW ⟨i, h⟩ else 0
  let w : Fin t → V := fun i => (Submodule.mkQ_surjective L (w' i)).choose
  have hw : ∀ i, L.mkQ (w i) = w' i := fun i => (Submodule.mkQ_surjective L (w' i)).choose_spec
  let y' : Fin t → maximalIdeal R := fun i => ((maximalIdeal R).toCotangent_surjective (w i)).choose
  have hy' : ∀ i, (maximalIdeal R).toCotangent (y' i) = w i :=
    fun i => ((maximalIdeal R).toCotangent_surjective (w i)).choose_spec
  refine ⟨fun i => (y' i : R), ?_⟩

  set Y : Set (maximalIdeal R) := insert ⟨x, hx⟩ (Set.range y')
  have himg : (maximalIdeal R).toCotangent '' Y = insert v0 (Set.range w) := by
    rw [Set.image_insert_eq, ← Set.range_comp]
    congr 1
    congr 1
    funext i
    exact hy' i
  have hspan : Submodule.span k (insert v0 (Set.range w)) = ⊤ := by
    set U := Submodule.span k (insert v0 (Set.range w))
    have hLU : L ≤ U := Submodule.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
    have hmap : Submodule.map L.mkQ U = ⊤ := by
      rw [eq_top_iff, ← bW.span_eq, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have hj : ((⟨j, Nat.lt_of_lt_of_le j.2 hW⟩ : Fin t) : ℕ) < finrank k (V ⧸ L) := j.2
      refine ⟨w ⟨j, Nat.lt_of_lt_of_le j.2 hW⟩,
        Submodule.subset_span (Set.mem_insert_of_mem _ ⟨_, rfl⟩), ?_⟩
      rw [hw]
      simp only [w', dif_pos hj]
    rw [Submodule.map_mkQ_eq_top, sup_eq_right.2 hLU] at hmap
    exact hmap
  rw [← himg, CotangentSpace.span_image_eq_top_iff] at hspan
  have := congrArg (Submodule.map (maximalIdeal R).subtype) hspan
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at this
  refine (Ideal.span_insert _ _).symm.trans (Eq.trans ?_ this)
  show Submodule.span R _ = Submodule.span R _
  congr 1
  rw [Set.image_insert_eq, ← Set.range_comp]
  rfl

lemma pow_mem_of_mul_le_filtration (a : ℕ → Ideal R) (ha_mul : ∀ i j, a i * a j ≤ a (i + j)) {r : R}
    (hr : r ∈ a 1) : ∀ n : ℕ, r ^ (n + 1) ∈ a (n + 1)
  | 0 => by simpa using hr
  | n + 1 => by
    rw [pow_succ]
    exact ha_mul (n + 1) 1 (Ideal.mul_mem_mul (pow_mem_of_mul_le_filtration a ha_mul hr n) hr)

lemma pow_le_sum_range_pow (t Q : ℕ) : Q ^ (t + 1) ≤ ∑ k ∈ Finset.range (Q + Q), (k + 1) ^ t := by
  rw [Finset.sum_range_add]
  have : ∑ k ∈ Finset.range Q, Q ^ t ≤ ∑ k ∈ Finset.range Q, (Q + k + 1) ^ t :=
    Finset.sum_le_sum (fun k _ => Nat.pow_le_pow_left (by omega) t)
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at this
  rw [pow_succ, mul_comm]
  exact le_add_left this

theorem weakIzumi_filtration_bound [IsNoetherianRing R] (t : ℕ)
    (hemb : finrank (ResidueField R) (CotangentSpace R) ≤ t + 1)
    (a : ℕ → Ideal R) (ha_anti : Antitone a) (ha_mul : ∀ i j, a i * a j ≤ a (i + j))
    (ha1 : maximalIdeal R ≤ a 1) (ha1' : a 1 ≤ maximalIdeal R)
    (C : ℕ) (hC : 0 < C) (P : (n : ℕ) → (Fin t → Fin (n + 1)) → R)
    (hP : ∀ n α, P n α ∈ a (n * C))
    (hind : ∀ n (c : (Fin t → Fin (n + 1)) → R), (∑ α, c α * P n α) ∈ a (n * C + 1) →
      ∀ α, c α ∈ maximalIdeal R) :
    ∃ q : ℕ, 0 < q ∧ a q ≤ maximalIdeal R ^ 2 := by
  classical
  set Q := (2 * C) ^ t + 1 with hQ
  have hQ1 : 1 ≤ Q := by omega
  refine ⟨(Q + Q) * C, by positivity, ?_⟩
  set q := (Q + Q) * C with hq
  intro x hxq
  by_contra hx2
  have hq1 : 1 ≤ q := by rw [hq]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hxm : x ∈ maximalIdeal R := ha1' (ha_anti hq1 hxq)
  obtain ⟨y, hy⟩ := exists_generators_extending_of_notMem_sq t hemb hxm hx2

  have hym : ∀ i, y i ∈ maximalIdeal R := fun i => by
    rw [← hy]; exact Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩)
  have hI0 : Ideal.span {x} ⊔ Ideal.span (Set.range fun i => y i ^ q) ≤ a q := by
    refine sup_le ((Ideal.span_singleton_le_iff_mem _).2 hxq) ?_
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨q', hq'⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    rw [hq']
    exact pow_mem_of_mul_le_filtration a ha_mul (ha1 (hym i)) q'
  have hup : Module.length R (R ⧸ a q) ≤ (q : ℕ∞) ^ t := by
    calc Module.length R (R ⧸ a q)
        ≤ Module.length R (R ⧸ (Ideal.span {x} ⊔ Ideal.span (Set.range fun i => y i ^ q))) :=
          length_quotient_le_of_le hI0
      _ ≤ (∏ _i : Fin t, (q : ℕ∞)) *
            Module.length R (R ⧸ (Ideal.span {x} ⊔ Ideal.span (Set.range y))) :=
          length_quotient_pow_family_sup_le t y (fun _ => q) _
      _ = (q : ℕ∞) ^ t := by rw [hy, length_quotient_maximalIdeal]; simp

  have hlow : ∀ n : ℕ, ((∑ k ∈ Finset.range n, (k + 1) ^ t : ℕ) : ℕ∞) ≤
      Module.length R (R ⧸ a (n * C)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : a (n * C + 1) ≤ a (n * C) := ha_anti (by omega)
      have h2 := length_add_card_le_of_independent h1 (P n) (hP n) (hind n)
      have h3 : Module.length R (R ⧸ a (n * C + 1)) ≤ Module.length R (R ⧸ a ((n + 1) * C)) :=
        length_quotient_le_of_le (ha_anti (by nlinarith))
      rw [Finset.sum_range_succ, Nat.cast_add]
      simp only [Fintype.card_fun, Fintype.card_fin] at h2
      calc _ ≤ Module.length R (R ⧸ a (n * C)) + (((n + 1) ^ t : ℕ) : ℕ∞) := add_le_add ih le_rfl
        _ ≤ _ := h2.trans h3
  have hl := hlow (Q + Q)
  rw [← hq] at hl
  have hcomb : (((∑ k ∈ Finset.range (Q + Q), (k + 1) ^ t : ℕ)) : ℕ∞) ≤ ((q ^ t : ℕ) : ℕ∞) := by
    rw [Nat.cast_pow]; exact hl.trans hup
  have hcomb' := Nat.cast_le.1 hcomb
  have hs := pow_le_sum_range_pow t Q
  have hlt : q ^ t < Q ^ (t + 1) := by
    rw [hq, pow_succ, show (Q + Q) * C = 2 * C * Q by ring, mul_pow, mul_comm ((2 * C) ^ t)]
    exact (Nat.mul_lt_mul_left (by positivity)).2 (by rw [hQ]; exact Nat.lt_succ_self _)
  omega

end Foliation.Algebra
