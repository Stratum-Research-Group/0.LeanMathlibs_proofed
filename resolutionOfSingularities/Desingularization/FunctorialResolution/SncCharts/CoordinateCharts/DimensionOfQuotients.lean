import Mathlib
namespace Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.DimensionOfQuotients
section

open IsLocalRing

theorem _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.ringKrullDim_quotient_sup_add_one_le {S : Type*} [CommRing S] (I : Ideal S) [I.IsPrime] (x : S) (hx : x ∉ I) :
    ringKrullDim (S ⧸ (I ⊔ Ideal.span {x})) + 1 ≤ ringKrullDim (S ⧸ I) := by
  have hx' : Ideal.Quotient.mk I x ∈ nonZeroDivisors (S ⧸ I) := by
    apply mem_nonZeroDivisors_of_ne_zero
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  have h := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hx'
  have hs : Ideal.span {Ideal.Quotient.mk I x} = Ideal.map (Ideal.Quotient.mk I) (Ideal.span {x}) := by
    rw [Ideal.map_span, Set.image_singleton]
  let e : (S ⧸ I) ⧸ Ideal.span {Ideal.Quotient.mk I x} ≃+* S ⧸ (I ⊔ Ideal.span {x}) :=
    (Ideal.quotEquivOfEq hs).trans (DoubleQuot.quotQuotEquivQuotSup I (Ideal.span {x}))
  rwa [ringKrullDim_eq_of_ringEquiv e] at h

theorem _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.ringKrullDim_quotient_add_card_le {S : Type*} [CommRing S] [IsDomain S] {ι : Type*} (x : S) (hx : x ≠ 0) (b : ι → S)
    (hP : ∀ E : Finset ι, (Ideal.span (insert x (b '' (E : Set ι)))).IsPrime)
    (hN : ∀ (E : Finset ι) (j : ι), j ∉ E → b j ∉ Ideal.span (insert x (b '' (E : Set ι)))) (E : Finset ι) :
    ringKrullDim (S ⧸ Ideal.span (insert x (b '' (E : Set ι)))) + ((E.card + 1 : ℕ) : WithBot ℕ∞) ≤
      ringKrullDim S := by
  classical
  induction E using Finset.induction_on with
  | empty =>
    have he : insert x (b '' ((∅ : Finset ι) : Set ι)) = {x} := by simp
    rw [he, Finset.card_empty, zero_add, Nat.cast_one]
    have h := _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.ringKrullDim_quotient_sup_add_one_le (⊥ : Ideal S) x (by simpa using hx)
    rw [bot_sup_eq] at h
    rwa [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot S)] at h
  | insert j E hj ih =>
    have := hP E
    have h := _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.ringKrullDim_quotient_sup_add_one_le _ (b j) (hN E j hj)
    have heq : Ideal.span (insert x (b '' ((insert j E : Finset ι) : Set ι))) =
        Ideal.span (insert x (b '' (E : Set ι))) ⊔ Ideal.span {b j} := by
      rw [Finset.coe_insert, Set.image_insert_eq, Set.insert_comm, Ideal.span_insert (b j), sup_comm]
    rw [heq, Finset.card_insert_of_notMem hj,
      show ((E.card + 1 + 1 : ℕ) : WithBot ℕ∞) = 1 + ((E.card + 1 : ℕ) : WithBot ℕ∞) by
        rw [Nat.cast_succ (E.card + 1), add_comm], ← add_assoc]
    exact (add_le_add h (le_refl _)).trans ih

theorem _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.exists_regular_system_extending {S : Type*} [CommRing S] [IsLocalRing S] [IsNoetherianRing S] [IsDomain S] {ι : Type*} [Fintype ι]
    (x : S) (hx0 : x ≠ 0) (hxm : x ∈ IsLocalRing.maximalIdeal S) (b : ι → S)
    (hbm : ∀ j, b j ∈ IsLocalRing.maximalIdeal S)
    (hP : ∀ E : Finset ι, (Ideal.span (insert x (b '' (E : Set ι)))).IsPrime)
    (hN : ∀ (E : Finset ι) (j : ι), j ∉ E → b j ∉ Ideal.span (insert x (b '' (E : Set ι))))
    (d : ℕ) (w' : Fin d → S ⧸ Ideal.span (insert x (Set.range b)))
    (hw' : Ideal.span (Set.range w') = Ideal.map (Ideal.Quotient.mk (Ideal.span (insert x (Set.range b))))
      (IsLocalRing.maximalIdeal S))
    (hd : ringKrullDim (S ⧸ Ideal.span (insert x (Set.range b))) = d) :
    ∃ (p : ℕ) (w : Fin p → S) (e : Option ι → Fin p), Function.Injective e ∧
      Ideal.span (Set.range w) = IsLocalRing.maximalIdeal S ∧ ringKrullDim S = p ∧
      w (e none) = x ∧ ∀ j, w (e (some j)) = b j := by
  classical
  generalize hI : Ideal.span (insert x (Set.range b)) = I at w' hw' hd
  let g : Fin d → S := fun l => Function.surjInv Ideal.Quotient.mk_surjective (w' l)
  have hg : ∀ l, Ideal.Quotient.mk I (g l) = w' l := fun l => Function.surjInv_eq _ _
  let v : Option ι ⊕ Fin d → S := Sum.elim (fun o => Option.elim o x b) g
  let eq := Fintype.equivFin (Option ι ⊕ Fin d)
  let w : Fin (Fintype.card (Option ι ⊕ Fin d)) → S := v ∘ eq.symm
  have hvw : ∀ t, v t ∈ Set.range w := fun t => ⟨eq t, by simp [w]⟩
  have hIm : I ≤ maximalIdeal S := by
    rw [← hI, Ideal.span_le]
    rintro _ (rfl | ⟨j, rfl⟩)
    · exact hxm
    · exact hbm j
  have hcomap : ∀ K : Ideal S, Ideal.comap (Ideal.Quotient.mk I) (Ideal.map (Ideal.Quotient.mk I) K) = K ⊔ I := by
    intro K
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker]
  have hgm : ∀ l, g l ∈ maximalIdeal S := by
    intro l
    have h1 : Ideal.Quotient.mk I (g l) ∈ Ideal.map (Ideal.Quotient.mk I) (maximalIdeal S) := by
      rw [hg, ← hw']; exact Ideal.subset_span ⟨l, rfl⟩
    have h2 : g l ∈ Ideal.comap (Ideal.Quotient.mk I) (Ideal.map (Ideal.Quotient.mk I) (maximalIdeal S)) := h1
    rw [hcomap, sup_eq_left.2 hIm] at h2
    exact h2
  have hspan : Ideal.span (Set.range w) = maximalIdeal S := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨t, rfl⟩
      rcases h : eq.symm t with (_ | j) | l
      · simp [w, h, v, hxm]
      · simp [w, h, v, hbm j]
      · simp [w, h, v, hgm l]
    · intro y hy
      have hIw : I ≤ Ideal.span (Set.range w) := by
        rw [← hI, Ideal.span_le]
        rintro _ (rfl | ⟨j, rfl⟩)
        · exact Ideal.subset_span (hvw (Sum.inl none))
        · exact Ideal.subset_span (hvw (Sum.inl (some j)))
      have hgw : Ideal.span (Set.range g) ≤ Ideal.span (Set.range w) := by
        rw [Ideal.span_le]
        rintro _ ⟨l, rfl⟩
        exact Ideal.subset_span (hvw (Sum.inr l))
      have h1 : Ideal.Quotient.mk I y ∈ Ideal.map (Ideal.Quotient.mk I) (Ideal.span (Set.range g)) := by
        rw [Ideal.map_span, ← Set.range_comp]
        have : (Ideal.Quotient.mk I ∘ g) = w' := funext hg
        rw [this, hw']
        exact Ideal.mem_map_of_mem _ hy
      have h2 : y ∈ Ideal.comap (Ideal.Quotient.mk I) (Ideal.map (Ideal.Quotient.mk I) (Ideal.span (Set.range g))) := h1
      rw [hcomap] at h2
      exact sup_le hgw hIw h2
  refine ⟨Fintype.card (Option ι ⊕ Fin d), w, fun o => eq (Sum.inl o),
    eq.injective.comp Sum.inl_injective, hspan, ?_, by simp [w, v], fun j => by simp [w, v]⟩
  have hcard : Fintype.card (Option ι ⊕ Fin d) = Fintype.card ι + 1 + d := by
    simp [Fintype.card_sum, Fintype.card_option]
  apply le_antisymm
  · have h0 := ringKrullDim_le_spanFinrank_maximalIdeal S
    rw [← hspan] at h0
    have h1 : (Ideal.span (Set.range w)).spanFinrank ≤ (Set.range w).ncard :=
      Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range w)
    have h2 : (Set.range w).ncard ≤ Fintype.card (Option ι ⊕ Fin d) := by
      rw [← Set.image_univ]
      refine (Set.ncard_image_le Set.finite_univ).trans ?_
      simp
    exact h0.trans (by exact_mod_cast h1.trans h2)
  · have h := _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.ringKrullDim_quotient_add_card_le x hx0 b hP hN Finset.univ
    rw [Finset.coe_univ, Set.image_univ, hI, hd, Finset.card_univ] at h
    rw [hcard]
    refine le_trans (le_of_eq ?_) h
    push_cast
    rw [add_comm]

end

end Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.DimensionOfQuotients
