import LargeCharacteristic.Foundations.Cohen

noncomputable section

open IsLocalRing
open scoped Pointwise

namespace LargeCharacteristic

universe u

def weightedMonomialIdealOfParams {O σ : Type*} [CommRing O] [Fintype σ] (t : σ → O) (a : σ → ℕ)
    (Q : Finset σ) (j : ℤ) : Ideal O :=
  Ideal.span {x | ∃ b : σ → ℕ, (∀ k ∉ Q, b k = 0) ∧ j ≤ ((∑ k, b k * a k : ℕ) : ℤ) ∧
    x = ∏ k, t k ^ b k}

section Basic

variable {O σ : Type*} [CommRing O] [Fintype σ] (t : σ → O) (a : σ → ℕ)

theorem weightedMonomialIdeal_eq_top {Q : Finset σ} {j : ℤ} (hj : j ≤ 0) :
    weightedMonomialIdealOfParams t a Q j = ⊤ := by
  refine (Ideal.eq_top_iff_one _).2 (Ideal.subset_span ⟨fun _ => 0, fun _ _ => rfl, ?_, ?_⟩)
  · simpa using hj
  · simp

theorem weightedMonomialIdeal_anti {Q : Finset σ} {j j' : ℤ} (h : j ≤ j') :
    weightedMonomialIdealOfParams t a Q j' ≤ weightedMonomialIdealOfParams t a Q j :=
  Ideal.span_mono fun _ ⟨b, hb, hw, hx⟩ => ⟨b, hb, h.trans hw, hx⟩

theorem weightedMonomialIdeal_mono {Q Q' : Finset σ} (h : Q ⊆ Q') (j : ℤ) :
    weightedMonomialIdealOfParams t a Q j ≤ weightedMonomialIdealOfParams t a Q' j :=
  Ideal.span_mono fun _ ⟨b, hb, hw, hx⟩ => ⟨b, fun k hk => hb k fun hkQ => hk (h hkQ), hw, hx⟩

private theorem wmi_prod_succ [DecidableEq σ] (b : σ → ℕ) (k : σ) :
    ∏ k', t k' ^ (b k' + if k' = k then 1 else 0) = t k * ∏ k', t k' ^ b k' := by
  simp only [pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero, Finset.prod_ite_eq',
    Finset.mem_univ, if_true]
  ring

private theorem wmi_weight_succ [DecidableEq σ] (b : σ → ℕ) (k : σ) :
    ∑ k', (b k' + if k' = k then 1 else 0) * a k' = ∑ k', b k' * a k' + a k := by
  simp [add_mul, Finset.sum_add_distrib, ite_mul]

theorem weightedMonomialIdeal_mul_mem [DecidableEq σ] {Q : Finset σ} {k : σ} (hk : k ∈ Q) {j : ℤ}
    {x : O} (hx : x ∈ weightedMonomialIdealOfParams t a Q j) :
    t k * x ∈ weightedMonomialIdealOfParams t a Q (j + a k) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨b, hb, hw, rfl⟩ := hy
    refine Ideal.subset_span ⟨fun k' => b k' + if k' = k then 1 else 0, fun k' hk' => ?_, ?_,
      (wmi_prod_succ t b k).symm⟩
    · have hne : k' ≠ k := fun h => hk' (h ▸ hk)
      simp [hb k' hk', hne]
    · rw [wmi_weight_succ]
      push_cast at hw ⊢
      linarith
  | zero => simp
  | add y z _ _ hy hz => rw [mul_add]; exact Ideal.add_mem _ hy hz
  | smul r y _ hy => rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ r hy

theorem weightedMonomialIdeal_span_mul_mem [DecidableEq σ] {Q : Finset σ} (hQ : ∀ k ∈ Q, 0 < a k)
    {j : ℤ} {x y : O} (hx : x ∈ Ideal.span (t '' (Q : Set σ)))
    (hy : y ∈ weightedMonomialIdealOfParams t a Q j) : x * y ∈ weightedMonomialIdealOfParams t a Q (j + 1) := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨k, hk, rfl⟩ := hz
    have h1 := hQ k hk
    exact weightedMonomialIdeal_anti t a (by omega) (weightedMonomialIdeal_mul_mem t a hk hy)
  | zero => simp
  | add u v _ _ hu hv => rw [add_mul]; exact Ideal.add_mem _ hu hv
  | smul r u _ hu => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ r hu

theorem weightedMonomialIdeal_map {O' : Type*} [CommRing O'] (f : O →+* O') (Q : Finset σ) (j : ℤ) :
    (weightedMonomialIdealOfParams t a Q j).map f = weightedMonomialIdealOfParams (f ∘ t) a Q j := by
  rw [weightedMonomialIdealOfParams, weightedMonomialIdealOfParams, Ideal.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨y, ⟨b, hb, hw, rfl⟩, rfl⟩
    exact ⟨b, hb, hw, by simp [map_prod, map_pow]⟩
  · rintro ⟨b, hb, hw, rfl⟩
    exact ⟨_, ⟨b, hb, hw, rfl⟩, by simp [map_prod, map_pow]⟩

theorem weightedMonomialIdeal_le_erase [DecidableEq σ] {s : σ} (hs : t s = 0) (Q : Finset σ)
    (j : ℤ) : weightedMonomialIdealOfParams t a Q j ≤ weightedMonomialIdealOfParams t a (Q.erase s) j := by
  refine Ideal.span_le.2 ?_
  rintro x ⟨b, hb, hw, rfl⟩
  by_cases hbs : b s = 0
  · refine Ideal.subset_span ⟨b, fun k hk => ?_, hw, rfl⟩
    by_cases hks : k = s
    · rw [hks]; exact hbs
    · exact hb k fun hkQ => hk (Finset.mem_erase.2 ⟨hks, hkQ⟩)
  · rw [Finset.prod_eq_zero (Finset.mem_univ s) (by rw [hs, zero_pow hbs])]
    exact Ideal.zero_mem _

theorem weightedMonomialIdeal_le_sup [DecidableEq σ] {Q : Finset σ} {s : σ} (hs : s ∈ Q) (j : ℤ) :
    weightedMonomialIdealOfParams t a Q j ≤
      Ideal.span {t s} * weightedMonomialIdealOfParams t a Q (j - a s) ⊔
        weightedMonomialIdealOfParams t a (Q.erase s) j := by
  refine Ideal.span_le.2 ?_
  rintro x ⟨b, hb, hw, rfl⟩
  by_cases hbs : b s = 0
  · refine Ideal.mem_sup_right (Ideal.subset_span ⟨b, fun k hk => ?_, hw, rfl⟩)
    by_cases hks : k = s
    · rw [hks]; exact hbs
    · exact hb k fun hkQ => hk (Finset.mem_erase.2 ⟨hks, hkQ⟩)
  · set b' : σ → ℕ := Function.update b s (b s - 1) with hb'
    have hbb : ∀ k, b k = b' k + if k = s then 1 else 0 := by
      intro k
      by_cases hks : k = s
      · subst hks; simp [hb']; omega
      · simp [hb', hks]
    have hprod : ∏ k, t k ^ b k = t s * ∏ k, t k ^ b' k := by
      rw [← wmi_prod_succ t b' s]
      exact Finset.prod_congr rfl fun k _ => by rw [← hbb k]
    have hwt : ∑ k, b k * a k = ∑ k, b' k * a k + a s := by
      rw [← wmi_weight_succ a b' s]
      exact Finset.sum_congr rfl fun k _ => by rw [← hbb k]
    refine Ideal.mem_sup_left ?_
    rw [hprod]
    refine Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _)
      (Ideal.subset_span ⟨b', fun k hk => ?_, ?_, rfl⟩)
    · have hks : k ≠ s := fun h => hk (h ▸ hs)
      simp [hb', hks, hb k hk]
    · rw [hwt] at hw
      push_cast at hw ⊢
      linarith

theorem weightedMonomialIdeal_empty {j : ℤ} (hj : 0 < j) : weightedMonomialIdealOfParams t a ∅ j = ⊥ := by
  rw [weightedMonomialIdealOfParams, Ideal.span_eq_bot]
  rintro x ⟨b, hb, hw, rfl⟩
  have hb0 : ∀ k, b k = 0 := fun k => hb k (Finset.notMem_empty k)
  have h0 : (∑ k, b k * a k) = 0 := by simp [hb0]
  rw [h0] at hw
  push_cast at hw
  omega

end Basic

section Regular

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

private theorem wmi_span_eq {O : Type*} [CommRing O] (t : σ → O) (W : Finset σ)
    (hW : ∀ z ∈ W, t z = 0) :
    Ideal.span (Set.range t) = Ideal.span (t '' ((Wᶜ : Finset σ) : Set σ)) := by
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_mono (Set.image_subset_range _ _))
  rintro _ ⟨k, rfl⟩
  by_cases hk : k ∈ W
  · rw [hW k hk]; exact Ideal.zero_mem _
  · exact Ideal.subset_span ⟨k, by simpa using hk, rfl⟩

private theorem wmi_spanFinrank_le {O : Type*} [CommRing O] [IsLocalRing O] (t : σ → O)
    (ht : Ideal.span (Set.range t) = maximalIdeal O) (W : Finset σ) (hW : ∀ z ∈ W, t z = 0) :
    (maximalIdeal O).spanFinrank ≤ (Wᶜ).card := by
  classical
  rw [← ht, wmi_span_eq t W hW]
  refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)).trans ?_
  rw [← Finset.coe_image, Set.ncard_coe_finset]
  exact Finset.card_image_le

private theorem wmi_withBot (n : ℕ) (d : WithBot ℕ∞)
    (h : (((n + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ d + 1) : (((n : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ d := by
  induction d using WithBot.recBotCoe with
  | bot => simp at h
  | coe d =>
    induction d using ENat.recTopCoe with
    | top => exact WithBot.coe_le_coe.2 le_top
    | coe d =>
      have h' : n + 1 ≤ d + 1 := by exact_mod_cast h
      exact_mod_cast (by omega : n ≤ d)

private theorem wmi_isDomain {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    (t : σ → O) (ht : Ideal.span (Set.range t) = maximalIdeal O) (Z : Finset σ)
    (hZ : ∀ z ∈ Z, t z = 0) (hdim : (((Zᶜ).card : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim O) :
    IsDomain O := by
  have h1 : (((maximalIdeal O).spanFinrank : ℕ∞) : WithBot ℕ∞) ≤ (((Zᶜ).card : ℕ∞) : WithBot ℕ∞) := by
    exact_mod_cast wmi_spanFinrank_le t ht Z hZ
  have : IsRegularLocalRing O :=
    IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ (by exact_mod_cast h1.trans hdim)
  exact IsRegularLocalRing.isDomain O

private theorem wmi_ne_zero {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    (t : σ → O) (ht : Ideal.span (Set.range t) = maximalIdeal O) (Z : Finset σ)
    (hZ : ∀ z ∈ Z, t z = 0) (hdim : (((Zᶜ).card : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim O) {s : σ}
    (hs : s ∉ Z) : t s ≠ 0 := by
  intro h0
  have h1 := wmi_spanFinrank_le t ht (insert s Z) (by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    exacts [h0, hZ z hz])
  have h2 := ringKrullDim_le_spanFinrank_maximalIdeal (R := O)
  have h3 : (((Zᶜ).card : ℕ∞) : WithBot ℕ∞) ≤ (((maximalIdeal O).spanFinrank : ℕ∞) : WithBot ℕ∞) :=
    hdim.trans (by exact_mod_cast h2)
  have h4 : (Zᶜ).card ≤ (maximalIdeal O).spanFinrank := by exact_mod_cast h3
  have h5 := Finset.card_le_univ (insert s Z)
  have h6 := Finset.card_insert_of_notMem hs
  simp only [Finset.card_compl] at h1 h4
  omega

end Regular

section Induction

variable {σ : Type*} [Fintype σ] [DecidableEq σ] (a : σ → ℕ)

private theorem wmi_quot_isLocalRing {O : Type*} [CommRing O] [IsLocalRing O] (t : σ → O)
    (ht : Ideal.span (Set.range t) = maximalIdeal O) (s : σ) :
    IsLocalRing (O ⧸ Ideal.span {t s}) := by
  have hsm : t s ∈ maximalIdeal O := ht ▸ Ideal.subset_span ⟨s, rfl⟩
  have hne : Ideal.span {t s} ≠ ⊤ := by
    intro h
    apply (maximalIdeal.isMaximal O).ne_top
    rw [eq_top_iff, ← h]
    exact (Ideal.span_singleton_le_iff_mem _).2 hsm
  have : Nontrivial (O ⧸ Ideal.span {t s}) := Ideal.Quotient.nontrivial_iff.2 hne
  exact .of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

private theorem wmi_quot {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    (t : σ → O) (ht : Ideal.span (Set.range t) = maximalIdeal O) (Z : Finset σ)
    (hZ : ∀ z ∈ Z, t z = 0) (hdim : (((Zᶜ).card : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim O) {s : σ}
    (hs : s ∉ Z) [IsLocalRing (O ⧸ Ideal.span {t s})] :
    Ideal.span (Set.range (Ideal.Quotient.mk (Ideal.span {t s}) ∘ t)) =
        maximalIdeal (O ⧸ Ideal.span {t s}) ∧
      (∀ z ∈ insert s Z, (Ideal.Quotient.mk (Ideal.span {t s}) ∘ t) z = 0) ∧
      ((((insert s Z)ᶜ).card : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim (O ⧸ Ideal.span {t s}) := by
  have hsm : t s ∈ maximalIdeal O := ht ▸ Ideal.subset_span ⟨s, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective, ← ht,
      Ideal.map_span, ← Set.range_comp]
  · intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    · simp [hZ z hz]
  · have h1 := ringKrullDim_le_ringKrullDim_quotSMulTop_succ hsm
    have hsm' : t s • (⊤ : Ideal O) = Ideal.span {t s} := by
      rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top]
    rw [hsm'] at h1
    have hc : (Zᶜ).card = ((insert s Z)ᶜ).card + 1 := by
      have h5 := Finset.card_le_univ (insert s Z)
      have h6 := Finset.card_insert_of_notMem hs
      simp only [Finset.card_compl]
      omega
    rw [hc] at hdim
    exact wmi_withBot _ _ (hdim.trans h1)

private theorem wmi_colon {O : Type*} [CommRing O] (t : σ → O) {Q : Finset σ} {s : σ}
    (hs : s ∈ Q)
    (hnzd : ∀ (j : ℤ) (x : O), t s * x ∈ weightedMonomialIdealOfParams t a (Q.erase s) j →
      x ∈ weightedMonomialIdealOfParams t a (Q.erase s) j)
    {j : ℤ} {y : O} (hy : t s * y ∈ weightedMonomialIdealOfParams t a Q j) :
    y ∈ weightedMonomialIdealOfParams t a Q (j - a s) := by
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 (weightedMonomialIdeal_le_sup t a hs j hy)
  obtain ⟨z, hz, rfl⟩ := Ideal.mem_span_singleton_mul.1 hu
  have h1 : t s * (y - z) ∈ weightedMonomialIdealOfParams t a (Q.erase s) j := by
    have : t s * (y - z) = v := by rw [mul_sub, ← huv]; ring
    rw [this]; exact hv
  have h2 := hnzd j _ h1
  have h3 : y - z ∈ weightedMonomialIdealOfParams t a Q (j - a s) :=
    weightedMonomialIdeal_anti t a (by omega)
      (weightedMonomialIdeal_mono t a (Finset.erase_subset s Q) j h2)
  have : y = (y - z) + z := by ring
  rw [this]; exact Ideal.add_mem _ h3 hz

private theorem wmi_nzd (n : ℕ) : ∀ (O : Type u) [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    (t : σ → O), Ideal.span (Set.range t) = maximalIdeal O → ∀ Z : Finset σ, (∀ z ∈ Z, t z = 0) →
    (((Zᶜ).card : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim O → ∀ Q : Finset σ, Q.card = n →
    Disjoint Q Z → (∀ k ∈ Q, 0 < a k) → ∀ s, s ∉ Q → s ∉ Z → ∀ (j : ℤ) (x : O),
    t s * x ∈ weightedMonomialIdealOfParams t a Q j → x ∈ weightedMonomialIdealOfParams t a Q j := by
  induction n with
  | zero =>
    intro O _ _ _ t ht Z hZ hdim Q hQ _ _ s _ hsZ j x hx
    rw [Finset.card_eq_zero] at hQ
    subst hQ
    by_cases hj : j ≤ 0
    · rw [weightedMonomialIdeal_eq_top t a hj]; exact Submodule.mem_top
    · rw [weightedMonomialIdeal_empty t a (by omega)] at hx ⊢
      have := wmi_isDomain t ht Z hZ hdim
      have h0 := wmi_ne_zero t ht Z hZ hdim hsZ
      rw [Ideal.mem_bot] at hx ⊢
      exact (mul_eq_zero.1 hx).resolve_left h0
  | succ n ih =>
    intro O _ _ _ t ht Z hZ hdim Q hQ hQZ hQa s hsQ hsZ
    obtain ⟨s', hs'⟩ : Q.Nonempty := Finset.card_pos.1 (by omega)
    have hs'Z : s' ∉ Z := Finset.disjoint_left.1 hQZ hs'
    have hss' : s ≠ s' := fun h => hsQ (h ▸ hs')
    have hcard : (Q.erase s').card = n := by rw [Finset.card_erase_of_mem hs', hQ]; omega
    have hQZ' : Disjoint (Q.erase s') Z :=
      Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hQZ
    have hQa' : ∀ k ∈ Q.erase s', 0 < a k := fun k hk => hQa k (Finset.mem_of_mem_erase hk)
    have hnzd' := ih O t ht Z hZ hdim (Q.erase s') hcard hQZ' hQa' s' (Finset.notMem_erase s' Q) hs'Z
    have := wmi_quot_isLocalRing t ht s'
    obtain ⟨ht', hZ', hdim'⟩ := wmi_quot t ht Z hZ hdim hs'Z
    have hQZ'' : Disjoint (Q.erase s') (insert s' Z) := by
      rw [Finset.disjoint_insert_right]; exact ⟨Finset.notMem_erase s' Q, hQZ'⟩
    have hsZ' : s ∉ insert s' Z := by
      simp only [Finset.mem_insert, not_or]; exact ⟨hss', hsZ⟩
    have hquot := ih (O ⧸ Ideal.span {t s'}) (Ideal.Quotient.mk _ ∘ t) ht' (insert s' Z) hZ' hdim'
      (Q.erase s') hcard hQZ'' hQa' s (fun h => hsQ (Finset.mem_of_mem_erase h)) hsZ'
    have hts' : Ideal.Quotient.mk (Ideal.span {t s'}) (t s') = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    suffices H : ∀ N : ℕ, ∀ j : ℤ, j ≤ N → ∀ x : O, t s * x ∈ weightedMonomialIdealOfParams t a Q j →
        x ∈ weightedMonomialIdealOfParams t a Q j from
      fun j x hx => H j.toNat j (by omega) x hx
    intro N
    induction N with
    | zero =>
      intro j hj x _
      rw [weightedMonomialIdeal_eq_top t a (by omega)]; exact Submodule.mem_top
    | succ N ihN =>
      intro j hj x hx
      have hx1 : Ideal.Quotient.mk (Ideal.span {t s'}) (t s * x) ∈
          weightedMonomialIdealOfParams (Ideal.Quotient.mk (Ideal.span {t s'}) ∘ t) a (Q.erase s') j := by
        refine weightedMonomialIdeal_le_erase _ a hts' Q j ?_
        rw [← weightedMonomialIdeal_map t a (Ideal.Quotient.mk (Ideal.span {t s'}))]
        exact Ideal.mem_map_of_mem _ hx
      rw [map_mul] at hx1
      have hx2 := hquot j _ hx1
      rw [← weightedMonomialIdeal_map t a (Ideal.Quotient.mk (Ideal.span {t s'})),
        Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hx2
      obtain ⟨z, hz, hzx⟩ := hx2
      obtain ⟨x1, hx1'⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 hzx.symm)
      have hzQ : z ∈ weightedMonomialIdealOfParams t a Q j :=
        weightedMonomialIdeal_mono t a (Finset.erase_subset _ _) j hz
      have h3 : t s' * (t s * x1) ∈ weightedMonomialIdealOfParams t a Q j := by
        have : t s' * (t s * x1) = t s * x - t s * z := by rw [← mul_sub, ← hx1']; ring
        rw [this]; exact Ideal.sub_mem _ hx (Ideal.mul_mem_left _ _ hzQ)
      have h4 := wmi_colon a t hs' hnzd' h3
      have h5 := ihN (j - a s') (by have := hQa s' hs'; omega) x1 h4
      have h6 := weightedMonomialIdeal_mul_mem t a hs' h5
      rw [sub_add_cancel] at h6
      have : x = z + t s' * x1 := by rw [mul_comm, hx1']; ring
      rw [this]; exact Ideal.add_mem _ hzQ h6

private theorem wmi_eval_split {O : Type*} [CommRing O] (t : σ → O) (s : σ) (F : MvPolynomial σ O) :
    MvPolynomial.eval t F = t s * MvPolynomial.eval t (MvPolynomial.divMonomial F (Finsupp.single s 1)) +
      MvPolynomial.eval t (MvPolynomial.modMonomial F (Finsupp.single s 1)) := by
  conv_lhs => rw [← MvPolynomial.divMonomial_add_modMonomial F (Finsupp.single s 1)]
  simp [MvPolynomial.eval_monomial]

private theorem wmi_weight_single (s : σ) (b : σ →₀ ℕ) :
    ∑ k, (Finsupp.single s 1 + b : σ →₀ ℕ) k * a k = a s + ∑ k, b k * a k := by
  simp [add_mul, Finset.sum_add_distrib, Finsupp.single_apply, ite_mul]

end Induction

section Main

variable {σ : Type*} [Fintype σ] [DecidableEq σ] (a : σ → ℕ)

private theorem wmi_kl (n : ℕ) : ∀ (O : Type u) [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    (t : σ → O), Ideal.span (Set.range t) = maximalIdeal O → ∀ Z : Finset σ, (∀ z ∈ Z, t z = 0) →
    (((Zᶜ).card : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim O → ∀ P : Finset σ, P.card = n →
    Disjoint P Z → (∀ k ∈ P, 0 < a k) → ∀ (i : ℕ) (F : MvPolynomial σ O),
    (∀ b ∈ F.support, (∀ k ∉ P, b k = 0) ∧ ∑ k, b k * a k = i) →
    MvPolynomial.eval t F ∈ weightedMonomialIdealOfParams t a P ((i : ℤ) + 1) →
    ∀ b, F.coeff b ∈ Ideal.span (t '' (P : Set σ)) := by
  induction n with
  | zero =>
    intro O _ _ _ t ht Z hZ hdim P hP _ _ i F hF hev b
    rw [Finset.card_eq_zero] at hP
    subst hP
    rw [weightedMonomialIdeal_empty t a (by omega), Ideal.mem_bot] at hev
    have hsupp : F.support ⊆ {0} := by
      intro c hc
      rw [Finset.mem_singleton]
      ext k
      exact (hF c hc).1 k (Finset.notMem_empty k)
    have h0 : F.coeff 0 = 0 := by
      rw [MvPolynomial.eval_eq', Finset.sum_subset hsupp (fun c _ hc => by
        rw [MvPolynomial.notMem_support_iff.1 hc, zero_mul])] at hev
      simp at hev
      exact hev
    by_cases hb : b = 0
    · rw [hb, h0]; exact Ideal.zero_mem _
    · rw [MvPolynomial.notMem_support_iff.1 (fun h => hb (Finset.mem_singleton.1 (hsupp h)))]
      exact Ideal.zero_mem _
  | succ n ih =>
    intro O _ _ _ t ht Z hZ hdim P hP hPZ hPa
    obtain ⟨s, hs⟩ : P.Nonempty := Finset.card_pos.1 (by omega)
    have hsZ : s ∉ Z := Finset.disjoint_left.1 hPZ hs
    have hcard : (P.erase s).card = n := by rw [Finset.card_erase_of_mem hs, hP]; omega
    have hPZ' : Disjoint (P.erase s) Z :=
      Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hPZ
    have hPa' : ∀ k ∈ P.erase s, 0 < a k := fun k hk => hPa k (Finset.mem_of_mem_erase hk)
    have hnzd := wmi_nzd a n O t ht Z hZ hdim (P.erase s) hcard hPZ' hPa' s
      (Finset.notMem_erase s P) hsZ
    have := wmi_quot_isLocalRing t ht s
    obtain ⟨ht', hZ', hdim'⟩ := wmi_quot t ht Z hZ hdim hsZ
    have hPZ'' : Disjoint (P.erase s) (insert s Z) := by
      rw [Finset.disjoint_insert_right]; exact ⟨Finset.notMem_erase s P, hPZ'⟩
    have hquot := ih (O ⧸ Ideal.span {t s}) (Ideal.Quotient.mk _ ∘ t) ht' (insert s Z) hZ' hdim'
      (P.erase s) hcard hPZ'' hPa'
    have hspan : Ideal.span (t '' ((P.erase s : Finset σ) : Set σ)) ⊔ Ideal.span {t s} ≤
        Ideal.span (t '' (P : Set σ)) :=
      sup_le (Ideal.span_mono (Set.image_mono (Finset.coe_subset.2 (Finset.erase_subset s P))))
        ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.subset_span ⟨s, hs, rfl⟩))
    have hts : Ideal.Quotient.mk (Ideal.span {t s}) (t s) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ihi =>
      intro F hF hev
      have hsplit := wmi_eval_split t s F
      have hc0 : ∀ c, ¬ Finsupp.single s 1 ≤ c →
          (MvPolynomial.modMonomial F (Finsupp.single s 1)).coeff c = F.coeff c :=
        fun c h => MvPolynomial.coeff_modMonomial_of_not_le F h
      have hc0' : ∀ c, Finsupp.single s 1 ≤ c →
          (MvPolynomial.modMonomial F (Finsupp.single s 1)).coeff c = 0 :=
        fun c h => MvPolynomial.coeff_modMonomial_of_le F h
      have hcG : ∀ c, (MvPolynomial.divMonomial F (Finsupp.single s 1)).coeff c =
          F.coeff (Finsupp.single s 1 + c) := fun c => MvPolynomial.coeff_divMonomial _ F c
      generalize MvPolynomial.modMonomial F (Finsupp.single s 1) = F0 at hsplit hc0 hc0'
      generalize MvPolynomial.divMonomial F (Finsupp.single s 1) = G at hsplit hcG
      have hF0supp : ∀ c ∈ F0.support, (∀ k ∉ P.erase s, c k = 0) ∧ ∑ k, c k * a k = i := by
        intro c hc
        have hc' := MvPolynomial.mem_support_iff.1 hc
        have hle : ¬ Finsupp.single s 1 ≤ c := fun h => hc' (hc0' c h)
        have hcs : c s = 0 := by rw [Finsupp.single_le_iff] at hle; omega
        have hcF : c ∈ F.support := by
          rw [MvPolynomial.mem_support_iff, ← hc0 c hle]; exact hc'
        refine ⟨fun k hk => ?_, (hF c hcF).2⟩
        by_cases hks : k = s
        · rw [hks]; exact hcs
        · exact (hF c hcF).1 k fun hkP => hk (Finset.mem_erase.2 ⟨hks, hkP⟩)
      have e1 : MvPolynomial.eval (Ideal.Quotient.mk (Ideal.span {t s}) ∘ t)
          (MvPolynomial.map (Ideal.Quotient.mk (Ideal.span {t s})) F0) =
          Ideal.Quotient.mk (Ideal.span {t s}) (MvPolynomial.eval t F) := by
        rw [MvPolynomial.eval_map, hsplit, map_add, map_mul, hts, zero_mul, zero_add]
        show _ = Ideal.Quotient.mk _ (MvPolynomial.eval₂ (RingHom.id O) t F0)
        rw [MvPolynomial.eval₂_comp_left, RingHom.comp_id]
      have hev0 : MvPolynomial.eval (Ideal.Quotient.mk (Ideal.span {t s}) ∘ t)
          (MvPolynomial.map (Ideal.Quotient.mk (Ideal.span {t s})) F0) ∈
          weightedMonomialIdealOfParams (Ideal.Quotient.mk (Ideal.span {t s}) ∘ t) a (P.erase s)
            ((i : ℤ) + 1) := by
        rw [e1]
        refine weightedMonomialIdeal_le_erase _ a hts P _ ?_
        rw [← weightedMonomialIdeal_map t a (Ideal.Quotient.mk (Ideal.span {t s}))]
        exact Ideal.mem_map_of_mem _ hev
      have hmapsupp : ∀ c ∈ (MvPolynomial.map (Ideal.Quotient.mk (Ideal.span {t s})) F0).support,
          (∀ k ∉ P.erase s, c k = 0) ∧ ∑ k, c k * a k = i := by
        intro c hc
        refine hF0supp c (MvPolynomial.mem_support_iff.2 fun h0 => ?_)
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map, h0, map_zero] at hc
        exact hc rfl
      have hq := hquot i _ hmapsupp hev0
      have hF0coeff : ∀ c, F0.coeff c ∈ Ideal.span (t '' (P : Set σ)) := by
        intro c
        have h1 := hq c
        rw [MvPolynomial.coeff_map, Set.image_comp, ← Ideal.map_span,
          Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at h1
        obtain ⟨y, hy, hyc⟩ := h1
        obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 hyc.symm)
        refine hspan (Submodule.mem_sup.2 ⟨y, hy, w * t s,
          Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _), ?_⟩)
        rw [hw]; ring
      have hF0ev : MvPolynomial.eval t F0 ∈ weightedMonomialIdealOfParams t a P ((i : ℤ) + 1) := by
        rw [MvPolynomial.eval_eq']
        refine Ideal.sum_mem _ fun c hc => ?_
        obtain ⟨hc1, hc2⟩ := hF0supp c hc
        refine weightedMonomialIdeal_span_mul_mem t a hPa (hF0coeff c)
          (Ideal.subset_span ⟨c, fun k hk => hc1 k fun hk' => hk (Finset.mem_of_mem_erase hk'),
            (congrArg (fun m : ℕ => (m : ℤ)) hc2).symm.le, rfl⟩)
      have hGev : t s * MvPolynomial.eval t G ∈ weightedMonomialIdealOfParams t a P ((i : ℤ) + 1) := by
        have : t s * MvPolynomial.eval t G = MvPolynomial.eval t F - MvPolynomial.eval t F0 := by
          rw [hsplit]; ring
        rw [this]; exact Ideal.sub_mem _ hev hF0ev
      have hGc := wmi_colon a t hs hnzd hGev
      have hGcoeff : ∀ c, G.coeff c ∈ Ideal.span (t '' (P : Set σ)) := by
        intro c
        by_cases hlt : i < a s
        · have : G.coeff c = 0 := by
            rw [hcG, ← MvPolynomial.notMem_support_iff]
            intro hmem
            have h2 := (hF _ hmem).2
            rw [wmi_weight_single] at h2
            omega
          rw [this]; exact Ideal.zero_mem _
        · have hGsupp : ∀ c ∈ G.support, (∀ k ∉ P, c k = 0) ∧ ∑ k, c k * a k = i - a s := by
            intro c hc
            rw [MvPolynomial.mem_support_iff, hcG, ← MvPolynomial.mem_support_iff] at hc
            obtain ⟨h1, h2⟩ := hF _ hc
            rw [wmi_weight_single] at h2
            refine ⟨fun k hk => ?_, by omega⟩
            have := h1 k hk
            simp only [Finsupp.add_apply] at this
            omega
          have hGev' : MvPolynomial.eval t G ∈
              weightedMonomialIdealOfParams t a P (((i - a s : ℕ) : ℤ) + 1) := by
            have : (((i - a s : ℕ) : ℤ) + 1) = (i : ℤ) + 1 - a s := by
              push_cast [Nat.cast_sub (by omega : a s ≤ i)]; ring
            rw [this]; exact hGc
          exact ihi (i - a s) (by have := hPa s hs; omega) G hGsupp hGev' c
      intro b
      by_cases hb : Finsupp.single s 1 ≤ b
      · have : F.coeff b = G.coeff (b - Finsupp.single s 1) := by
          rw [hcG, add_tsub_cancel_of_le hb]
        rw [this]; exact hGcoeff _
      · rw [← hc0 b hb]; exact hF0coeff b

end Main

theorem weightedMonomialIdeal_coeff_mem_span {O : Type*} [CommRing O] [IsRegularLocalRing O]
    {σ : Type*} [Fintype σ] [DecidableEq σ] (t : σ → O)
    (ht : Ideal.span (Set.range t) = maximalIdeal O)
    (hdim : ringKrullDim O = ((Fintype.card σ : ℕ∞) : WithBot ℕ∞)) (a : σ → ℕ) (P : Finset σ)
    (hP : ∀ k ∈ P, 0 < a k) (F : MvPolynomial σ O) (i : ℕ)
    (hF : ∀ b ∈ F.support, (∀ k ∉ P, b k = 0) ∧ ∑ k, b k * a k = i)
    (hev : MvPolynomial.eval t F ∈ weightedMonomialIdealOfParams t a P ((i : ℤ) + 1)) :
    ∀ b, F.coeff b ∈ Ideal.span (t '' (P : Set σ)) :=
  wmi_kl a P.card O t ht ∅ (by simp) (by rw [hdim, Finset.compl_empty, Finset.card_univ]) P rfl
    (Finset.disjoint_empty_right _) hP i F hF hev

end LargeCharacteristic
