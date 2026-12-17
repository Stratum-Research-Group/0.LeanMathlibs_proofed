import Mathlib
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasis
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.ResiduePIndependence

open IsLocalRing

universe u

section
variable {p : ℕ} {R : Type u} [CommRing R]

theorem map_pMonomial {S : Type u} [CommRing S] (f : R →+* S) {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → R)
    (I : ι → Fin p) : f (pMonomial p t I) = pMonomial p (f ∘ t) I := by
  simp [pMonomial, map_prod, map_pow]

theorem sum_pMonomial_comp_equiv {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (e : ι ≃ ι')
    (t : ι' → R) (a : (ι → Fin p) → R) :
    ∑ I, pMonomial p (t ∘ e) I * a I ^ p = ∑ J, pMonomial p t J * a (fun i => J (e i)) ^ p := by
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl _)) _ _ (fun I => ?_)
  have h1 : pMonomial p (t ∘ e) I = pMonomial p t (e.arrowCongr (Equiv.refl _) I) := by
    unfold pMonomial
    rw [← e.prod_comp]
    simp [Equiv.arrowCongr_apply]
  rw [h1]
  congr 3
  funext i
  simp [Equiv.arrowCongr_apply]

theorem isPIndependent_comp_equiv {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (e : ι ≃ ι')
    {t : ι' → R} (ht : IsPIndependent p t) : IsPIndependent p (t ∘ e) := by
  intro a ha I
  rw [sum_pMonomial_comp_equiv] at ha
  have := ht _ ha (fun j => I (e.symm j))
  simpa using this

theorem exists_sub_sum_pMonomial_comp_equiv_mem {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (e : ι ≃ ι')
    {t : ι' → R} {J : Ideal R} (ht : ∀ f, ∃ b : (ι' → Fin p) → R, f - ∑ I, pMonomial p t I * b I ^ p ∈ J) :
    ∀ f, ∃ a : (ι → Fin p) → R, f - ∑ I, pMonomial p (t ∘ e) I * a I ^ p ∈ J := by
  intro f
  obtain ⟨b, hb⟩ := ht f
  refine ⟨fun I => b (fun j => I (e.symm j)), ?_⟩
  rw [sum_pMonomial_comp_equiv]
  simpa using hb

def optionCons {ι : Type} (x : R) (t : ι → R) : Option ι → R := fun o => Option.elim o x t

def optionConsExponent {ι : Type} (k : Fin p) (J : ι → Fin p) : Option ι → Fin p := fun o => Option.elim o k J

theorem sum_pMonomial_optionCons {ι : Type} [Fintype ι] [DecidableEq ι] (x : R) (t : ι → R)
    (a : (Option ι → Fin p) → R) :
    ∑ I, pMonomial p (optionCons x t) I * a I ^ p =
      ∑ k : Fin p, x ^ (k : ℕ) * ∑ J, pMonomial p t J * a (optionConsExponent k J) ^ p := by
  simp only [Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv Equiv.piOptionEquivProd _ _ (fun I => ?_)
  have hI : I = optionConsExponent (I none) (fun i => I (some i)) := by
    funext o; cases o <;> rfl
  simp only [Equiv.piOptionEquivProd_apply]
  conv_lhs => rw [hI]
  simp only [pMonomial, Fintype.prod_option, optionCons, optionConsExponent, Option.elim]
  ring

end

section
variable {p : ℕ} {R : Type u} [CommRing R] [IsDomain R]

theorem dvd_of_sum_pMonomial_optionCons_eq_zero {ι : Type} [Fintype ι] [DecidableEq ι] (x : R) (hx : x ≠ 0) (t : ι → R)
    (H : ∀ b : (ι → Fin p) → R, x ∣ ∑ J, pMonomial p t J * b J ^ p → ∀ J, x ∣ b J)
    (a : (Option ι → Fin p) → R) (ha : ∑ I, pMonomial p (optionCons x t) I * a I ^ p = 0) : ∀ I, x ∣ a I := by
  classical
  rw [sum_pMonomial_optionCons] at ha
  set c : Fin p → R := fun k => ∑ J, pMonomial p t J * a (optionConsExponent k J) ^ p with hc
  have key : ∀ n : ℕ, ∀ k : Fin p, (k : ℕ) = n → ∀ J, x ∣ a (optionConsExponent k J) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      intro k hk
      subst hk
      apply H
      have hlow : ∀ k' : Fin p, (k' : ℕ) < k → x ^ p ∣ c k' := by
        intro k' hk'
        refine Finset.dvd_sum (fun J _ => ?_)
        obtain ⟨r, hr⟩ := IH k' hk' k' rfl J
        rw [hr, mul_pow]
        exact Dvd.dvd.mul_left (dvd_mul_right _ _) _
      have hrest : x ^ ((k : ℕ) + 1) ∣ ∑ k' ∈ Finset.univ.erase k, x ^ (k' : ℕ) * c k' := by
        refine Finset.dvd_sum (fun k' hk' => ?_)
        have hne : k' ≠ k := Finset.ne_of_mem_erase hk'
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
        · obtain ⟨r, hr⟩ := hlow k' h
          rw [hr, ← mul_assoc, ← pow_add]
          exact Dvd.dvd.mul_right (pow_dvd_pow _ (by have := k.isLt; omega)) _
        · exact Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _
      have hsplit := Finset.add_sum_erase Finset.univ (fun k' : Fin p => x ^ (k' : ℕ) * c k')
        (Finset.mem_univ k)
      have hkk : x ^ ((k : ℕ) + 1) ∣ x ^ (k : ℕ) * c k := by
        have : x ^ (k : ℕ) * c k = -∑ k' ∈ Finset.univ.erase k, x ^ (k' : ℕ) * c k' := by
          rw [eq_neg_iff_add_eq_zero, hsplit]
          exact ha
        rw [this]
        exact (dvd_neg).mpr hrest
      rw [pow_succ] at hkk
      exact (mul_dvd_mul_iff_left (pow_ne_zero _ hx)).mp hkk
  intro I
  have hI : I = optionConsExponent (I none) (fun i => I (some i)) := by
    funext o; cases o <;> rfl
  rw [hI]
  exact key _ _ rfl _

theorem pow_dvd_of_sum_pMonomial_optionCons_eq_zero {ι : Type} [Fintype ι] [DecidableEq ι] (x : R) (hx : x ≠ 0) (t : ι → R)
    (H : ∀ b : (ι → Fin p) → R, x ∣ ∑ J, pMonomial p t J * b J ^ p → ∀ J, x ∣ b J) :
    ∀ n : ℕ, ∀ a : (Option ι → Fin p) → R, ∑ I, pMonomial p (optionCons x t) I * a I ^ p = 0 →
      ∀ I, x ^ n ∣ a I := by
  intro n
  induction n with
  | zero => intro a _ I; simp
  | succ n IH =>
    intro a ha I
    have hd := dvd_of_sum_pMonomial_optionCons_eq_zero x hx t H a ha
    choose b hb using hd
    have hsum : ∑ I, pMonomial p (optionCons x t) I * b I ^ p = 0 := by
      have : ∑ I, pMonomial p (optionCons x t) I * a I ^ p = x ^ p * ∑ I, pMonomial p (optionCons x t) I * b I ^ p := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun I _ => ?_)
        rw [hb I, mul_pow]
        ring
      rw [this] at ha
      exact (mul_eq_zero.mp ha).resolve_left (pow_ne_zero _ hx)
    rw [hb I, pow_succ']
    exact mul_dvd_mul_left x (IH b hsum I)

theorem isPIndependent_optionCons [IsNoetherianRing R] [IsLocalRing R] {ι : Type} [Fintype ι] [DecidableEq ι] (x : R)
    (hx : x ≠ 0) (hxm : x ∈ maximalIdeal R) (t : ι → R)
    (H : ∀ b : (ι → Fin p) → R, x ∣ ∑ J, pMonomial p t J * b J ^ p → ∀ J, x ∣ b J) :
    IsPIndependent p (optionCons x t) := by
  intro a ha I
  have hne : Ideal.span ({x} : Set R) ≠ ⊤ := by
    intro h
    have : Ideal.span ({x} : Set R) ≤ maximalIdeal R := by
      rw [Ideal.span_le, Set.singleton_subset_iff]; exact hxm
    rw [h, top_le_iff] at this
    exact (maximalIdeal.isMaximal R).ne_top this
  have hbot := Ideal.iInf_pow_eq_bot_of_isLocalRing (Ideal.span ({x} : Set R)) hne
  have hmem : a I ∈ ⨅ i : ℕ, Ideal.span ({x} : Set R) ^ i := by
    rw [Ideal.mem_iInf]
    intro n
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact pow_dvd_of_sum_pMonomial_optionCons_eq_zero x hx t H n a ha I
  rw [hbot] at hmem
  exact hmem

end

def IsResiduePIndependent (p : ℕ) {R : Type u} [CommRing R] [IsLocalRing R] {κ : Type} [Fintype κ] [DecidableEq κ]
    (W : κ → R) : Prop :=
  ∀ a : (κ → Fin p) → R, ∑ J, pMonomial p W J * a J ^ p ∈ maximalIdeal R → ∀ J, a J ∈ maximalIdeal R

def IsResiduePSpanning (p : ℕ) {R : Type u} [CommRing R] [IsLocalRing R] {κ : Type} [Fintype κ] [DecidableEq κ]
    (W : κ → R) : Prop :=
  ∀ f : R, ∃ a : (κ → Fin p) → R, f - ∑ J, pMonomial p W J * a J ^ p ∈ maximalIdeal R

section
variable {R : Type u} [CommRing R] [IsLocalRing R]

theorem maximalIdeal_quotient_span_singleton {x : R} (_hx : x ∈ maximalIdeal R) [IsLocalRing (R ⧸ Ideal.span ({x} : Set R))] :
    maximalIdeal (R ⧸ Ideal.span ({x} : Set R)) =
      (maximalIdeal R).map (Ideal.Quotient.mk (Ideal.span ({x} : Set R))) := by
  have hs := Ideal.Quotient.mk_surjective (I := Ideal.span ({x} : Set R))
  have hc : (maximalIdeal (R ⧸ Ideal.span ({x} : Set R))).comap (Ideal.Quotient.mk _) = maximalIdeal R := by
    have : ((maximalIdeal (R ⧸ Ideal.span ({x} : Set R))).comap (Ideal.Quotient.mk _)).IsMaximal :=
      Ideal.comap_isMaximal_of_surjective _ hs
    exact IsLocalRing.eq_maximalIdeal this
  rw [← hc, Ideal.map_comap_of_surjective _ hs]

theorem mk_mem_maximalIdeal_quotient_iff {x : R} (hx : x ∈ maximalIdeal R) [IsLocalRing (R ⧸ Ideal.span ({x} : Set R))]
    (y : R) : Ideal.Quotient.mk (Ideal.span ({x} : Set R)) y ∈ maximalIdeal (R ⧸ Ideal.span ({x} : Set R)) ↔
      y ∈ maximalIdeal R := by
  rw [maximalIdeal_quotient_span_singleton hx, Ideal.mem_quotient_iff_mem_sup, sup_eq_left.mpr]
  rw [Ideal.span_le, Set.singleton_subset_iff]; exact hx

theorem span_range_quotient_mk_tail_eq_maximalIdeal {d : ℕ} (u : Fin (d + 1) → R) (hspan : Ideal.span (Set.range u) = maximalIdeal R)
    [IsLocalRing (R ⧸ Ideal.span ({u 0} : Set R))] :
    Ideal.span (Set.range (Ideal.Quotient.mk (Ideal.span ({u 0} : Set R)) ∘ Fin.tail u)) =
      maximalIdeal (R ⧸ Ideal.span ({u 0} : Set R)) := by
  have hx : u 0 ∈ maximalIdeal R := hspan ▸ Ideal.subset_span ⟨0, rfl⟩
  have hr : Set.range u = insert (u 0) (Set.range (Fin.tail u)) := by
    conv_lhs => rw [← Fin.cons_self_tail u]
    rw [Fin.range_cons]
  rw [maximalIdeal_quotient_span_singleton hx, ← hspan, Ideal.map_span, Set.range_comp, hr, Set.image_insert_eq,
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton (u 0))),
    Ideal.span_insert_zero]

theorem isResiduePIndependent_quotient_mk_comp {p : ℕ} {x : R} (hx : x ∈ maximalIdeal R) [IsLocalRing (R ⧸ Ideal.span ({x} : Set R))]
    {κ : Type} [Fintype κ] [DecidableEq κ] {W : κ → R} (hW : IsResiduePIndependent p W) :
    IsResiduePIndependent p (Ideal.Quotient.mk (Ideal.span ({x} : Set R)) ∘ W) := by
  intro a ha J
  choose b hb using fun J => Ideal.Quotient.mk_surjective (I := Ideal.span ({x} : Set R)) (a J)
  have ha' : ∑ J, pMonomial p W J * b J ^ p ∈ maximalIdeal R := by
    rw [← mk_mem_maximalIdeal_quotient_iff hx, map_sum]
    simp only [map_mul, map_pow, map_pMonomial, hb]
    exact ha
  rw [← hb J, mk_mem_maximalIdeal_quotient_iff hx]
  exact hW b ha' J

theorem isResiduePSpanning_quotient_mk_comp {p : ℕ} {x : R} (hx : x ∈ maximalIdeal R) [IsLocalRing (R ⧸ Ideal.span ({x} : Set R))]
    {κ : Type} [Fintype κ] [DecidableEq κ] {W : κ → R} (hW : IsResiduePSpanning p W) :
    IsResiduePSpanning p (Ideal.Quotient.mk (Ideal.span ({x} : Set R)) ∘ W) := by
  intro f
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span ({x} : Set R)) f
  obtain ⟨a, ha⟩ := hW g
  refine ⟨fun J => Ideal.Quotient.mk _ (a J), ?_⟩
  have := (mk_mem_maximalIdeal_quotient_iff hx _).mpr ha
  rw [map_sub, map_sum] at this
  simpa only [map_mul, map_pow, map_pMonomial] using this

end

def finSuccSumEquivOption (d : ℕ) (κ : Type) : Fin (d + 1) ⊕ κ ≃ Option (Fin d ⊕ κ) where
  toFun := Sum.elim (fun i => Fin.cases none (fun j => some (Sum.inl j)) i) (fun k => some (Sum.inr k))
  invFun := fun o => Option.elim o (Sum.inl 0) (Sum.elim (fun j => Sum.inl j.succ) Sum.inr)
  left_inv := by
    rintro (i | k)
    · cases i using Fin.cases <;> simp
    · rfl
  right_inv := by
    rintro (_ | (j | k)) <;> simp

theorem sum_elim_eq_optionCons_comp {R : Type u} {d : ℕ} {κ : Type} (u : Fin (d + 1) → R) (W : κ → R) :
    Sum.elim u W = optionCons (u 0) (Sum.elim (Fin.tail u) W) ∘ finSuccSumEquivOption d κ := by
  funext z
  rcases z with i | k
  · cases i using Fin.cases <;> simp [finSuccSumEquivOption, optionCons, Fin.tail]
  · simp [finSuccSumEquivOption, optionCons]

theorem eq_natCast_of_add_one_eq {a : WithBot ℕ∞} {d : ℕ} (h : a + 1 = ((d + 1 : ℕ) : WithBot ℕ∞)) :
    a = (d : WithBot ℕ∞) := by
  induction a using WithBot.recBotCoe with
  | bot =>
    rw [WithBot.bot_add] at h
    exact absurd h.symm (WithBot.natCast_ne_bot _)
  | coe e =>
    induction e using ENat.recTopCoe with
    | top =>
      exfalso
      have h' : ((⊤ : ℕ∞) : WithBot ℕ∞) + 1 = (((d + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := by exact_mod_cast h
      rw [← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_inj, top_add] at h'
      exact ENat.top_ne_natCast _ h'
    | coe m =>
      have h' : m + 1 = d + 1 := by exact_mod_cast h
      have : m = d := by omega
      subst this; rfl

theorem apply_zero_not_mem_maximalIdeal_sq {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {d : ℕ}
    (u : Fin (d + 1) → R) (hspan : Ideal.span (Set.range u) = maximalIdeal R)
    (hdim : ringKrullDim R = ((d + 1 : ℕ) : WithBot ℕ∞)) : u 0 ∉ maximalIdeal R ^ 2 := by
  classical
  intro h
  set N := Ideal.span (Set.range (Fin.tail u)) with hN
  have hle : maximalIdeal R ≤ N := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
      (maximalIdeal_le_jacobson ⊥) ?_
    rw [← hspan, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    cases i using Fin.cases with
    | zero =>
      refine Submodule.mem_sup_right ?_
      rw [hspan, Ideal.smul_eq_mul, ← pow_two]; exact h
    | succ j => exact Submodule.mem_sup_left (Ideal.subset_span ⟨j, rfl⟩)
  have hge : N ≤ maximalIdeal R := by
    rw [hN, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    rw [← hspan]; exact Ideal.subset_span ⟨j.succ, rfl⟩
  have heq : maximalIdeal R = N := le_antisymm hle hge
  have h1 := ringKrullDim_le_spanFinrank_maximalIdeal (R := R)
  have h2 : (maximalIdeal R).spanFinrank ≤ d := by
    rw [heq, hN]
    have := Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.spanFinrank_span_finset_le (Finset.univ.image (Fin.tail u))
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ] at this
    exact this.trans (Finset.card_image_le.trans (by simp))
  rw [hdim] at h1
  have h3 : d + 1 ≤ (maximalIdeal R).spanFinrank := by exact_mod_cast h1
  omega

theorem isPIndependent_sum_elim_of_isResiduePIndependent {p : ℕ} (d : ℕ) : ∀ (R : Type u) [CommRing R] [IsRegularLocalRing R],
    ringKrullDim R = d → ∀ (u : Fin d → R), Ideal.span (Set.range u) = maximalIdeal R →
      ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (W : κ → R), IsResiduePIndependent p W → IsPIndependent p (Sum.elim u W) := by
  induction d with
  | zero =>
    intro R _ _ _ u hspan κ _ _ W hW
    have hm : maximalIdeal R = ⊥ := by
      rw [← hspan, Set.range_eq_empty, Ideal.span_empty]
    have hWi : IsPIndependent p W := by
      intro a ha J
      have := hW a (by rw [ha]; exact zero_mem _) J
      rwa [hm] at this
    have he : Sum.elim u W = W ∘ Equiv.emptySum (Fin 0) κ := by
      funext z; rcases z with i | k
      · exact i.elim0
      · rfl
    rw [he]
    exact isPIndependent_comp_equiv _ hWi
  | succ d IH =>
    intro R _ _ hdim u hspan κ _ _ W hW
    have hxm : u 0 ∈ maximalIdeal R := hspan ▸ Ideal.subset_span ⟨0, rfl⟩
    have hx2 := apply_zero_not_mem_maximalIdeal_sq u hspan hdim
    have hx0 : u 0 ≠ 0 := by
      intro h; apply hx2; rw [h]; exact zero_mem _
    have := Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isRegularLocalRing_quotient_span_singleton hxm hx2
    have hdimQ : ringKrullDim (R ⧸ Ideal.span ({u 0} : Set R)) = d := by
      have := Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.ringKrullDim_quotient_span_singleton_add_one hxm hx2
      rw [hdim] at this
      exact eq_natCast_of_add_one_eq this
    have hQ := IH (R ⧸ Ideal.span ({u 0} : Set R)) hdimQ _ (span_range_quotient_mk_tail_eq_maximalIdeal u hspan) _ (isResiduePIndependent_quotient_mk_comp hxm hW)
    have H : ∀ b : (Fin d ⊕ κ → Fin p) → R, u 0 ∣ ∑ J, pMonomial p (Sum.elim (Fin.tail u) W) J * b J ^ p →
        ∀ J, u 0 ∣ b J := by
      intro b hb J
      have h0 : Ideal.Quotient.mk (Ideal.span ({u 0} : Set R))
          (∑ J, pMonomial p (Sum.elim (Fin.tail u) W) J * b J ^ p) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hb)
      rw [map_sum] at h0
      simp only [map_mul, map_pow, map_pMonomial, Sum.comp_elim] at h0
      have := hQ _ h0 J
      rwa [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at this
    rw [sum_elim_eq_optionCons_comp]
    exact isPIndependent_comp_equiv _ (isPIndependent_optionCons (u 0) hx0 hxm _ H)

theorem exists_sub_sum_pMonomial_sum_elim_mem_span_pow {p : ℕ} (d : ℕ) : ∀ (R : Type u) [CommRing R] [IsLocalRing R] (u : Fin d → R),
    Ideal.span (Set.range u) = maximalIdeal R → ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (W : κ → R),
      IsResiduePSpanning p W → ∀ f : R, ∃ a : (Fin d ⊕ κ → Fin p) → R,
        f - ∑ I, pMonomial p (Sum.elim u W) I * a I ^ p ∈ Ideal.span (Set.range fun k => u k ^ p) := by
  induction d with
  | zero =>
    intro R _ _ u hspan κ _ _ W hW
    have hm : maximalIdeal R = ⊥ := by
      rw [← hspan, Set.range_eq_empty, Ideal.span_empty]
    have hW' : ∀ f, ∃ b : (κ → Fin p) → R, f - ∑ I, pMonomial p W I * b I ^ p ∈
        Ideal.span (Set.range fun k : Fin 0 => u k ^ p) := by
      intro f
      obtain ⟨b, hb⟩ := hW f
      rw [hm] at hb
      exact ⟨b, by rw [(Submodule.mem_bot R).mp hb]; exact zero_mem _⟩
    have he : Sum.elim u W = W ∘ Equiv.emptySum (Fin 0) κ := by
      funext z; rcases z with i | k
      · exact i.elim0
      · rfl
    rw [he]
    exact exists_sub_sum_pMonomial_comp_equiv_mem _ hW'
  | succ d IH =>
    intro R _ _ u hspan κ _ _ W hW
    classical
    set x := u 0 with hxdef
    have hxm : x ∈ maximalIdeal R := hspan ▸ Ideal.subset_span ⟨0, rfl⟩
    have := Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isLocalRing_quotient_span_singleton hxm
    have hQ := IH (R ⧸ Ideal.span ({x} : Set R)) _ (span_range_quotient_mk_tail_eq_maximalIdeal u hspan) _ (isResiduePSpanning_quotient_mk_comp hxm hW)
    set t : Fin d ⊕ κ → R := Sum.elim (Fin.tail u) W with ht
    set J' : Ideal R := Ideal.span (Set.range fun k => Fin.tail u k ^ p) with hJ'
    have H' : ∀ g : R, ∃ b : (Fin d ⊕ κ → Fin p) → R, ∃ j ∈ J', ∃ r : R,
        g = ∑ J, pMonomial p t J * b J ^ p + j + x * r := by
      intro g
      obtain ⟨b', hb'⟩ := hQ (Ideal.Quotient.mk _ g)
      choose b hb using fun J => Ideal.Quotient.mk_surjective (I := Ideal.span ({x} : Set R)) (b' J)
      have hmk : Ideal.Quotient.mk (Ideal.span ({x} : Set R)) (g - ∑ J, pMonomial p t J * b J ^ p) ∈
          J'.map (Ideal.Quotient.mk (Ideal.span ({x} : Set R))) := by
        have e1 : (fun k => ((Ideal.Quotient.mk (Ideal.span ({x} : Set R))) ∘ Fin.tail u) k ^ p) =
            (Ideal.Quotient.mk (Ideal.span ({x} : Set R))) ∘ (fun k => Fin.tail u k ^ p) := by
          funext k; simp
        rw [e1, Set.range_comp, ← Ideal.map_span] at hb'
        rw [map_sub, map_sum]
        simp only [map_mul, map_pow, map_pMonomial, ht, Sum.comp_elim, hb]
        exact hb'
      rw [Ideal.mem_quotient_iff_mem_sup, Submodule.mem_sup] at hmk
      obtain ⟨y, hy, z, hz, hyz⟩ := hmk
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hz
      exact ⟨b, y, hy, c, by rw [mul_comm x c]; linear_combination -hyz⟩
    have claim : ∀ k : ℕ, ∀ f : R, ∃ b : ℕ → (Fin d ⊕ κ → Fin p) → R, ∃ j ∈ J', ∃ r : R,
        f = ∑ i ∈ Finset.range k, x ^ i * ∑ J, pMonomial p t J * b i J ^ p + j + x ^ k * r := by
      intro k
      induction k with
      | zero => intro f; exact ⟨fun _ _ => 0, 0, zero_mem _, f, by simp⟩
      | succ k IHk =>
        intro f
        obtain ⟨b, j, hj, r, hf⟩ := IHk f
        obtain ⟨b', j', hj', r', hr⟩ := H' r
        refine ⟨fun i => if i = k then b' else b i, j + x ^ k * j', J'.add_mem hj (J'.mul_mem_left _ hj'),
          r', ?_⟩
        have hs : ∑ i ∈ Finset.range (k + 1), x ^ i * ∑ J, pMonomial p t J *
            (if i = k then b' else b i) J ^ p =
            ∑ i ∈ Finset.range k, x ^ i * ∑ J, pMonomial p t J * b i J ^ p +
              x ^ k * ∑ J, pMonomial p t J * b' J ^ p := by
          rw [Finset.sum_range_succ, if_pos rfl]
          congr 1
          refine Finset.sum_congr rfl (fun i hi => ?_)
          rw [if_neg (Finset.mem_range.mp hi).ne]
        rw [hs]
        linear_combination hf + x ^ k * hr
    have hO : ∀ f : R, ∃ a : (Option (Fin d ⊕ κ) → Fin p) → R,
        f - ∑ I, pMonomial p (optionCons x t) I * a I ^ p ∈ Ideal.span (Set.range fun k => u k ^ p) := by
      intro f
      obtain ⟨b, j, hj, r, hf⟩ := claim p f
      refine ⟨fun I => b (I none) (fun i => I (some i)), ?_⟩
      rw [sum_pMonomial_optionCons]
      have e2 : ∑ k : Fin p, x ^ (k : ℕ) * ∑ J, pMonomial p t J *
          (fun I : Option (Fin d ⊕ κ) → Fin p => b (I none) (fun i => I (some i))) (optionConsExponent k J) ^ p =
          ∑ i ∈ Finset.range p, x ^ i * ∑ J, pMonomial p t J * b i J ^ p := by
        rw [← Fin.sum_univ_eq_sum_range (fun i => x ^ i * ∑ J, pMonomial p t J * b i J ^ p) p]
        rfl
      rw [e2]
      have e3 : f - ∑ i ∈ Finset.range p, x ^ i * ∑ J, pMonomial p t J * b i J ^ p = j + x ^ p * r := by
        linear_combination hf
      rw [e3]
      refine Ideal.add_mem _ ?_ (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨0, rfl⟩))
      refine Ideal.span_mono ?_ hj
      rintro _ ⟨k, rfl⟩
      exact ⟨k.succ, rfl⟩
    rw [sum_elim_eq_optionCons_comp]
    exact exists_sub_sum_pMonomial_comp_equiv_mem (finSuccSumEquivOption d κ) hO

def FrobeniusModule (_p : ℕ) (R : Type u) := R

section
variable (p : ℕ) (R : Type u) [CommRing R] [ExpChar R p]

instance instAddCommGroupFrobeniusModule : AddCommGroup (FrobeniusModule p R) := inferInstanceAs (AddCommGroup R)

instance instModuleFrobeniusModule : Module R (FrobeniusModule p R) :=
  letI : Module R (FrobeniusModule p R) := inferInstanceAs (Module R R)
  Module.compHom (FrobeniusModule p R) (frobenius R p)

variable {p R}

def toFrobeniusModule (x : R) : FrobeniusModule p R := x

theorem toFrobeniusModule_add (x y : R) : (toFrobeniusModule (x + y) : FrobeniusModule p R) = toFrobeniusModule x + toFrobeniusModule y := rfl

theorem toFrobeniusModule_sum {ι : Type*} (s : Finset ι) (f : ι → R) : (toFrobeniusModule (∑ i ∈ s, f i) : FrobeniusModule p R) = ∑ i ∈ s, toFrobeniusModule (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha IH => rw [Finset.sum_insert ha, Finset.sum_insert ha, toFrobeniusModule_add, IH]

theorem smul_toFrobeniusModule (c x : R) : c • (toFrobeniusModule x : FrobeniusModule p R) = toFrobeniusModule (c ^ p * x) := by
  show frobenius R p c * x = c ^ p * x
  rw [frobenius_def]

theorem eq_of_toFrobeniusModule_eq {x y : R} (h : (toFrobeniusModule x : FrobeniusModule p R) = toFrobeniusModule y) : x = y := h

end

theorem exists_finset_eq_sum_smul_of_fg_top {R M : Type u} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (h : (⊤ : Submodule R M).FG) : ∃ s : Finset M, ∀ c : M, ∃ f : M → R, c = ∑ i ∈ s, f i • i := by
  obtain ⟨s, hs⟩ := h
  refine ⟨s, fun c => ?_⟩
  rw [Submodule.eq_top_iff'] at hs
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.mp (hs c)
  exact ⟨f, hf.symm⟩

theorem fg_top_frobeniusModule {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] [CharP R p] (hF : IsFrobeniusFinite p R) :
    (⊤ : Submodule R (FrobeniusModule p R)).FG := by
  obtain ⟨h⟩ := hF
  obtain ⟨s, hs⟩ := @exists_finset_eq_sum_smul_of_fg_top R R _ _ ((frobenius R p).toAlgebra).toModule h
  classical
  rw [Submodule.fg_def]
  refine ⟨(toFrobeniusModule : R → FrobeniusModule p R) '' (s : Set R), s.finite_toSet.image _, ?_⟩
  rw [Submodule.eq_top_iff']
  intro c
  obtain ⟨f, hf⟩ := hs c
  have hc : c = toFrobeniusModule (∑ i ∈ s, f i ^ p * i) := hf
  rw [hc, toFrobeniusModule_sum]
  refine Submodule.sum_mem _ (fun i hi => ?_)
  rw [← smul_toFrobeniusModule]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)

theorem exists_eq_sum_pMonomial_of_sub_mem_span_pow {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] [IsLocalRing R] [CharP R p]
    (hF : IsFrobeniusFinite p R) {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → R) {d : ℕ} (u : Fin d → R)
    (hu : ∀ k, u k ∈ maximalIdeal R)
    (hs : ∀ f : R, ∃ a : (ι → Fin p) → R, f - ∑ I, pMonomial p t I * a I ^ p ∈ Ideal.span (Set.range fun k => u k ^ p)) :
    ∀ f : R, ∃ a : (ι → Fin p) → R, f = ∑ I, pMonomial p t I * a I ^ p := by
  set N : Submodule R (FrobeniusModule p R) := Submodule.span R (Set.range fun I => (toFrobeniusModule (pMonomial p t I) : FrobeniusModule p R)) with hN
  have htop : (⊤ : Submodule R (FrobeniusModule p R)) ≤ N ⊔ maximalIdeal R • ⊤ := by
    intro c0 _
    obtain ⟨c, rfl⟩ : ∃ c : R, toFrobeniusModule c = c0 := ⟨c0, rfl⟩
    obtain ⟨a, ha⟩ := hs c
    obtain ⟨r, hr⟩ := Ideal.mem_span_range_iff_exists_fun.mp ha
    rw [Submodule.mem_sup]
    refine ⟨∑ I, a I • (toFrobeniusModule (pMonomial p t I) : FrobeniusModule p R),
      Submodule.sum_mem _ (fun I _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨I, rfl⟩)),
      ∑ k, u k • (toFrobeniusModule (r k) : FrobeniusModule p R),
      Submodule.sum_mem _ (fun k _ => Submodule.smul_mem_smul (hu k) trivial), ?_⟩
    simp only [smul_toFrobeniusModule, ← toFrobeniusModule_sum, ← toFrobeniusModule_add]
    congr 1
    have hr' : ∑ k, r k * u k ^ p = c - ∑ I, pMonomial p t I * a I ^ p := hr
    rw [show (∑ k, u k ^ p * r k) = ∑ k, r k * u k ^ p from Finset.sum_congr rfl (fun _ _ => mul_comm _ _), hr']
    rw [show (∑ I, a I ^ p * pMonomial p t I) = ∑ I, pMonomial p t I * a I ^ p from
      Finset.sum_congr rfl (fun _ _ => mul_comm _ _)]
    ring
  have hle := Submodule.le_of_le_smul_of_le_jacobson_bot (fg_top_frobeniusModule hF) (maximalIdeal_le_jacobson ⊥) htop
  intro f
  have hf : (toFrobeniusModule f : FrobeniusModule p R) ∈ N := hle Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hf
  refine ⟨c, ?_⟩
  simp only [smul_toFrobeniusModule, ← toFrobeniusModule_sum] at hc
  rw [← eq_of_toFrobeniusModule_eq hc]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.ResiduePIndependence
