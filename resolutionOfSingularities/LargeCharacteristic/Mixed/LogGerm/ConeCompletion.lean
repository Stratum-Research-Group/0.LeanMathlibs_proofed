import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib

noncomputable section

universe u

open IsLocalRing

namespace LargeCharacteristic.Mixed

section ConeCompletion

variable {A : Type u} [CommRing A] {H : Type u} [CommRing H] [Algebra A H]
  (𝒜 : ℕ → Submodule A H) [GradedAlgebra 𝒜]

abbrev coneCompletion : Type u :=
  AdicCompletion (HomogeneousIdeal.irrelevant 𝒜).toIdeal H

def coneComponent (a : ℕ) (h : coneCompletion 𝒜) : H :=
  (DirectSum.decompose 𝒜 (Submodule.Quotient.mk_surjective _
    (AdicCompletion.eval (HomogeneousIdeal.irrelevant 𝒜).toIdeal H (a + 1) h)).choose a : H)

structure IsConeCompletionData {σ : Type} [Fintype σ] (deg : σ → ℕ)
    (φ : MvPolynomial σ A →ₐ[A] H) : Prop where
  deg_pos : ∀ z, 0 < deg z
  map_X : ∀ z, φ (MvPolynomial.X z) ∈ 𝒜 (deg z)
  finite : φ.toRingHom.Finite
  reduced : IsReduced H
  zero_eq : ∀ h ∈ 𝒜 0, ∃ c : A, algebraMap A H c = h
  injective : Function.Injective (algebraMap A H)
  minimalPrimes_comap : ∀ Q ∈ minimalPrimes H, Q.comap φ.toRingHom = ⊥

section ConeCompletionHelpers

variable {𝒜}

section ConeCompletionBasic

theorem coneCompletion_decompose_add (x y : H) (a : ℕ) :
    (DirectSum.decompose 𝒜 (x + y) a : H) =
      (DirectSum.decompose 𝒜 x a : H) + (DirectSum.decompose 𝒜 y a : H) := by
  rw [← GradedRing.proj_apply, map_add, GradedRing.proj_apply, GradedRing.proj_apply]

theorem coneCompletion_decompose_sub (x y : H) (a : ℕ) :
    (DirectSum.decompose 𝒜 (x - y) a : H) =
      (DirectSum.decompose 𝒜 x a : H) - (DirectSum.decompose 𝒜 y a : H) := by
  rw [← GradedRing.proj_apply, map_sub, GradedRing.proj_apply, GradedRing.proj_apply]

theorem coneCompletion_decompose_sum {ι : Type*} (t : Finset ι) (g : ι → H) (a : ℕ) :
    (DirectSum.decompose 𝒜 (∑ i ∈ t, g i) a : H) =
      ∑ i ∈ t, (DirectSum.decompose 𝒜 (g i) a : H) := by
  rw [← GradedRing.proj_apply, map_sum]
  simp only [GradedRing.proj_apply]

theorem coneCompletion_decompose_mul (x y : H) (n : ℕ) :
    (DirectSum.decompose 𝒜 (x * y) n : H) = ∑ b ∈ Finset.range (n + 1),
      (DirectSum.decompose 𝒜 x b : H) * (DirectSum.decompose 𝒜 y (n - b) : H) := by
  rw [DirectSum.decompose_mul, DirectSum.coe_mul_apply_eq_sum_antidiagonal,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (DirectSum.decompose 𝒜 x i : H) * (DirectSum.decompose 𝒜 y j : H))]

theorem coneCompletion_decompose_eq_zero_iff (x : H) :
    (∀ a, (DirectSum.decompose 𝒜 x a : H) = 0) ↔ x = 0 := by
  classical
  constructor
  · intro hx
    rw [← DirectSum.sum_support_decompose 𝒜 x]
    exact Finset.sum_eq_zero fun a _ => hx a
  · rintro rfl a
    simp

theorem coneCompletion_mem_irrelevant_iff (x : H) :
    x ∈ (HomogeneousIdeal.irrelevant 𝒜).toIdeal ↔ (DirectSum.decompose 𝒜 x 0 : H) = 0 := by
  rw [HomogeneousIdeal.mem_iff, HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply]

theorem coneCompletion_smul_top (J : Ideal H) : (J • ⊤ : Submodule H H) = J := by
  rw [Ideal.smul_eq_mul, Ideal.mul_top]

variable (𝒜) in

def coneCompletion_high (n : ℕ) : Ideal H where
  carrier := {x | ∀ b < n, (DirectSum.decompose 𝒜 x b : H) = 0}
  add_mem' {x y} hx hy b hb := by
    rw [coneCompletion_decompose_add, hx b hb, hy b hb, add_zero]
  zero_mem' b _ := by simp
  smul_mem' c x hx b hb := by
    rw [smul_eq_mul, coneCompletion_decompose_mul]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [hx (b - i) (by omega), mul_zero]

theorem coneCompletion_mem_high {n : ℕ} {x : H} :
    x ∈ coneCompletion_high 𝒜 n ↔ ∀ b < n, (DirectSum.decompose 𝒜 x b : H) = 0 :=
  Iff.rfl

theorem coneCompletion_pow_le_high (n : ℕ) :
    (HomogeneousIdeal.irrelevant 𝒜).toIdeal ^ n ≤ coneCompletion_high 𝒜 n := by
  induction n with
  | zero => exact fun x _ b hb => absurd hb (Nat.not_lt_zero b)
  | succ n ih =>
    rw [pow_succ]
    refine Ideal.mul_le.2 fun x hx y hy => coneCompletion_mem_high.2 fun b hb => ?_
    rw [coneCompletion_decompose_mul]
    refine Finset.sum_eq_zero fun i hi => ?_
    rcases Nat.lt_or_ge i n with h | h
    · rw [coneCompletion_mem_high.1 (ih hx) i h, zero_mul]
    · have : b - i = 0 := by simp at hi; omega
      rw [this, (coneCompletion_mem_irrelevant_iff y).1 hy, mul_zero]

theorem coneCompletion_exists_gens [IsNoetherianRing H] :
    ∃ (s : Finset H) (d : H → ℕ), (∀ f ∈ s, f ∈ 𝒜 (d f) ∧ 0 < d f) ∧
      (HomogeneousIdeal.irrelevant 𝒜).toIdeal = Ideal.span s := by
  classical
  set T : Set H := {x | ∃ a, 0 < a ∧ x ∈ 𝒜 a} with hTdef
  have hT : (HomogeneousIdeal.irrelevant 𝒜).toIdeal = Ideal.span T := by
    apply le_antisymm
    · intro x hx
      rw [← DirectSum.sum_support_decompose 𝒜 x]
      refine Ideal.sum_mem _ fun a _ => ?_
      rcases Nat.eq_zero_or_pos a with rfl | hpos
      · rw [(coneCompletion_mem_irrelevant_iff x).1 hx]; exact zero_mem _
      · exact Ideal.subset_span ⟨a, hpos, (DirectSum.decompose 𝒜 x a).2⟩
    · rw [Ideal.span_le]
      rintro x ⟨a, ha, hx⟩
      rw [SetLike.mem_coe, coneCompletion_mem_irrelevant_iff,
        DirectSum.decompose_of_mem_ne 𝒜 hx (by omega)]
  have hfg : (Ideal.span T).FG := hT ▸ IsNoetherian.noetherian _
  obtain ⟨s, hsT, hs⟩ := (Submodule.fg_span_iff_fg_span_finset_subset T).1 hfg
  refine ⟨s, fun x => if h : ∃ a, 0 < a ∧ x ∈ 𝒜 a then h.choose else 0, fun f hf => ?_,
    hT.trans hs⟩
  have hf' : ∃ a, 0 < a ∧ f ∈ 𝒜 a := hsT hf
  dsimp only
  rw [dif_pos hf']
  exact ⟨hf'.choose_spec.2, hf'.choose_spec.1⟩

theorem coneCompletion_expand {s : Finset H} {d : H → ℕ}
    (hs : ∀ f ∈ s, f ∈ 𝒜 (d f) ∧ 0 < d f)
    (hI : (HomogeneousIdeal.irrelevant 𝒜).toIdeal = Ideal.span s) {a : ℕ} (ha : 0 < a) {x : H}
    (hx : x ∈ 𝒜 a) :
    ∃ c : H → H, (∀ f ∈ s, c f ∈ 𝒜 (a - d f) ∧ (a < d f → c f = 0)) ∧
      x = ∑ f ∈ s, c f * f := by
  classical
  have hxI : x ∈ Ideal.span (s : Set H) := by
    rw [← hI, coneCompletion_mem_irrelevant_iff, DirectSum.decompose_of_mem_ne 𝒜 hx (by omega)]
  obtain ⟨c0, -, hc0⟩ := Submodule.mem_span_finset.1 hxI
  refine ⟨fun f => if d f ≤ a then (DirectSum.decompose 𝒜 (c0 f) (a - d f) : H) else 0,
    fun f _ => ⟨?_, fun h => if_neg (by omega)⟩, ?_⟩
  · dsimp only
    split_ifs
    · exact Submodule.coe_mem _
    · exact zero_mem _
  · conv_lhs => rw [← DirectSum.decompose_of_mem_same 𝒜 hx, ← hc0]
    rw [coneCompletion_decompose_sum]
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [smul_eq_mul]
    dsimp only
    split_ifs with h
    · exact DirectSum.coe_decompose_mul_of_right_mem_of_le 𝒜 (hs f hf).1 h
    · rw [zero_mul]
      exact DirectSum.coe_decompose_mul_of_right_mem_of_not_le 𝒜 (hs f hf).1 h

variable (𝒜) in

def coneCompletion_Bound (D : ℕ) : Prop :=
  0 < D ∧ ∀ n a, n * D ≤ a → ∀ x ∈ 𝒜 a, x ∈ (HomogeneousIdeal.irrelevant 𝒜).toIdeal ^ n

theorem coneCompletion_bound_of_gens {s : Finset H} {d : H → ℕ}
    (hs : ∀ f ∈ s, f ∈ 𝒜 (d f) ∧ 0 < d f)
    (hI : (HomogeneousIdeal.irrelevant 𝒜).toIdeal = Ideal.span s) {D : ℕ} (hD1 : 0 < D)
    (hD : ∀ f ∈ s, d f ≤ D) : coneCompletion_Bound 𝒜 D := by
  refine ⟨hD1, fun n => ?_⟩
  induction n with
  | zero => intro a _ x _; simp
  | succ n ih =>
    intro a ha x hx
    have hapos : 0 < a := lt_of_lt_of_le (by nlinarith) ha
    obtain ⟨c, hc, rfl⟩ := coneCompletion_expand hs hI hapos hx
    rw [pow_succ]
    refine Ideal.sum_mem _ fun f hf => Ideal.mul_mem_mul ?_ ?_
    · refine ih (a - d f) ?_ _ (hc f hf).1
      have := hD f hf
      rw [Nat.succ_mul] at ha
      omega
    · rw [hI]; exact Ideal.subset_span hf

theorem coneCompletion_exists_bound [IsNoetherianRing H] : ∃ D, coneCompletion_Bound 𝒜 D := by
  obtain ⟨s, d, hs, hI⟩ := coneCompletion_exists_gens (𝒜 := 𝒜)
  exact ⟨s.sup d + 1, coneCompletion_bound_of_gens hs hI (Nat.succ_pos _)
    fun f hf => Nat.le_succ_of_le (Finset.le_sup hf)⟩

variable (𝒜) in
theorem coneComponent_eq_of_mk {n a : ℕ} (ha : a < n) (h : coneCompletion 𝒜) (y : H)
    (hy : h.val n = Submodule.Quotient.mk y) :
    coneComponent 𝒜 a h = (DirectSum.decompose 𝒜 y a : H) := by
  unfold coneComponent
  generalize_proofs
  rename_i hP
  have h1 : AdicCompletion.eval (HomogeneousIdeal.irrelevant 𝒜).toIdeal H (a + 1) h =
      Submodule.Quotient.mk y := by
    rw [AdicCompletion.eval_apply,
      ← AdicCompletion.transitionMap_comp_eval_apply _ _ (show a + 1 ≤ n by omega) h, hy]
    rfl
  have hs : Submodule.Quotient.mk hP.choose = (Submodule.Quotient.mk y :
      H ⧸ ((HomogeneousIdeal.irrelevant 𝒜).toIdeal ^ (a + 1) • ⊤ : Submodule H H)) :=
    hP.choose_spec.trans h1
  generalize hP.choose = y0 at hs ⊢
  rw [Submodule.Quotient.eq, coneCompletion_smul_top] at hs
  have h3 := coneCompletion_mem_high.1 (coneCompletion_pow_le_high (a + 1) hs) a (Nat.lt_succ_self a)
  rw [coneCompletion_decompose_sub, sub_eq_zero] at h3
  exact h3

theorem coneComponent_mem (a : ℕ) (h : coneCompletion 𝒜) : coneComponent 𝒜 a h ∈ 𝒜 a := by
  unfold coneComponent
  exact Submodule.coe_mem _

theorem coneComponent_exists_lift (n : ℕ) (h : coneCompletion 𝒜) :
    ∃ y : H, h.val n = Submodule.Quotient.mk y :=
  let ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (h.val n)
  ⟨y, hy.symm⟩

theorem coneComponent_add (a : ℕ) (h h' : coneCompletion 𝒜) :
    coneComponent 𝒜 a (h + h') = coneComponent 𝒜 a h + coneComponent 𝒜 a h' := by
  obtain ⟨y, hy⟩ := coneComponent_exists_lift (a + 1) h
  obtain ⟨y', hy'⟩ := coneComponent_exists_lift (a + 1) h'
  rw [coneComponent_eq_of_mk 𝒜 (Nat.lt_succ_self a) h y hy,
    coneComponent_eq_of_mk 𝒜 (Nat.lt_succ_self a) h' y' hy',
    coneComponent_eq_of_mk 𝒜 (Nat.lt_succ_self a) (h + h') (y + y')
      (by rw [AdicCompletion.val_add_apply, hy, hy']; rfl),
    coneCompletion_decompose_add]

theorem coneComponent_zero (a : ℕ) : coneComponent 𝒜 a (0 : coneCompletion 𝒜) = 0 := by
  have := coneComponent_add (𝒜 := 𝒜) a 0 0
  rw [add_zero] at this
  exact left_eq_add.1 this |>.symm ▸ rfl

theorem coneComponent_neg (a : ℕ) (h : coneCompletion 𝒜) :
    coneComponent 𝒜 a (-h) = -coneComponent 𝒜 a h := by
  have := coneComponent_add (𝒜 := 𝒜) a h (-h)
  rw [add_neg_cancel, coneComponent_zero] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

theorem coneComponent_sub (a : ℕ) (h h' : coneCompletion 𝒜) :
    coneComponent 𝒜 a (h - h') = coneComponent 𝒜 a h - coneComponent 𝒜 a h' := by
  rw [sub_eq_add_neg, coneComponent_add, coneComponent_neg, ← sub_eq_add_neg]

theorem coneComponent_sum {ι : Type*} (t : Finset ι) (g : ι → coneCompletion 𝒜) (a : ℕ) :
    coneComponent 𝒜 a (∑ i ∈ t, g i) = ∑ i ∈ t, coneComponent 𝒜 a (g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [coneComponent_zero]
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, coneComponent_add, ih]

theorem coneComponent_algebraMap (a : ℕ) (x : H) :
    coneComponent 𝒜 a (algebraMap H (coneCompletion 𝒜) x) = (DirectSum.decompose 𝒜 x a : H) :=
  coneComponent_eq_of_mk 𝒜 (Nat.lt_succ_self a) _ x (by rw [AdicCompletion.algebraMap_apply]; rfl)

theorem coneComponent_mul (a : ℕ) (h h' : coneCompletion 𝒜) :
    coneComponent 𝒜 a (h * h') =
      ∑ b ∈ Finset.range (a + 1), coneComponent 𝒜 b h * coneComponent 𝒜 (a - b) h' := by
  obtain ⟨y, hy⟩ := coneComponent_exists_lift (a + 1) h
  obtain ⟨y', hy'⟩ := coneComponent_exists_lift (a + 1) h'
  rw [coneComponent_eq_of_mk 𝒜 (Nat.lt_succ_self a) (h * h') (y * y')
      (by rw [AdicCompletion.val_mul, hy, hy']; rfl), coneCompletion_decompose_mul]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hb' : b < a + 1 := Finset.mem_range.1 hb
  rw [coneComponent_eq_of_mk 𝒜 hb' h y hy, coneComponent_eq_of_mk 𝒜 (by omega) h' y' hy']

theorem coneComponent_one (a : ℕ) :
    coneComponent 𝒜 a (1 : coneCompletion 𝒜) = (DirectSum.decompose 𝒜 (1 : H) a : H) := by
  rw [← map_one (algebraMap H (coneCompletion 𝒜)), coneComponent_algebraMap]

theorem coneComponent_eq_zero_of_bound {D : ℕ} (hD : coneCompletion_Bound 𝒜 D)
    {h : coneCompletion 𝒜} (h0 : ∀ a, coneComponent 𝒜 a h = 0) : h = 0 := by
  classical
  ext m
  obtain ⟨y, hy⟩ := coneComponent_exists_lift (m * D) h
  have hyI : y ∈ (HomogeneousIdeal.irrelevant 𝒜).toIdeal ^ m := by
    rw [← DirectSum.sum_support_decompose 𝒜 y]
    refine Ideal.sum_mem _ fun b _ => ?_
    rcases lt_or_ge b (m * D) with hb | hb
    · rw [← coneComponent_eq_of_mk 𝒜 hb h y hy, h0]; exact zero_mem _
    · exact hD.2 m b hb _ (Submodule.coe_mem _)
  rw [← AdicCompletion.transitionMap_comp_eval_apply _ _ (Nat.le_mul_of_pos_right m hD.1) h, hy,
    AdicCompletion.val_zero_apply]
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  rw [coneCompletion_smul_top]
  exact hyI

theorem coneComponent_ext_of_bound {D : ℕ} (hD : coneCompletion_Bound 𝒜 D)
    {h h' : coneCompletion 𝒜} (h0 : ∀ a, coneComponent 𝒜 a h = coneComponent 𝒜 a h') : h = h' :=
  sub_eq_zero.1 (coneComponent_eq_zero_of_bound hD fun a => by rw [coneComponent_sub, h0, sub_self])

def coneCompletion_ofComp {D : ℕ} (hD : coneCompletion_Bound 𝒜 D) (f : ℕ → H) (hf : ∀ a, f a ∈ 𝒜 a) :
    coneCompletion 𝒜 :=
  ⟨fun n => Submodule.Quotient.mk (∑ a ∈ Finset.range (n * D), f a), fun {m n} hmn => by
    show Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    rw [Submodule.Quotient.eq, coneCompletion_smul_top]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [LinearMap.id_apply, add_mul, Finset.sum_range_add, add_sub_cancel_left]
    exact Ideal.sum_mem _ fun i _ => hD.2 m _ (Nat.le_add_right _ _) _ (hf _)⟩

theorem coneCompletion_ofComp_val {D : ℕ} (hD : coneCompletion_Bound 𝒜 D) (f : ℕ → H)
    (hf : ∀ a, f a ∈ 𝒜 a) (n : ℕ) :
    (coneCompletion_ofComp hD f hf).val n = Submodule.Quotient.mk (∑ a ∈ Finset.range (n * D), f a) :=
  rfl

theorem coneComponent_ofComp {D : ℕ} (hD : coneCompletion_Bound 𝒜 D) (f : ℕ → H)
    (hf : ∀ a, f a ∈ 𝒜 a) (a : ℕ) : coneComponent 𝒜 a (coneCompletion_ofComp hD f hf) = f a := by
  have hlt : a < (a + 1) * D := lt_of_lt_of_le (Nat.lt_succ_self a) (Nat.le_mul_of_pos_right _ hD.1)
  rw [coneComponent_eq_of_mk 𝒜 (Nat.lt_succ_self a) _ _
      (coneCompletion_ofComp_val hD f hf _),
    coneCompletion_decompose_sum, Finset.sum_eq_single a]
  · exact DirectSum.decompose_of_mem_same 𝒜 (hf a)
  · intro b _ hb; exact DirectSum.decompose_of_mem_ne 𝒜 (hf b) hb
  · intro ha; exact absurd (Finset.mem_range.2 hlt) ha

end ConeCompletionBasic

section ConeCompletionSpec

theorem coneComponent_mul_of_low {h h' : coneCompletion 𝒜} {i j : ℕ}
    (hh : ∀ b < i, coneComponent 𝒜 b h = 0) (hh' : ∀ b < j, coneComponent 𝒜 b h' = 0) :
    (∀ b < i + j, coneComponent 𝒜 b (h * h') = 0) ∧
      coneComponent 𝒜 (i + j) (h * h') = coneComponent 𝒜 i h * coneComponent 𝒜 j h' := by
  constructor
  · intro b hb
    rw [coneComponent_mul]
    refine Finset.sum_eq_zero fun c hc => ?_
    have hc' := Finset.mem_range.1 hc
    rcases lt_or_ge c i with h1 | h1
    · rw [hh c h1, zero_mul]
    · rw [hh' (b - c) (by omega), mul_zero]
  · rw [coneComponent_mul, Finset.sum_eq_single i]
    · rw [Nat.add_sub_cancel_left]
    · intro c hc hci
      have hc' := Finset.mem_range.1 hc
      rcases lt_or_gt_of_ne hci with h1 | h1
      · rw [hh c h1, zero_mul]
      · rw [hh' (i + j - c) (by omega), mul_zero]
    · intro hi; exact absurd (Finset.mem_range.2 (by omega)) hi

theorem coneComponent_pow_of_low {h : coneCompletion 𝒜} {i : ℕ}
    (hh : ∀ b < i, coneComponent 𝒜 b h = 0) (k : ℕ) :
    (∀ b < k * i, coneComponent 𝒜 b (h ^ k) = 0) ∧
      coneComponent 𝒜 (k * i) (h ^ k) = coneComponent 𝒜 i h ^ k := by
  induction k with
  | zero =>
    refine ⟨fun b hb => absurd hb (by simp), ?_⟩
    rw [zero_mul, pow_zero, pow_zero, coneComponent_one,
      DirectSum.decompose_of_mem_same 𝒜 SetLike.GradedOne.one_mem]
  | succ k ih =>
    have := coneComponent_mul_of_low ih.1 hh
    rw [← Nat.succ_mul, ih.2, ← pow_succ, ← pow_succ] at this
    exact this

theorem coneCompletion_isReduced_of_bound {D : ℕ} (hD : coneCompletion_Bound 𝒜 D)
    (hred : IsReduced H) : IsReduced (coneCompletion 𝒜) := by
  classical
  refine ⟨fun h ⟨k, hk⟩ => ?_⟩
  by_contra hne
  have hex : ∃ a, coneComponent 𝒜 a h ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    exact hne (coneComponent_eq_zero_of_bound hD hall)
  have hlow : ∀ b < Nat.find hex, coneComponent 𝒜 b h = 0 := fun b hb => by
    exact not_not.1 (Nat.find_min hex hb)
  have := (coneComponent_pow_of_low hlow k).2
  rw [hk, coneComponent_zero] at this
  exact Nat.find_spec hex (IsNilpotent.eq_zero ⟨k, this.symm⟩)

theorem coneCompletion_algebraMap_injective :
    Function.Injective (algebraMap H (coneCompletion 𝒜)) := by
  intro x y hxy
  rw [← sub_eq_zero, ← coneCompletion_decompose_eq_zero_iff (𝒜 := 𝒜)]
  intro a
  rw [coneCompletion_decompose_sub, ← coneComponent_algebraMap, ← coneComponent_algebraMap, hxy,
    sub_self]

theorem coneCompletion_isNoetherianRing_of_data [IsNoetherianRing A] {σ : Type} [Fintype σ]
    {deg : σ → ℕ} {φ : MvPolynomial σ A →ₐ[A] H} (h𝒜 : IsConeCompletionData 𝒜 deg φ) :
    IsNoetherianRing H := by
  let := φ.toRingHom.toAlgebra
  have : Algebra.FiniteType (MvPolynomial σ A) H := h𝒜.finite.finiteType
  exact Algebra.FiniteType.isNoetherianRing (MvPolynomial σ A) H

end ConeCompletionSpec

section ConeCompletionExtend

theorem coneComponent_mem_of_isHomogeneous_aux (I : Ideal H) (hI : I.IsHomogeneous 𝒜)
    {h : coneCompletion 𝒜} (hh : h ∈ I.map (algebraMap H (coneCompletion 𝒜))) (a : ℕ) :
    coneComponent 𝒜 a h ∈ I := by
  let S : Ideal (coneCompletion 𝒜) :=
    { carrier := {h | ∀ a, coneComponent 𝒜 a h ∈ I}
      add_mem' := fun {x y} hx hy a => by rw [coneComponent_add]; exact I.add_mem (hx a) (hy a)
      zero_mem' := fun a => by rw [coneComponent_zero]; exact I.zero_mem
      smul_mem' := fun c x hx a => by
        rw [smul_eq_mul, coneComponent_mul]
        exact I.sum_mem fun b _ => I.mul_mem_left _ (hx _) }
  have hle : I.map (algebraMap H (coneCompletion 𝒜)) ≤ S :=
    Ideal.map_le_iff_le_comap.2 fun x hx a => by
      show coneComponent 𝒜 a (algebraMap H (coneCompletion 𝒜) x) ∈ I
      rw [coneComponent_algebraMap]
      exact hI a hx
  exact hle hh a

theorem coneCompletion_decompose_map (τ : H →+ H) (hτ : ∀ a x, x ∈ 𝒜 a → τ x ∈ 𝒜 a) (x : H)
    (a : ℕ) : (DirectSum.decompose 𝒜 (τ x) a : H) = τ (DirectSum.decompose 𝒜 x a : H) := by
  classical
  conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 x]
  rw [map_sum, coneCompletion_decompose_sum, Finset.sum_eq_single a]
  · exact DirectSum.decompose_of_mem_same 𝒜 (hτ a _ (Submodule.coe_mem _))
  · intro b _ hb; exact DirectSum.decompose_of_mem_ne 𝒜 (hτ b _ (Submodule.coe_mem _)) hb
  · intro ha
    rw [DFinsupp.notMem_support_iff.1 ha]
    simp

def coneCompletion_ringHomOfComp {D : ℕ} (hD : coneCompletion_Bound 𝒜 D) (T : ℕ → H →+ H)
    (hT : ∀ a x, x ∈ 𝒜 a → T a x ∈ 𝒜 a)
    (hmul : ∀ b c x y, x ∈ 𝒜 b → y ∈ 𝒜 c → T (b + c) (x * y) = T b x * T c y)
    (hone : T 0 1 = 1) : coneCompletion 𝒜 →+* coneCompletion 𝒜 where
  toFun h := coneCompletion_ofComp hD (fun a => T a (coneComponent 𝒜 a h))
    (fun a => hT a _ (coneComponent_mem a h))
  map_one' := by
    refine coneComponent_ext_of_bound hD fun a => ?_
    rw [coneComponent_ofComp, coneComponent_one]
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rw [DirectSum.decompose_of_mem_same 𝒜 SetLike.GradedOne.one_mem, hone]
    · rw [DirectSum.decompose_of_mem_ne 𝒜 SetLike.GradedOne.one_mem (by omega), map_zero]
  map_mul' h h' := by
    refine coneComponent_ext_of_bound hD fun a => ?_
    rw [coneComponent_ofComp, coneComponent_mul, coneComponent_mul, map_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [coneComponent_ofComp, coneComponent_ofComp]
    have hb' := Finset.mem_range.1 hb
    have := hmul b (a - b) _ _ (coneComponent_mem b h) (coneComponent_mem (a - b) h')
    rwa [Nat.add_sub_cancel' (by omega)] at this
  map_zero' := by
    refine coneComponent_ext_of_bound hD fun a => ?_
    rw [coneComponent_ofComp, coneComponent_zero, map_zero]
  map_add' h h' := by
    refine coneComponent_ext_of_bound hD fun a => ?_
    rw [coneComponent_ofComp, coneComponent_add, coneComponent_add, map_add,
      coneComponent_ofComp, coneComponent_ofComp]

theorem coneComponent_ringHomOfComp {D : ℕ} (hD : coneCompletion_Bound 𝒜 D) (T : ℕ → H →+ H)
    (hT : ∀ a x, x ∈ 𝒜 a → T a x ∈ 𝒜 a)
    (hmul : ∀ b c x y, x ∈ 𝒜 b → y ∈ 𝒜 c → T (b + c) (x * y) = T b x * T c y)
    (hone : T 0 1 = 1) (a : ℕ) (h : coneCompletion 𝒜) :
    coneComponent 𝒜 a (coneCompletion_ringHomOfComp hD T hT hmul hone h) =
      T a (coneComponent 𝒜 a h) :=
  coneComponent_ofComp hD _ (fun a => hT a _ (coneComponent_mem a h)) a

def coneCompletion_ringEquivOfComp {D : ℕ} (hD : coneCompletion_Bound 𝒜 D) (T T' : ℕ → H →+ H)
    (hT : ∀ a x, x ∈ 𝒜 a → T a x ∈ 𝒜 a) (hT' : ∀ a x, x ∈ 𝒜 a → T' a x ∈ 𝒜 a)
    (hmul : ∀ b c x y, x ∈ 𝒜 b → y ∈ 𝒜 c → T (b + c) (x * y) = T b x * T c y)
    (hmul' : ∀ b c x y, x ∈ 𝒜 b → y ∈ 𝒜 c → T' (b + c) (x * y) = T' b x * T' c y)
    (hone : T 0 1 = 1) (hone' : T' 0 1 = 1) (hTT' : ∀ a x, x ∈ 𝒜 a → T a (T' a x) = x)
    (hT'T : ∀ a x, x ∈ 𝒜 a → T' a (T a x) = x) : coneCompletion 𝒜 ≃+* coneCompletion 𝒜 :=
  RingEquiv.ofRingHom (coneCompletion_ringHomOfComp hD T hT hmul hone)
    (coneCompletion_ringHomOfComp hD T' hT' hmul' hone')
    (RingHom.ext fun h => coneComponent_ext_of_bound hD fun a => by
      simp only [RingHom.comp_apply, RingHom.id_apply, coneComponent_ringHomOfComp]
      exact hTT' a _ (coneComponent_mem a h))
    (RingHom.ext fun h => coneComponent_ext_of_bound hD fun a => by
      simp only [RingHom.comp_apply, RingHom.id_apply, coneComponent_ringHomOfComp]
      exact hT'T a _ (coneComponent_mem a h))

theorem coneComponent_ringEquivOfComp {D : ℕ} (hD : coneCompletion_Bound 𝒜 D) (T T' : ℕ → H →+ H)
    (hT : ∀ a x, x ∈ 𝒜 a → T a x ∈ 𝒜 a) (hT' : ∀ a x, x ∈ 𝒜 a → T' a x ∈ 𝒜 a)
    (hmul : ∀ b c x y, x ∈ 𝒜 b → y ∈ 𝒜 c → T (b + c) (x * y) = T b x * T c y)
    (hmul' : ∀ b c x y, x ∈ 𝒜 b → y ∈ 𝒜 c → T' (b + c) (x * y) = T' b x * T' c y)
    (hone : T 0 1 = 1) (hone' : T' 0 1 = 1) (hTT' : ∀ a x, x ∈ 𝒜 a → T a (T' a x) = x)
    (hT'T : ∀ a x, x ∈ 𝒜 a → T' a (T a x) = x) (a : ℕ) (h : coneCompletion 𝒜) :
    coneComponent 𝒜 a
        (coneCompletion_ringEquivOfComp hD T T' hT hT' hmul hmul' hone hone' hTT' hT'T h) =
      T a (coneComponent 𝒜 a h) :=
  coneComponent_ofComp hD _ (fun a => hT a _ (coneComponent_mem a h)) a

theorem coneCompletion_symm_mem (τ : H ≃+* H) (hτ : ∀ a, ∀ x ∈ 𝒜 a, τ x ∈ 𝒜 a) (a : ℕ) (x : H)
    (hx : x ∈ 𝒜 a) : τ.symm x ∈ 𝒜 a := by
  set y := τ.symm x with hy
  have hxy : τ y = x := by rw [hy, RingEquiv.apply_symm_apply]
  have hdec : ∀ b, b ≠ a → (DirectSum.decompose 𝒜 y b : H) = 0 := by
    intro b hb
    have h1 := coneCompletion_decompose_map τ.toAddMonoidHom (fun c z hz => hτ c z hz) y b
    change (DirectSum.decompose 𝒜 (τ y) b : H) = τ (DirectSum.decompose 𝒜 y b : H) at h1
    rw [hxy, DirectSum.decompose_of_mem_ne 𝒜 hx hb.symm] at h1
    exact (map_eq_zero_iff τ τ.injective).1 h1.symm
  have : y = (DirectSum.decompose 𝒜 y a : H) := by
    classical
    conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 y]
    rw [Finset.sum_eq_single a (fun b _ hb => hdec b hb)]
    intro ha
    rw [DFinsupp.notMem_support_iff.1 ha]
    simp
  rw [this]
  exact Submodule.coe_mem _

end ConeCompletionExtend

section ConeCompletionExtend2

theorem coneCompletion_extend_aut {D : ℕ} (hD : coneCompletion_Bound 𝒜 D) (τ : H ≃+* H)
    (hτ : ∀ a, ∀ x ∈ 𝒜 a, τ x ∈ 𝒜 a) :
    ∃ τ' : coneCompletion 𝒜 ≃+* coneCompletion 𝒜,
      (∀ x, τ' (algebraMap H _ x) = algebraMap H _ (τ x)) ∧
        ∀ a h, coneComponent 𝒜 a (τ' h) = τ (coneComponent 𝒜 a h) := by
  have hτ' := coneCompletion_symm_mem τ hτ
  refine ⟨coneCompletion_ringEquivOfComp hD (fun _ => τ.toAddMonoidHom)
    (fun _ => τ.symm.toAddMonoidHom) (fun a x hx => hτ a x hx) (fun a x hx => hτ' a x hx)
    (fun _ _ x y _ _ => map_mul τ x y) (fun _ _ x y _ _ => map_mul τ.symm x y) (map_one τ)
    (map_one τ.symm) (fun _ x _ => τ.apply_symm_apply x) (fun _ x _ => τ.symm_apply_apply x),
    fun x => ?_, fun a h => coneComponent_ringEquivOfComp hD _ _ _ _ _ _ _ _ _ _ a h⟩
  refine coneComponent_ext_of_bound hD fun a => ?_
  refine (coneComponent_ringEquivOfComp hD _ _ _ _ _ _ _ _ _ _ a _).trans ?_
  rw [coneComponent_algebraMap, coneComponent_algebraMap]
  exact (coneCompletion_decompose_map τ.toAddMonoidHom (fun c z hz => hτ c z hz) x a).symm

theorem coneCompletion_extend_scale {D : ℕ} (hD : coneCompletion_Bound 𝒜 D) (t : Aˣ) :
    ∃ τ' : coneCompletion 𝒜 ≃+* coneCompletion 𝒜,
      ∀ a h, coneComponent 𝒜 a (τ' h) = ((t : A) ^ a) • coneComponent 𝒜 a h := by
  let T : Aˣ → ℕ → H →+ H := fun s a => DistribSMul.toAddMonoidHom H ((s : A) ^ a)
  have hT : ∀ s : Aˣ, ∀ a x, x ∈ 𝒜 a → T s a x ∈ 𝒜 a := fun s a x hx => Submodule.smul_mem _ _ hx
  have hmul : ∀ s : Aˣ, ∀ b c x y, x ∈ 𝒜 b → y ∈ 𝒜 c → T s (b + c) (x * y) = T s b x * T s c y :=
    fun s b c x y _ _ => by
      simp only [T, DistribSMul.toAddMonoidHom_apply]
      rw [smul_mul_smul_comm, ← pow_add]
  have hone : ∀ s : Aˣ, T s 0 1 = 1 := fun s => by
    simp only [T, DistribSMul.toAddMonoidHom_apply, pow_zero, one_smul]
  have hinv : ∀ s : Aˣ, ∀ a x, x ∈ 𝒜 a → T s a (T s⁻¹ a x) = x := fun s a x _ => by
    simp only [T, DistribSMul.toAddMonoidHom_apply]
    rw [smul_smul, ← mul_pow, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_pow, one_smul]
  refine ⟨coneCompletion_ringEquivOfComp hD (T t) (T t⁻¹) (hT t) (hT t⁻¹) (hmul t) (hmul t⁻¹)
    (hone t) (hone t⁻¹) (hinv t) (fun a x hx => by simpa using hinv t⁻¹ a x hx), fun a h => ?_⟩
  rw [coneComponent_ringEquivOfComp]
  rfl

end ConeCompletionExtend2

section ConeCompletionTail

theorem coneComponent_mul_algebraMap_of_mem {d : ℕ} {f : H} (hf : f ∈ 𝒜 d) (h : coneCompletion 𝒜)
    (b : ℕ) : coneComponent 𝒜 b (h * algebraMap H (coneCompletion 𝒜) f) =
      if d ≤ b then coneComponent 𝒜 (b - d) h * f else 0 := by
  rw [coneComponent_mul]
  split_ifs with hdb
  · rw [Finset.sum_eq_single (b - d)]
    · rw [coneComponent_algebraMap, Nat.sub_sub_self hdb, DirectSum.decompose_of_mem_same 𝒜 hf]
    · intro e he hne
      have := Finset.mem_range.1 he
      rw [coneComponent_algebraMap, DirectSum.decompose_of_mem_ne 𝒜 hf (by omega), mul_zero]
    · intro hn; exact absurd (Finset.mem_range.2 (by omega)) hn
  · refine Finset.sum_eq_zero fun e he => ?_
    have := Finset.mem_range.1 he
    rw [coneComponent_algebraMap, DirectSum.decompose_of_mem_ne 𝒜 hf (by omega), mul_zero]

theorem coneComponent_algebraMap_of_mem {a b : ℕ} {x : H} (hx : x ∈ 𝒜 a) :
    coneComponent 𝒜 b (algebraMap H (coneCompletion 𝒜) x) = if a = b then x else 0 := by
  rw [coneComponent_algebraMap]
  split_ifs with hab
  · subst hab; exact DirectSum.decompose_of_mem_same 𝒜 hx
  · exact DirectSum.decompose_of_mem_ne 𝒜 hx hab

def coneCompletion_trunc (N : ℕ) (h : coneCompletion 𝒜) : coneCompletion 𝒜 :=
  ∑ b ∈ Finset.range N, algebraMap H (coneCompletion 𝒜) (coneComponent 𝒜 b h)

theorem coneComponent_trunc (N c : ℕ) (h : coneCompletion 𝒜) :
    coneComponent 𝒜 c (coneCompletion_trunc N h) = if c < N then coneComponent 𝒜 c h else 0 := by
  unfold coneCompletion_trunc
  rw [coneComponent_sum]
  simp_rw [coneComponent_algebraMap_of_mem (coneComponent_mem _ h)]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_range]

theorem coneComponent_sub_trunc (N c : ℕ) (h : coneCompletion 𝒜) :
    coneComponent 𝒜 c (h - coneCompletion_trunc N h) = if c < N then 0 else coneComponent 𝒜 c h := by
  rw [coneComponent_sub, coneComponent_trunc]
  split_ifs <;> simp

theorem coneCompletion_mem_pow_of_low {s : Finset H} {d : H → ℕ}
    (hs : ∀ f ∈ s, f ∈ 𝒜 (d f) ∧ 0 < d f)
    (hI : (HomogeneousIdeal.irrelevant 𝒜).toIdeal = Ideal.span s) {D : ℕ} (hD1 : 0 < D)
    (hD : ∀ f ∈ s, d f ≤ D) (m : ℕ) :
    ∀ g : coneCompletion 𝒜, (∀ b < m * D, coneComponent 𝒜 b g = 0) →
      g ∈ ((HomogeneousIdeal.irrelevant 𝒜).toIdeal.map (algebraMap H (coneCompletion 𝒜))) ^ m := by
  classical
  have hB := coneCompletion_bound_of_gens hs hI hD1 hD
  induction m with
  | zero => intro g _; simp
  | succ m ih =>
    intro g hg
    have hex : ∀ b, (m + 1) * D ≤ b → ∃ c : H → H, (∀ f ∈ s, c f ∈ 𝒜 (b - d f) ∧
        (b < d f → c f = 0)) ∧ coneComponent 𝒜 b g = ∑ f ∈ s, c f * f := fun b hb =>
      coneCompletion_expand hs hI (lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos m) hD1) hb)
        (coneComponent_mem b g)
    let C : ℕ → H → H := fun b f => if hb : (m + 1) * D ≤ b then (hex b hb).choose f else 0
    have hCmem : ∀ f ∈ s, ∀ b, C b f ∈ 𝒜 (b - d f) := fun f hf b => by
      simp only [C]
      split_ifs with hb
      · exact ((hex b hb).choose_spec.1 f hf).1
      · exact zero_mem _
    have hClt : ∀ f ∈ s, ∀ b, b < d f → C b f = 0 := fun f hf b hbf => by
      simp only [C]
      split_ifs with hb
      · exact ((hex b hb).choose_spec.1 f hf).2 hbf
      · rfl
    have hCsum : ∀ b, coneComponent 𝒜 b g = ∑ f ∈ s, C b f * f := fun b => by
      simp only [C]
      split_ifs with hb
      · exact (hex b hb).choose_spec.2
      · simp only [zero_mul, Finset.sum_const_zero]
        exact hg b (by omega)
    let E : H → coneCompletion 𝒜 := fun f => if hf : f ∈ s then
      coneCompletion_ofComp hB (fun e => C (e + d f) f)
        (fun e => by simpa using hCmem f hf (e + d f)) else 0
    have hE : ∀ f ∈ s, ∀ e, coneComponent 𝒜 e (E f) = C (e + d f) f := fun f hf e => by
      simp only [E, dif_pos hf]
      exact coneComponent_ofComp hB _ _ e
    have hg' : g = ∑ f ∈ s.attach, E f * algebraMap H (coneCompletion 𝒜) f := by
      refine coneComponent_ext_of_bound hB fun b => ?_
      rw [coneComponent_sum, hCsum b, ← Finset.sum_attach s]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [coneComponent_mul_algebraMap_of_mem (hs f f.2).1]
      split_ifs with hdb
      · rw [hE f f.2, Nat.sub_add_cancel hdb]
      · rw [hClt f f.2 b (by omega), zero_mul]
    rw [hg', pow_succ]
    refine Ideal.sum_mem _ fun f _ => Ideal.mul_mem_mul ?_ ?_
    · refine ih _ fun e he => ?_
      rw [hE f f.2]
      simp only [C]
      rw [dif_neg]
      have := hD f f.2
      rw [Nat.succ_mul]
      omega
    · refine Ideal.mem_map_of_mem _ ?_
      rw [hI]
      exact Ideal.subset_span f.2

end ConeCompletionTail

section ConeCompletionPsi

variable {σ : Type} [Fintype σ] {deg : σ → ℕ} {φ : MvPolynomial σ A →ₐ[A] H}

theorem coneCompletion_map_monomial_mem (h𝒜 : IsConeCompletionData 𝒜 deg φ) (x : σ →₀ ℕ) (c : A) :
    φ (MvPolynomial.monomial x c) ∈ 𝒜 (Finsupp.weight deg x) := by
  rw [MvPolynomial.aeval_unique φ, MvPolynomial.aeval_monomial]
  have h1 := SetLike.prod_pow_mem_graded 𝒜 deg (fun z => φ (MvPolynomial.X z)) x
    (F := x.support) (fun z _ => h𝒜.map_X z)
  have h2 := SetLike.mul_mem_graded (SetLike.algebraMap_mem_graded 𝒜 c) h1
  rw [zero_add] at h2
  convert h2 using 2 <;> simp [Finsupp.weight_apply, Finsupp.sum, Finsupp.prod]

theorem coneCompletion_decompose_map_poly (h𝒜 : IsConeCompletionData 𝒜 deg φ)
    (p : MvPolynomial σ A) (a : ℕ) :
    (DirectSum.decompose 𝒜 (φ p) a : H) = φ (MvPolynomial.weightedHomogeneousComponent deg a p) := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum p]
  rw [map_sum, coneCompletion_decompose_sum, MvPolynomial.weightedHomogeneousComponent_apply,
    map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs with hx
  · rw [← hx]
    exact DirectSum.decompose_of_mem_same 𝒜 (coneCompletion_map_monomial_mem h𝒜 x _)
  · exact DirectSum.decompose_of_mem_ne 𝒜 (coneCompletion_map_monomial_mem h𝒜 x _) hx

theorem coneCompletion_varsPow_le (h𝒜 : IsConeCompletionData 𝒜 deg φ) (n : ℕ) :
    MvPolynomial.idealOfVars σ A ^ n ≤
      ((HomogeneousIdeal.irrelevant 𝒜).toIdeal ^ n).comap φ.toRingHom := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
  refine Ideal.pow_right_mono ?_ n
  rw [Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
  rw [SetLike.mem_coe, coneCompletion_mem_irrelevant_iff]
  exact DirectSum.decompose_of_mem_ne 𝒜 (h𝒜.map_X z) (h𝒜.deg_pos z).ne'

def coneCompletion_psiAux (h𝒜 : IsConeCompletionData 𝒜 deg φ) (n : ℕ) :
    MvPowerSeries σ A →+* H ⧸ (HomogeneousIdeal.irrelevant 𝒜).toIdeal ^ n :=
  (Ideal.quotientMap _ φ.toRingHom (coneCompletion_varsPow_le h𝒜 n)).comp
    (MvPowerSeries.truncTotalAlgHom σ A n).toRingHom

theorem coneCompletion_psiAux_apply (h𝒜 : IsConeCompletionData 𝒜 deg φ) (n : ℕ)
    (r : MvPowerSeries σ A) :
    coneCompletion_psiAux h𝒜 n r = Ideal.Quotient.mk _ (φ (MvPowerSeries.truncTotal n r)) :=
  rfl

def coneCompletion_psi (h𝒜 : IsConeCompletionData 𝒜 deg φ) :
    MvPowerSeries σ A →+* coneCompletion 𝒜 :=
  AdicCompletion.liftRingHom _ (coneCompletion_psiAux h𝒜) fun {m n} hle => by
    ext r
    rw [RingHom.comp_apply, coneCompletion_psiAux_apply, coneCompletion_psiAux_apply,
      Ideal.Quotient.factor_mk, Ideal.Quotient.eq, ← map_sub]
    exact coneCompletion_varsPow_le h𝒜 m
      (MvPowerSeries.truncTotal_sub_truncTotal_mem_pow_idealOfVars hle le_rfl r)

theorem coneCompletion_psi_val (h𝒜 : IsConeCompletionData 𝒜 deg φ) (r : MvPowerSeries σ A)
    (n : ℕ) : (coneCompletion_psi h𝒜 r).val n =
      Submodule.Quotient.mk (φ (MvPowerSeries.truncTotal n r)) :=
  rfl

end ConeCompletionPsi

section ConeCompletionPsi2

variable {σ : Type} [Fintype σ] {deg : σ → ℕ} {φ : MvPolynomial σ A →ₐ[A] H}

theorem coneCompletion_psi_coe (h𝒜 : IsConeCompletionData 𝒜 deg φ) :
    (coneCompletion_psi h𝒜).comp (MvPolynomial.coeToMvPowerSeries.ringHom) =
      (algebraMap H (coneCompletion 𝒜)).comp φ.toRingHom := by
  refine RingHom.ext fun p => ?_
  refine AdicCompletion.ext fun n => ?_
  rw [RingHom.comp_apply, RingHom.comp_apply, coneCompletion_psi_val,
    AdicCompletion.algebraMap_apply]
  change _ = Submodule.Quotient.mk (φ p)
  rw [Submodule.Quotient.eq, coneCompletion_smul_top, ← map_sub]
  refine coneCompletion_varsPow_le h𝒜 n ?_
  refine (MvPolynomial.mem_pow_idealOfVars_iff' ..).mpr fun x hx => ?_
  simp [MvPowerSeries.coeff_truncTotal _ hx]

theorem coneCompletion_degree_le_weight (h𝒜 : IsConeCompletionData 𝒜 deg φ) (x : σ →₀ ℕ) :
    x.degree ≤ Finsupp.weight deg x := by
  rw [Finsupp.degree_apply, Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_le_sum fun z _ => by
    rw [smul_eq_mul]; exact Nat.le_mul_of_pos_right _ (h𝒜.deg_pos z)

theorem coneCompletion_coeff_comp (h𝒜 : IsConeCompletionData 𝒜 deg φ) (r : MvPowerSeries σ A)
    (c : ℕ) (x : σ →₀ ℕ) :
    MvPolynomial.coeff x (MvPolynomial.weightedHomogeneousComponent deg c
      (MvPowerSeries.truncTotal (c + 1) r)) = if Finsupp.weight deg x = c then
        MvPowerSeries.coeff x r else 0 := by
  classical
  rw [MvPolynomial.coeff_weightedHomogeneousComponent, MvPowerSeries.coeff_truncTotal_eq_ite]
  split_ifs with h1 h2 <;> try rfl
  exact absurd (lt_of_le_of_lt (coneCompletion_degree_le_weight h𝒜 x) (by omega)) h2

theorem coneComponent_psi (h𝒜 : IsConeCompletionData 𝒜 deg φ) (r : MvPowerSeries σ A) (a : ℕ) :
    coneComponent 𝒜 a (coneCompletion_psi h𝒜 r) =
      φ (MvPolynomial.weightedHomogeneousComponent deg a (MvPowerSeries.truncTotal (a + 1) r)) := by
  rw [coneComponent_eq_of_mk 𝒜 (Nat.lt_succ_self a) _ _ (coneCompletion_psi_val h𝒜 r (a + 1)),
    coneCompletion_decompose_map_poly h𝒜]

theorem coneCompletion_map_nonzerodivisor (h𝒜 : IsConeCompletionData 𝒜 deg φ)
    {p : MvPolynomial σ A} (hp : p ≠ 0) {y : H} (hy : φ p * y = 0) : y = 0 := by
  by_contra hy0
  have hred := h𝒜.reduced
  have hnil : y ∉ nilradical H := fun h => hy0 (IsNilpotent.eq_zero h)
  rw [nilradical_eq_sInf] at hnil
  simp only [Submodule.mem_sInf, Set.mem_ofPred_eq, not_forall] at hnil
  obtain ⟨Q, hQ, hyQ⟩ := hnil
  have hQp : Ideal.IsPrime (Q : Ideal H) := hQ
  obtain ⟨Q', hQ', hQ'Q⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal H) ≤ Q)
  have hQ'p : Q'.IsPrime := hQ'.1.1
  have hyQ' : y ∉ Q' := fun h => hyQ (hQ'Q h)
  have hpQ' : φ p ∈ Q' := by
    rcases Ideal.IsPrime.mem_or_mem hQ'p (show φ p * y ∈ Q' by rw [hy]; exact Q'.zero_mem) with h | h
    · exact h
    · exact absurd h hyQ'
  have := h𝒜.minimalPrimes_comap Q' hQ'
  have hp' : p ∈ Q'.comap φ.toRingHom := hpQ'
  rw [this, Ideal.mem_bot] at hp'
  exact hp hp'

end ConeCompletionPsi2

section ConeCompletionPsi3

variable {σ : Type} [Fintype σ] {deg : σ → ℕ} {φ : MvPolynomial σ A →ₐ[A] H}

theorem coneCompletion_psi_torsionFree [IsNoetherianRing A] (h𝒜 : IsConeCompletionData 𝒜 deg φ)
    (r : MvPowerSeries σ A) (h : coneCompletion 𝒜) (hr : r ≠ 0)
    (hrh : coneCompletion_psi h𝒜 r * h = 0) : h = 0 := by
  classical
  have := coneCompletion_isNoetherianRing_of_data h𝒜
  obtain ⟨D, hD⟩ := coneCompletion_exists_bound (𝒜 := 𝒜)
  by_contra hh
  have hex : ∃ a, coneComponent 𝒜 a h ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    exact hh (coneComponent_eq_zero_of_bound hD hall)
  have hexr : ∃ c, ∃ x, Finsupp.weight deg x = c ∧ MvPowerSeries.coeff x r ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_and, not_not] at hall
    exact hr (MvPowerSeries.ext fun x => by simpa using hall _ x rfl)
  have hlow_h : ∀ b < Nat.find hex, coneComponent 𝒜 b h = 0 := fun b hb =>
    not_not.1 (Nat.find_min hex hb)
  have hlow_r : ∀ b < Nat.find hexr, coneComponent 𝒜 b (coneCompletion_psi h𝒜 r) = 0 := by
    intro b hb
    rw [coneComponent_psi]
    convert map_zero φ
    ext x
    rw [coneCompletion_coeff_comp h𝒜, MvPolynomial.coeff_zero_apply]
    split_ifs with hx
    · have := Nat.find_min hexr hb
      simp only [not_exists, not_and, not_not] at this
      exact this x hx
    · rfl
  have key := (coneComponent_mul_of_low hlow_r hlow_h).2
  rw [hrh, coneComponent_zero, coneComponent_psi] at key
  have hP : MvPolynomial.weightedHomogeneousComponent deg (Nat.find hexr)
      (MvPowerSeries.truncTotal (Nat.find hexr + 1) r) ≠ 0 := by
    obtain ⟨x, hxw, hxr⟩ := Nat.find_spec hexr
    intro h0
    have := congrArg (MvPolynomial.coeff x) h0
    rw [coneCompletion_coeff_comp h𝒜, if_pos hxw, MvPolynomial.coeff_zero_apply] at this
    exact hxr this
  exact Nat.find_spec hex (coneCompletion_map_nonzerodivisor h𝒜 hP key.symm)

theorem coneCompletion_exists_gensP (h𝒜 : IsConeCompletionData 𝒜 deg φ) :
    ∃ T : Finset (H × ℕ), ∀ x : H, ∃ p : H × ℕ → MvPolynomial σ A,
      x = ∑ t ∈ T, φ (p t) * (DirectSum.decompose 𝒜 t.1 t.2 : H) := by
  classical
  let := φ.toRingHom.toAlgebra
  have hfin : Module.Finite (MvPolynomial σ A) H := h𝒜.finite
  obtain ⟨s, hs⟩ := hfin.fg_top
  refine ⟨s ×ˢ Finset.range (s.sup fun y => (DirectSum.decompose 𝒜 y).support.sup id + 1),
    fun x => ?_⟩
  have hx : x ∈ Submodule.span (MvPolynomial σ A) (s : Set H) := hs ▸ Submodule.mem_top
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 hx
  refine ⟨fun t => f t.1, ?_⟩
  rw [Finset.sum_product]
  conv_lhs => rw [← hf]
  refine Finset.sum_congr rfl fun y hy => ?_
  dsimp only
  rw [← Finset.mul_sum, Algebra.smul_def, RingHom.algebraMap_toAlgebra]
  congr 1
  conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 y]
  refine Finset.sum_subset (fun a ha => Finset.mem_range.2 ?_) fun a _ ha => ?_
  · have h1 : a ≤ (DirectSum.decompose 𝒜 y).support.sup id := Finset.le_sup (f := id) ha
    have h2 := Finset.le_sup (f := fun y => (DirectSum.decompose 𝒜 y).support.sup id + 1) hy
    simp only at h2
    omega
  · rw [DFinsupp.notMem_support_iff.1 ha]
    simp

theorem coneCompletion_expandP (h𝒜 : IsConeCompletionData 𝒜 deg φ) {T : Finset (H × ℕ)}
    (hT : ∀ x : H, ∃ p : H × ℕ → MvPolynomial σ A,
      x = ∑ t ∈ T, φ (p t) * (DirectSum.decompose 𝒜 t.1 t.2 : H)) {b : ℕ} {x : H}
    (hx : x ∈ 𝒜 b) : ∃ p : H × ℕ → MvPolynomial σ A,
      x = ∑ t ∈ T, φ (if t.2 ≤ b then MvPolynomial.weightedHomogeneousComponent deg (b - t.2) (p t)
        else 0) * (DirectSum.decompose 𝒜 t.1 t.2 : H) := by
  classical
  obtain ⟨p, hp⟩ := hT x
  refine ⟨p, ?_⟩
  conv_lhs => rw [← DirectSum.decompose_of_mem_same 𝒜 hx, hp]
  rw [coneCompletion_decompose_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [DirectSum.coe_decompose_mul_of_right_mem 𝒜 b (Submodule.coe_mem _)]
  split_ifs
  · rw [coneCompletion_decompose_map_poly h𝒜]
  · rw [map_zero, zero_mul]

theorem coneCompletion_psi_finite [IsNoetherianRing A] (h𝒜 : IsConeCompletionData 𝒜 deg φ) :
    (coneCompletion_psi h𝒜).Finite := by
  classical
  have := coneCompletion_isNoetherianRing_of_data h𝒜
  obtain ⟨D, hD⟩ := coneCompletion_exists_bound (𝒜 := 𝒜)
  obtain ⟨T, hT⟩ := coneCompletion_exists_gensP h𝒜
  let := (coneCompletion_psi h𝒜).toAlgebra
  refine ⟨⟨T.image fun t => algebraMap H (coneCompletion 𝒜) (DirectSum.decompose 𝒜 t.1 t.2 : H),
    eq_top_iff.2 fun h _ => ?_⟩⟩
  choose p hp using fun b => coneCompletion_expandP h𝒜 hT (coneComponent_mem b h)
  let R : H × ℕ → MvPowerSeries σ A := fun t x => MvPolynomial.coeff x
    (MvPolynomial.weightedHomogeneousComponent deg (Finsupp.weight deg x)
      (p (Finsupp.weight deg x + t.2) t))
  have hR : ∀ t c, MvPolynomial.weightedHomogeneousComponent deg c
      (MvPowerSeries.truncTotal (c + 1) (R t)) =
        MvPolynomial.weightedHomogeneousComponent deg c (p (c + t.2) t) := by
    intro t c
    refine MvPolynomial.ext _ _ fun x => ?_
    rw [coneCompletion_coeff_comp h𝒜, MvPolynomial.coeff_weightedHomogeneousComponent]
    split_ifs with hx
    · subst hx
      change MvPolynomial.coeff x (MvPolynomial.weightedHomogeneousComponent deg
        (Finsupp.weight deg x) (p (Finsupp.weight deg x + t.2) t)) = _
      rw [MvPolynomial.coeff_weightedHomogeneousComponent, if_pos rfl]
    · rfl
  have hh : h = ∑ t ∈ T, coneCompletion_psi h𝒜 (R t) *
      algebraMap H (coneCompletion 𝒜) (DirectSum.decompose 𝒜 t.1 t.2 : H) := by
    refine coneComponent_ext_of_bound hD fun b => ?_
    rw [coneComponent_sum, hp b]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [coneComponent_mul_algebraMap_of_mem (Submodule.coe_mem _)]
    split_ifs with htb
    · rw [coneComponent_psi, hR, Nat.sub_add_cancel htb]
    · rw [map_zero, zero_mul]
  rw [hh]
  refine Submodule.sum_mem _ fun t ht => ?_
  rw [← RingHom.algebraMap_toAlgebra (coneCompletion_psi h𝒜), ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem _ ht))

theorem coneCompletion_isNoetherianRing [IsNoetherianRing A] (h𝒜 : IsConeCompletionData 𝒜 deg φ) :
    IsNoetherianRing (coneCompletion 𝒜) := by
  let := (coneCompletion_psi h𝒜).toAlgebra
  have : Algebra.FiniteType (MvPowerSeries σ A) (coneCompletion 𝒜) :=
    (coneCompletion_psi_finite h𝒜).finiteType
  exact Algebra.FiniteType.isNoetherianRing (MvPowerSeries σ A) _

end ConeCompletionPsi3

section ConeCompletionLocal

theorem coneComponent_zero_mul (h h' : coneCompletion 𝒜) :
    coneComponent 𝒜 0 (h * h') = coneComponent 𝒜 0 h * coneComponent 𝒜 0 h' := by
  rw [coneComponent_mul]
  simp

theorem coneComponent_zero_one : coneComponent 𝒜 0 (1 : coneCompletion 𝒜) = 1 := by
  rw [coneComponent_one, DirectSum.decompose_of_mem_same 𝒜 SetLike.GradedOne.one_mem]

theorem coneCompletion_mem_map_of_zero [IsNoetherianRing H] {g : coneCompletion 𝒜}
    (hg : coneComponent 𝒜 0 g = 0) :
    g ∈ (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map (algebraMap H (coneCompletion 𝒜)) := by
  obtain ⟨s, d, hs, hI⟩ := coneCompletion_exists_gens (𝒜 := 𝒜)
  set D := s.sup d + 1
  have hD1 : 0 < D := Nat.succ_pos _
  have hD : ∀ f ∈ s, d f ≤ D := fun f hf => Nat.le_succ_of_le (Finset.le_sup hf)
  have htail := coneCompletion_mem_pow_of_low hs hI hD1 hD 1 (g - coneCompletion_trunc D g)
    fun b hb => by rw [coneComponent_sub_trunc, if_pos (by omega)]
  rw [pow_one] at htail
  rw [← sub_add_cancel g (coneCompletion_trunc D g)]
  refine Ideal.add_mem _ htail (Ideal.sum_mem _ fun b _ => Ideal.mem_map_of_mem _ ?_)
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [hg]; exact zero_mem _
  · rw [coneCompletion_mem_irrelevant_iff,
      DirectSum.decompose_of_mem_ne 𝒜 (coneComponent_mem b g) hb.ne']

theorem coneCompletion_le_jacobson [IsNoetherianRing H] :
    (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map (algebraMap H (coneCompletion 𝒜)) ≤
      (⊥ : Ideal (coneCompletion 𝒜)).jacobson := by
  have := AdicCompletion.isAdicComplete_self (HomogeneousIdeal.irrelevant 𝒜).toIdeal
    (Ideal.fg_of_isNoetherianRing _)
  exact IsAdicComplete.le_jacobson_bot _

theorem coneCompletion_isUnit_of [IsNoetherianRing H] {h : coneCompletion 𝒜} {c : A}
    (hc : IsUnit c) (h0 : coneComponent 𝒜 0 h = algebraMap A H c) : IsUnit h := by
  set u := algebraMap H (coneCompletion 𝒜) (algebraMap A H c)
  obtain ⟨v, hv⟩ := (hc.map (algebraMap A H)).map (algebraMap H (coneCompletion 𝒜))
  have hk : h - u ∈ (⊥ : Ideal (coneCompletion 𝒜)).jacobson := by
    refine coneCompletion_le_jacobson (coneCompletion_mem_map_of_zero ?_)
    rw [coneComponent_sub, h0, coneComponent_algebraMap,
      DirectSum.decompose_of_mem_same 𝒜 (SetLike.algebraMap_mem_graded 𝒜 c), sub_self]
  have hunit := Ideal.mem_jacobson_bot.1 hk (↑v⁻¹)
  have : h = ↑v * ((h - u) * ↑v⁻¹ + 1) := by
    rw [mul_add, mul_one, mul_comm, mul_assoc, Units.inv_mul, mul_one, hv, sub_add_cancel]
  rw [this]
  exact v.isUnit.mul hunit

theorem coneCompletion_isUnit_iff [IsNoetherianRing H] (hzero : ∀ h ∈ 𝒜 0, ∃ c : A, algebraMap A H c = h)
    (hinj : Function.Injective (algebraMap A H)) {h : coneCompletion 𝒜} {c : A}
    (h0 : coneComponent 𝒜 0 h = algebraMap A H c) : IsUnit h ↔ IsUnit c := by
  refine ⟨fun hu => ?_, fun hc => coneCompletion_isUnit_of hc h0⟩
  obtain ⟨v, rfl⟩ := hu
  obtain ⟨c', hc'⟩ := hzero _ (coneComponent_mem 0 (↑v⁻¹ : coneCompletion 𝒜))
  have := coneComponent_zero_mul (𝒜 := 𝒜) (v : coneCompletion 𝒜) ↑v⁻¹
  rw [Units.mul_inv, coneComponent_zero_one, h0, ← hc', ← map_mul, ← map_one (algebraMap A H)] at this
  exact IsUnit.of_mul_eq_one c' (hinj this).symm

end ConeCompletionLocal

section ConeCompletionLocal2

variable {σ : Type} [Fintype σ] {deg : σ → ℕ} {φ : MvPolynomial σ A →ₐ[A] H}

theorem coneCompletion_isLocalRing [IsLocalRing A] [IsNoetherianRing A]
    (h𝒜 : IsConeCompletionData 𝒜 deg φ) : IsLocalRing (coneCompletion 𝒜) := by
  have := coneCompletion_isNoetherianRing_of_data h𝒜
  have : Nontrivial H := h𝒜.injective.nontrivial
  have : Nontrivial (coneCompletion 𝒜) :=
    (coneCompletion_algebraMap_injective (𝒜 := 𝒜)).nontrivial
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun h => ?_
  obtain ⟨c, hc⟩ := h𝒜.zero_eq _ (coneComponent_mem 0 h)
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self c with h1 | h1
  · exact Or.inl (coneCompletion_isUnit_of h1 hc.symm)
  · refine Or.inr (coneCompletion_isUnit_of h1 ?_)
    rw [coneComponent_sub, coneComponent_zero_one, ← hc, map_sub, map_one]

end ConeCompletionLocal2

theorem coneCompletion_isPrecomplete_of_finite {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (I : Ideal R) [IsPrecomplete I R] [Module.Finite R M] : IsPrecomplete I M := by
  rw [← AdicCompletion.of_surjective_iff]
  intro y
  obtain ⟨t, rfl⟩ := AdicCompletion.ofTensorProduct_surjective_of_finite I M y
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, by rw [map_zero, map_zero]⟩
  | tmul r x =>
    obtain ⟨a, rfl⟩ := AdicCompletion.of_surjective I R r
    refine ⟨a • x, ?_⟩
    rw [AdicCompletion.ofTensorProduct_tmul, map_smul,
      ← algebraMap_smul (AdicCompletion I R) a (AdicCompletion.of I M x),
      AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  | add t t' ht ht' =>
    obtain ⟨x, hx⟩ := ht
    obtain ⟨x', hx'⟩ := ht'
    exact ⟨x + x', by rw [map_add, hx, hx', map_add]⟩

section ConeCompletionComplete

theorem coneCompletion_mem_smul_top_iff {N : Submodule A H} (J : Ideal A) (z : N) :
    z ∈ (J • ⊤ : Submodule A N) ↔ (z : H) ∈ J • N := by
  have e : J • N = (J • ⊤ : Submodule A N).map N.subtype := by
    rw [Submodule.map_smul'', Submodule.map_subtype_top]
  rw [e]
  constructor
  · intro hz
    exact Submodule.mem_map_of_mem hz
  · rintro ⟨w, hw, hwz⟩
    rwa [Subtype.ext hwz] at hw

theorem coneCompletion_mul_mem_smul {J : Ideal A} {e c : ℕ} {x y : H} (hx : x ∈ 𝒜 e)
    (hy : y ∈ J • 𝒜 c) : x * y ∈ J • 𝒜 (e + c) := by
  refine Submodule.smul_induction_on hy (fun j hj z hz => ?_) (fun y y' hy hy' => ?_)
  · rw [mul_smul_comm]
    exact Submodule.smul_mem_smul hj (SetLike.mul_mem_graded hx hz)
  · rw [mul_add]
    exact Submodule.add_mem _ hy hy'

theorem coneCompletion_mul_mem_smul₂ {J J' : Ideal A} {e c : ℕ} {x y : H} (hx : x ∈ J • 𝒜 e)
    (hy : y ∈ J' • 𝒜 c) : x * y ∈ (J * J') • 𝒜 (e + c) := by
  refine Submodule.smul_induction_on hx (fun j hj z hz => ?_) (fun x x' hx hx' => ?_)
  · rw [smul_mul_assoc, Submodule.mul_smul]
    exact Submodule.smul_mem_smul hj (coneCompletion_mul_mem_smul hz hy)
  · rw [add_mul]
    exact Submodule.add_mem _ hx hx'

variable (𝒜) in

def coneCompletion_filt (J : Ideal A) (n : ℕ) : Ideal (coneCompletion 𝒜) where
  carrier := {h | ∀ b, coneComponent 𝒜 b h ∈ J ^ (n - b) • 𝒜 b}
  add_mem' {x y} hx hy b := by
    rw [coneComponent_add]
    exact Submodule.add_mem _ (hx b) (hy b)
  zero_mem' b := by
    rw [coneComponent_zero]
    exact zero_mem _
  smul_mem' c y hy b := by
    rw [smul_eq_mul, coneComponent_mul]
    refine Submodule.sum_mem _ fun e he => ?_
    have he' := Finset.mem_range.1 he
    have := coneCompletion_mul_mem_smul (coneComponent_mem e c) (hy (b - e))
    rw [Nat.add_sub_cancel' (by omega)] at this
    exact Submodule.smul_mono_left (Ideal.pow_le_pow_right (by omega)) this

theorem coneCompletion_mem_filt {J : Ideal A} {n : ℕ} {h : coneCompletion 𝒜} :
    h ∈ coneCompletion_filt 𝒜 J n ↔ ∀ b, coneComponent 𝒜 b h ∈ J ^ (n - b) • 𝒜 b :=
  Iff.rfl

theorem coneCompletion_filt_mul (J : Ideal A) (i j : ℕ) :
    coneCompletion_filt 𝒜 J i * coneCompletion_filt 𝒜 J j ≤ coneCompletion_filt 𝒜 J (i + j) := by
  refine Ideal.mul_le.2 fun y hy y' hy' b => ?_
  rw [coneComponent_mul]
  refine Submodule.sum_mem _ fun e he => ?_
  have he' := Finset.mem_range.1 he
  have := coneCompletion_mul_mem_smul₂ (hy e) (hy' (b - e))
  rw [Nat.add_sub_cancel' (by omega), ← pow_add] at this
  exact Submodule.smul_mono_left (Ideal.pow_le_pow_right (by omega)) this

theorem coneCompletion_pow_le_filt (J : Ideal A) {K : Ideal (coneCompletion 𝒜)}
    (hK : K ≤ coneCompletion_filt 𝒜 J 1) (n : ℕ) : K ^ n ≤ coneCompletion_filt 𝒜 J n := by
  induction n with
  | zero =>
    intro h _ b
    rw [Nat.zero_sub, pow_zero, Ideal.one_eq_top, Submodule.top_smul]
    exact coneComponent_mem b h
  | succ n ih =>
    rw [pow_succ]
    exact (Ideal.mul_mono ih hK).trans (coneCompletion_filt_mul J n 1)

theorem coneCompletion_algebraMap_mem_map {J : Ideal A} {z : H} (hz : z ∈ (J • ⊤ : Submodule A H)) :
    algebraMap H (coneCompletion 𝒜) z ∈
      J.map ((algebraMap H (coneCompletion 𝒜)).comp (algebraMap A H)) := by
  refine Submodule.smul_induction_on hz (fun j hj w _ => ?_) (fun w w' hw hw' => ?_)
  · rw [Algebra.smul_def, map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hj)
  · rw [map_add]
    exact Ideal.add_mem _ hw hw'

end ConeCompletionComplete

section ConeCompletionComplete2

variable {σ : Type} [Fintype σ] {deg : σ → ℕ} {φ : MvPolynomial σ A →ₐ[A] H}

theorem coneCompletion_finite_component [IsNoetherianRing A] (h𝒜 : IsConeCompletionData 𝒜 deg φ)
    (b : ℕ) : Module.Finite A (𝒜 b) := by
  classical
  obtain ⟨T, hT⟩ := coneCompletion_exists_gensP h𝒜
  let S : Finset H := (T ×ˢ Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ : σ => b)).image
    fun q => φ (MvPolynomial.monomial q.2 1) * (DirectSum.decompose 𝒜 q.1.1 q.1.2 : H)
  refine Module.Finite.iff_fg.2 (Submodule.FG.of_le (Submodule.fg_span S.finite_toSet) ?_)
  intro x hx
  obtain ⟨p, hp⟩ := coneCompletion_expandP h𝒜 hT hx
  rw [hp]
  refine Submodule.sum_mem _ fun t ht => ?_
  split_ifs with htb
  · rw [MvPolynomial.weightedHomogeneousComponent_apply, map_sum, Finset.sum_mul]
    refine Submodule.sum_mem _ fun y hy => ?_
    have hyw := (Finset.mem_filter.1 hy).2
    have : φ (MvPolynomial.monomial y (MvPolynomial.coeff y (p t))) *
        (DirectSum.decompose 𝒜 t.1 t.2 : H) = MvPolynomial.coeff y (p t) •
          (φ (MvPolynomial.monomial y 1) * (DirectSum.decompose 𝒜 t.1 t.2 : H)) := by
      rw [← smul_mul_assoc, ← map_smul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [this]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine Finset.mem_image.2 ⟨(t, y), Finset.mem_product.2 ⟨ht, Finset.mem_Iic.2 ?_⟩, rfl⟩
    intro z
    change y z ≤ b
    have := Finsupp.le_weight deg (h𝒜.deg_pos z).ne' y
    omega
  · rw [map_zero, zero_mul]
    exact zero_mem _

theorem coneCompletion_maximalIdeal_le_filt [IsLocalRing A] [IsNoetherianRing A]
    (h𝒜 : IsConeCompletionData 𝒜 deg φ) [IsLocalRing (coneCompletion 𝒜)] :
    maximalIdeal (coneCompletion 𝒜) ≤ coneCompletion_filt 𝒜 (maximalIdeal A) 1 := by
  have := coneCompletion_isNoetherianRing_of_data h𝒜
  intro y hy b
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · obtain ⟨c, hc⟩ := h𝒜.zero_eq _ (coneComponent_mem 0 y)
    have hcm : c ∈ maximalIdeal A := fun hcu =>
      hy ((coneCompletion_isUnit_iff h𝒜.zero_eq h𝒜.injective hc.symm).2 hcu)
    rw [← hc, Algebra.algebraMap_eq_smul_one, Nat.sub_zero, pow_one]
    exact Submodule.smul_mem_smul hcm SetLike.GradedOne.one_mem
  · rw [show 1 - b = 0 by omega, pow_zero, Ideal.one_eq_top, Submodule.top_smul]
    exact coneComponent_mem b y

theorem coneCompletion_filt_le_pow [IsLocalRing A] [IsNoetherianRing A]
    (h𝒜 : IsConeCompletionData 𝒜 deg φ) [IsLocalRing (coneCompletion 𝒜)] :
    ∃ D, 0 < D ∧ ∀ n, coneCompletion_filt 𝒜 (maximalIdeal A) (n * D + n) ≤
      maximalIdeal (coneCompletion 𝒜) ^ n := by
  have := coneCompletion_isNoetherianRing_of_data h𝒜
  obtain ⟨s, d, hs, hI⟩ := coneCompletion_exists_gens (𝒜 := 𝒜)
  refine ⟨s.sup d + 1, Nat.succ_pos _, fun n y hy => ?_⟩
  set D := s.sup d + 1
  have hD : ∀ f ∈ s, d f ≤ D := fun f hf => Nat.le_succ_of_le (Finset.le_sup hf)
  have hKM : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map (algebraMap H (coneCompletion 𝒜)) ≤
      maximalIdeal (coneCompletion 𝒜) := by
    rw [← IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    exact coneCompletion_le_jacobson
  have htail := coneCompletion_mem_pow_of_low hs hI (Nat.succ_pos _) hD n
    (y - coneCompletion_trunc (n * D) y) fun b hb => by rw [coneComponent_sub_trunc, if_pos hb]
  rw [← sub_add_cancel y (coneCompletion_trunc (n * D) y)]
  refine Ideal.add_mem _ (Ideal.pow_right_mono hKM n htail) (Ideal.sum_mem _ fun b hb => ?_)
  have hb' := Finset.mem_range.1 hb
  have hmem : coneComponent 𝒜 b y ∈ ((maximalIdeal A) ^ n • ⊤ : Submodule A H) :=
    Submodule.smul_mono (Ideal.pow_le_pow_right (by omega)) le_top (hy b)
  have h1 := coneCompletion_algebraMap_mem_map (𝒜 := 𝒜) hmem
  rw [Ideal.map_pow] at h1
  refine Ideal.pow_right_mono ?_ n h1
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  rw [Ideal.mem_comap]
  intro hu
  refine ha ((coneCompletion_isUnit_iff h𝒜.zero_eq h𝒜.injective (h := algebraMap H _
    (algebraMap A H a)) ?_).1 hu)
  rw [coneComponent_algebraMap,
    DirectSum.decompose_of_mem_same 𝒜 (SetLike.algebraMap_mem_graded 𝒜 a)]

end ConeCompletionComplete2

section ConeCompletionComplete3

variable {σ : Type} [Fintype σ] {deg : σ → ℕ} {φ : MvPolynomial σ A →ₐ[A] H}

theorem coneCompletion_isAdicComplete [IsLocalRing A] [IsNoetherianRing A]
    [IsAdicComplete (maximalIdeal A) A] (h𝒜 : IsConeCompletionData 𝒜 deg φ)
    [IsLocalRing (coneCompletion 𝒜)] :
    IsAdicComplete (maximalIdeal (coneCompletion 𝒜)) (coneCompletion 𝒜) := by
  have := coneCompletion_isNoetherianRing h𝒜
  have hHaus : IsHausdorff (maximalIdeal (coneCompletion 𝒜)) (coneCompletion 𝒜) := inferInstance
  obtain ⟨D, hD0, hD⟩ := coneCompletion_filt_le_pow h𝒜
  have hHn := coneCompletion_isNoetherianRing_of_data h𝒜
  obtain ⟨D', hB⟩ := coneCompletion_exists_bound (𝒜 := 𝒜)
  have hM := coneCompletion_pow_le_filt (maximalIdeal A) (coneCompletion_maximalIdeal_le_filt h𝒜)
  refine { toIsHausdorff := hHaus, toIsPrecomplete := ?_ }
  rw [isPrecomplete_iff]
  intro x hx
  have hc : ∀ {m n}, m ≤ n → x m - x n ∈ maximalIdeal (coneCompletion 𝒜) ^ m := fun hmn => by
    have := hx hmn
    rwa [SModEq.sub_mem, coneCompletion_smul_top] at this
  have hprec : ∀ b, IsPrecomplete (maximalIdeal A) (𝒜 b) := fun b => by
    have := coneCompletion_finite_component h𝒜 b
    exact coneCompletion_isPrecomplete_of_finite _
  have hlim : ∀ b, ∃ L : 𝒜 b, ∀ k,
      (⟨coneComponent 𝒜 b (x (k + b)), coneComponent_mem b _⟩ : 𝒜 b) ≡ L
        [SMOD ((maximalIdeal A) ^ k • ⊤ : Submodule A (𝒜 b))] := fun b =>
    isPrecomplete_iff.1 (hprec b) _ fun {m n} hmn => by
      rw [SModEq.sub_mem, coneCompletion_mem_smul_top_iff, Submodule.coe_sub]
      have := hM (m + b) (hc (show m + b ≤ n + b by omega)) b
      rw [coneComponent_sub, Nat.add_sub_cancel] at this
      exact this
  choose L hL using hlim
  refine ⟨coneCompletion_ofComp hB (fun b => (L b : H)) (fun b => (L b).2), fun n => ?_⟩
  rw [SModEq.sub_mem, coneCompletion_smul_top]
  have h2 : x (n * D + n) - coneCompletion_ofComp hB (fun b => (L b : H)) (fun b => (L b).2) ∈
      coneCompletion_filt 𝒜 (maximalIdeal A) (n * D + n) := by
    intro b
    rw [coneComponent_sub, coneComponent_ofComp]
    rcases le_or_gt b (n * D + n) with hb | hb
    · have := hL b (n * D + n - b)
      rw [SModEq.sub_mem, coneCompletion_mem_smul_top_iff, Submodule.coe_sub] at this
      simp only [Nat.sub_add_cancel hb] at this
      exact this
    · rw [show n * D + n - b = 0 by omega, pow_zero, Ideal.one_eq_top, Submodule.top_smul]
      exact Submodule.sub_mem _ (coneComponent_mem b _) (L b).2
  have h1 := hc (show n ≤ n * D + n by omega)
  have := Ideal.add_mem _ h1 (hD n h2)
  rwa [sub_add_sub_cancel] at this

end ConeCompletionComplete3

section ConeCompletionStable

variable {σ : Type} [Fintype σ] {deg : σ → ℕ} {φ : MvPolynomial σ A →ₐ[A] H}

theorem coneCompletion_exists_distinct_units [IsLocalRing A] [Infinite (ResidueField A)] :
    ∃ t : ℕ → A, (∀ i, IsUnit (t i)) ∧ Function.Injective fun i => residue A (t i) := by
  have hinf : (Set.univ \ {0} : Set (ResidueField A)).Infinite :=
    Set.infinite_univ.sdiff (Set.finite_singleton 0)
  have : Infinite ↥(Set.univ \ {(0 : ResidueField A)}) := hinf.to_subtype
  let e := Infinite.natEmbedding ↥(Set.univ \ {(0 : ResidueField A)})
  choose t ht using fun i => IsLocalRing.residue_surjective (e i : ResidueField A)
  refine ⟨t, fun i => (IsLocalRing.residue_ne_zero_iff_isUnit _).1 ?_, fun i j hij => ?_⟩
  · rw [ht]
    exact (e i).2.2
  · simp only [ht] at hij
    exact e.injective (Subtype.ext hij)

theorem coneCompletion_exists_interpolation [IsLocalRing A] (t : ℕ → A)
    (ht : Function.Injective fun i => residue A (t i)) (N a : ℕ) (ha : a < N) :
    ∃ c : ℕ → A, ∀ b < N, ∑ i ∈ Finset.range N, c i * t i ^ b = if b = a then 1 else 0 := by
  classical
  let V := Matrix.vandermonde fun i : Fin N => t i
  have hdet : IsUnit V.transpose.det := by
    rw [Matrix.det_transpose, ← IsLocalRing.residue_ne_zero_iff_isUnit, Matrix.det_vandermonde,
      map_prod]
    refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.2 fun j hj => ?_
    rw [map_sub, sub_ne_zero]
    intro hji
    exact (Finset.mem_Ioi.1 hj).ne' (Fin.ext (ht hji))
  let c : Fin N → A := Matrix.mulVec V.transpose⁻¹ (Pi.single ⟨a, ha⟩ 1)
  have hc : Matrix.mulVec V.transpose c = Pi.single ⟨a, ha⟩ 1 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  refine ⟨fun i => if hi : i < N then c ⟨i, hi⟩ else 0, fun b hb => ?_⟩
  have := congrFun hc ⟨b, hb⟩
  rw [Finset.sum_range fun i => (if hi : i < N then c ⟨i, hi⟩ else 0) * t i ^ b]
  simp only [Fin.is_lt, dif_pos]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
    V] at this
  rw [Pi.single_apply] at this
  simp only [Fin.ext_iff] at this
  rw [← this]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem coneComponent_mem_of_stable_aux [IsLocalRing A] [IsNoetherianRing A]
    (h𝒜 : IsConeCompletionData 𝒜 deg φ) [Infinite (ResidueField A)] (J : Ideal (coneCompletion 𝒜))
    (hJ : ∀ t : Aˣ, ∀ h ∈ J, ∃ h' ∈ J, ∀ a,
      coneComponent 𝒜 a h' = ((t : A) ^ a) • coneComponent 𝒜 a h)
    {h : coneCompletion 𝒜} (hh : h ∈ J) (a : ℕ) :
    algebraMap H (coneCompletion 𝒜) (coneComponent 𝒜 a h) ∈ J := by
  classical
  have := coneCompletion_isNoetherianRing_of_data h𝒜
  have := coneCompletion_isNoetherianRing h𝒜
  obtain ⟨s, d, hs, hI⟩ := coneCompletion_exists_gens (𝒜 := 𝒜)
  set D := s.sup d + 1
  have hD : ∀ f ∈ s, d f ≤ D := fun f hf => Nat.le_succ_of_le (Finset.le_sup hf)
  obtain ⟨t, htu, htinj⟩ := coneCompletion_exists_distinct_units (A := A)
  choose h' hh'J hh'c using fun i => hJ (htu i).unit h hh
  have key : ∀ n, ∃ j ∈ J, algebraMap H (coneCompletion 𝒜) (coneComponent 𝒜 a h) - j ∈
      ((HomogeneousIdeal.irrelevant 𝒜).toIdeal.map (algebraMap H (coneCompletion 𝒜))) ^ n := by
    intro n
    obtain ⟨c, hc⟩ := coneCompletion_exists_interpolation t htinj (n * D + a + 1) a (by omega)
    refine ⟨∑ i ∈ Finset.range (n * D + a + 1),
      h' i * algebraMap H (coneCompletion 𝒜) (algebraMap A H (c i)),
      Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (hh'J i), ?_⟩
    refine coneCompletion_mem_pow_of_low hs hI (Nat.succ_pos _) hD n _ fun e he => ?_
    rw [coneComponent_sub, coneComponent_sum, coneComponent_algebraMap_of_mem (coneComponent_mem a h)]
    have hterm : ∀ i, coneComponent 𝒜 e (h' i * algebraMap H (coneCompletion 𝒜)
        (algebraMap A H (c i))) = (c i * t i ^ e) • coneComponent 𝒜 e h := fun i => by
      rw [coneComponent_mul_algebraMap_of_mem (SetLike.algebraMap_mem_graded 𝒜 (c i)),
        if_pos (Nat.zero_le e), Nat.sub_zero, hh'c, IsUnit.unit_spec, mul_comm,
        ← Algebra.smul_def, smul_smul]
    simp_rw [hterm]
    have he' : e < n * D := he
    rw [← Finset.sum_smul, hc e (by omega)]
    split_ifs with h1 h2 h2
    · subst h1; rw [one_smul, sub_self]
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rw [zero_smul, sub_zero]
  have hK := coneCompletion_le_jacobson (𝒜 := 𝒜)
  have hHaus : IsHausdorff ((HomogeneousIdeal.irrelevant 𝒜).toIdeal.map
      (algebraMap H (coneCompletion 𝒜))) (coneCompletion 𝒜 ⧸ J) :=
    IsHausdorff.of_le_jacobson _ _ (by simpa only [Ideal.jacobson_bot] using hK)
  have h0 : (Submodule.Quotient.mk (algebraMap H (coneCompletion 𝒜) (coneComponent 𝒜 a h)) :
      coneCompletion 𝒜 ⧸ J) = 0 := by
    refine hHaus.haus _ fun n => ?_
    obtain ⟨j, hj, hjn⟩ := key n
    rw [SModEq.zero]
    have e1 : (Submodule.Quotient.mk (algebraMap H (coneCompletion 𝒜) (coneComponent 𝒜 a h)) :
        coneCompletion 𝒜 ⧸ J) = Submodule.Quotient.mk
          ((algebraMap H (coneCompletion 𝒜) (coneComponent 𝒜 a h) - j) • (1 : coneCompletion 𝒜)) := by
      rw [smul_eq_mul, mul_one, Submodule.Quotient.eq, sub_sub_cancel]
      exact hj
    rw [e1, Submodule.Quotient.mk_smul]
    exact Submodule.smul_mem_smul hjn Submodule.mem_top
  exact (Submodule.Quotient.mk_eq_zero J).1 h0

end ConeCompletionStable

end ConeCompletionHelpers

variable [IsLocalRing A] [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A]
  {σ : Type} [Fintype σ] {deg : σ → ℕ} {φ : MvPolynomial σ A →ₐ[A] H}

theorem coneCompletion_structure (h𝒜 : IsConeCompletionData 𝒜 deg φ) :
    ∃ _ : IsLocalRing (coneCompletion 𝒜), IsNoetherianRing (coneCompletion 𝒜) ∧
      IsAdicComplete (maximalIdeal (coneCompletion 𝒜)) (coneCompletion 𝒜) ∧
      ∃ ψ : MvPowerSeries σ A →+* coneCompletion 𝒜,
        ψ.comp (MvPolynomial.coeToMvPowerSeries.ringHom) =
          (algebraMap H (coneCompletion 𝒜)).comp φ.toRingHom ∧
        ψ.Finite ∧ ∀ (r : MvPowerSeries σ A) (h : coneCompletion 𝒜), r ≠ 0 → ψ r * h = 0 → h = 0 := by
  have := coneCompletion_isLocalRing h𝒜
  exact ⟨this, coneCompletion_isNoetherianRing h𝒜, coneCompletion_isAdicComplete h𝒜,
    coneCompletion_psi h𝒜, coneCompletion_psi_coe h𝒜, coneCompletion_psi_finite h𝒜,
    fun r h hr hrh => coneCompletion_psi_torsionFree h𝒜 r h hr hrh⟩

theorem coneComponent_spec (h𝒜 : IsConeCompletionData 𝒜 deg φ) :
    (∀ a h, coneComponent 𝒜 a h ∈ 𝒜 a) ∧
    (∀ a (x : H), coneComponent 𝒜 a (algebraMap H (coneCompletion 𝒜) x) =
      (DirectSum.decompose 𝒜 x a : H)) ∧
    (∀ a h h', coneComponent 𝒜 a (h + h') = coneComponent 𝒜 a h + coneComponent 𝒜 a h') ∧
    (∀ a h h', coneComponent 𝒜 a (h * h') =
      ∑ b ∈ Finset.range (a + 1), coneComponent 𝒜 b h * coneComponent 𝒜 (a - b) h') ∧
    (∀ h, (∀ a, coneComponent 𝒜 a h = 0) → h = 0) ∧
    Function.Injective (algebraMap H (coneCompletion 𝒜)) ∧ IsReduced (coneCompletion 𝒜) := by
  have := coneCompletion_isNoetherianRing_of_data h𝒜
  obtain ⟨D, hD⟩ := coneCompletion_exists_bound (𝒜 := 𝒜)
  exact ⟨coneComponent_mem, coneComponent_algebraMap, coneComponent_add, coneComponent_mul,
    fun h => coneComponent_eq_zero_of_bound hD, coneCompletion_algebraMap_injective,
    coneCompletion_isReduced_of_bound hD h𝒜.reduced⟩

theorem coneComponent_mem_of_isHomogeneous (h𝒜 : IsConeCompletionData 𝒜 deg φ) (I : Ideal H)
    (hI : I.IsHomogeneous 𝒜) {h : coneCompletion 𝒜}
    (hh : h ∈ I.map (algebraMap H (coneCompletion 𝒜))) (a : ℕ) : coneComponent 𝒜 a h ∈ I := by
  exact coneComponent_mem_of_isHomogeneous_aux I hI hh a

theorem coneCompletion_extend (h𝒜 : IsConeCompletionData 𝒜 deg φ) :
    (∀ τ : H ≃+* H, (∀ a, ∀ x ∈ 𝒜 a, τ x ∈ 𝒜 a) →
      ∃ τ' : coneCompletion 𝒜 ≃+* coneCompletion 𝒜,
        (∀ x, τ' (algebraMap H _ x) = algebraMap H _ (τ x)) ∧
        ∀ a h, coneComponent 𝒜 a (τ' h) = τ (coneComponent 𝒜 a h)) ∧
    ∀ t : Aˣ, ∃ τ' : coneCompletion 𝒜 ≃+* coneCompletion 𝒜,
      ∀ a h, coneComponent 𝒜 a (τ' h) = ((t : A) ^ a) • coneComponent 𝒜 a h := by
  have := coneCompletion_isNoetherianRing_of_data h𝒜
  obtain ⟨D, hD⟩ := coneCompletion_exists_bound (𝒜 := 𝒜)
  exact ⟨fun τ hτ => coneCompletion_extend_aut hD τ hτ, fun t => coneCompletion_extend_scale hD t⟩

theorem coneComponent_mem_of_stable (h𝒜 : IsConeCompletionData 𝒜 deg φ)
    [Infinite (ResidueField A)] (J : Ideal (coneCompletion 𝒜))
    (hJ : ∀ t : Aˣ, ∀ h ∈ J, ∃ h' ∈ J, ∀ a, coneComponent 𝒜 a h' = ((t : A) ^ a) • coneComponent 𝒜 a h)
    {h : coneCompletion 𝒜} (hh : h ∈ J) (a : ℕ) :
    algebraMap H (coneCompletion 𝒜) (coneComponent 𝒜 a h) ∈ J := by
  exact coneComponent_mem_of_stable_aux h𝒜 J hJ hh a

end ConeCompletion

end LargeCharacteristic.Mixed

end
