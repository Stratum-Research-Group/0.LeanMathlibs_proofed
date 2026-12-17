import Desingularization.MathlibCompat.RingHom
import LargeCharacteristic.Stage.PhaseTwo
import LargeCharacteristic.Excellent.Stage.PhaseTwoLocal

noncomputable section

namespace LargeCharacteristic.Excellent

open LargeCharacteristic.Laurent LargeCharacteristic.AffineStage
  LargeCharacteristic.AffineStage.StageFiltration

variable {R : Type*} [CommRing R] {r : ℕ}

section Filt

variable {A : Type*} [CommRing A]

private theorem filt_prod_mem (F : ℤ → Ideal A) (h0 : F 0 = ⊤)
    (hmul : ∀ i j, F i * F j ≤ F (i + j)) {ι : Type*} (s : Finset ι) (x : ι → A) (a : ι → ℤ)
    (hx : ∀ k ∈ s, x k ∈ F (a k)) : ∏ k ∈ s, x k ∈ F (∑ k ∈ s, a k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.sum_insert hk]
    exact hmul _ _ (Ideal.mul_mem_mul (hx k (Finset.mem_insert_self _ _))
      (ih fun j hj => hx j (Finset.mem_insert_of_mem hj)))

private theorem filt_pow_mem (F : ℤ → Ideal A) (h0 : F 0 = ⊤)
    (hmul : ∀ i j, F i * F j ≤ F (i + j)) {x : A} {a : ℤ} (hx : x ∈ F a) (m : ℕ) :
    x ^ m ∈ F (m * a) := by
  induction m with
  | zero => simp [h0]
  | succ m ih =>
    rw [pow_succ]
    have := hmul _ _ (Ideal.mul_mem_mul ih hx)
    convert this using 2
    push_cast
    ring

private def monoSpan {s : ℕ} (f : Fin s → A) (w : Fin s → ℕ) (i : ℤ) : Ideal A :=
  Ideal.span {x | ∃ b : Fin s →₀ ℕ, i ≤ ∑ k, (b k : ℤ) * (w k : ℤ) ∧ ∏ k, f k ^ b k = x}

private theorem monoSpan_antitone {s : ℕ} (f : Fin s → A) (w : Fin s → ℕ) :
    Antitone (monoSpan f w) := fun _ _ h =>
  Ideal.span_mono fun _ ⟨b, hb, hx⟩ => ⟨b, h.trans hb, hx⟩

private theorem monoSpan_eq_top {s : ℕ} (f : Fin s → A) (w : Fin s → ℕ) {i : ℤ} (hi : i ≤ 0) :
    monoSpan f w i = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  exact Ideal.subset_span ⟨0, by simpa using hi, by simp⟩

private theorem monoSpan_mul {s : ℕ} (f : Fin s → A) (w : Fin s → ℕ) (i j : ℤ) :
    monoSpan f w i * monoSpan f w j ≤ monoSpan f w (i + j) := by
  rw [monoSpan, monoSpan, Ideal.span_mul_span', Ideal.span_le]
  rintro _ ⟨_, ⟨b, hb, rfl⟩, _, ⟨c, hc, rfl⟩, rfl⟩
  refine Ideal.subset_span ⟨b + c, ?_, ?_⟩
  · simp only [Finsupp.coe_add, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    linarith
  · simp only [Finsupp.coe_add, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

private theorem mem_monoSpan {s : ℕ} (f : Fin s → A) (w : Fin s → ℕ) (k : Fin s) :
    f k ∈ monoSpan f w (w k) := by
  classical
  refine Ideal.subset_span ⟨Finsupp.single k 1, ?_, ?_⟩
  · simp [Finsupp.single_apply]
  · simp [Finsupp.single_apply]

private theorem monoSpan_le {s : ℕ} (f : Fin s → A) (w : Fin s → ℕ) (F : ℤ → Ideal A)
    (h0 : F 0 = ⊤) (hanti : Antitone F) (hmul : ∀ i j, F i * F j ≤ F (i + j))
    (hf : ∀ k, f k ∈ F (w k)) (i : ℤ) : monoSpan f w i ≤ F i := by
  rw [monoSpan, Ideal.span_le]
  rintro _ ⟨b, hb, rfl⟩
  exact hanti hb (filt_prod_mem F h0 hmul Finset.univ _ _ fun k _ =>
    filt_pow_mem F h0 hmul (hf k) (b k))

end Filt

namespace Laurent

private theorem eq_monomial_of_isHomogeneousOfDegree {x : Laurent R r} {d : Fin r → ℤ}
    (hx : x.IsHomogeneousOfDegree d) : x = monomial d (x.coeff d) := by
  classical
  apply AddMonoidAlgebra.coeff_injective
  ext m
  by_cases h : m = d
  · subst h
    simp [monomial, AddMonoidAlgebra.coeff_single]
  · rw [hx m h]
    simp [monomial, AddMonoidAlgebra.coeff_single, Ne.symm h]

private theorem component_mul_of_isHomogeneousOfDegree (x y : Laurent R r) {d : Fin r → ℤ}
    (hy : y.IsHomogeneousOfDegree d) (l : Fin r → ℤ) :
    component (x * y) l = component x (l - d) * y := by
  obtain ⟨c, rfl⟩ : ∃ c, y = monomial d c := ⟨_, eq_monomial_of_isHomogeneousOfDegree hy⟩
  simp only [component, monomial]
  rw [AddMonoidAlgebra.single_mul_single, sub_add_cancel]
  congr 1
  have := AddMonoidAlgebra.coeff_mul_single_add x c d (l - d)
  rwa [sub_add_cancel] at this

private theorem isHomogeneousOfDegree_mul {x y : Laurent R r} {a b : Fin r → ℤ}
    (hx : x.IsHomogeneousOfDegree a) (hy : y.IsHomogeneousOfDegree b) :
    (x * y).IsHomogeneousOfDegree (a + b) := by
  rw [eq_monomial_of_isHomogeneousOfDegree hx, eq_monomial_of_isHomogeneousOfDegree hy]
  simp only [monomial, AddMonoidAlgebra.single_mul_single]
  exact monomial_isHomogeneousOfDegree _ _

private theorem isHomogeneousOfDegree_one : (1 : Laurent R r).IsHomogeneousOfDegree 0 := by
  rw [AddMonoidAlgebra.one_def]
  exact monomial_isHomogeneousOfDegree _ _

private theorem isHomogeneousOfDegree_prod {ι : Type*} (s : Finset ι) (x : ι → Laurent R r)
    (d : ι → Fin r → ℤ) (h : ∀ k ∈ s, (x k).IsHomogeneousOfDegree (d k)) :
    (∏ k ∈ s, x k).IsHomogeneousOfDegree (∑ k ∈ s, d k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isHomogeneousOfDegree_one
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.sum_insert hk]
    exact isHomogeneousOfDegree_mul (h k (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem component_add (x y : Laurent R r) (l : Fin r → ℤ) :
    component (x + y) l = component x l + component y l := by
  simp [component, monomial, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.single_add]

private theorem component_zero (l : Fin r → ℤ) : component (0 : Laurent R r) l = 0 := by
  simp [component, monomial]

private theorem component_self {x : Laurent R r} {d : Fin r → ℤ}
    (hx : x.IsHomogeneousOfDegree d) : component x d = x :=
  (eq_monomial_of_isHomogeneousOfDegree hx).symm

private theorem component_isHomogeneousOfDegree (x : Laurent R r) (l : Fin r → ℤ) :
    (component x l).IsHomogeneousOfDegree l :=
  monomial_isHomogeneousOfDegree _ _

end Laurent

namespace Laurent

end Laurent

private theorem krull_mem {O : Type*} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    (J : Ideal O) (x : O) (h : ∀ K : ℕ, x ∈ J ⊔ IsLocalRing.maximalIdeal O ^ K) : x ∈ J := by
  have hmm := (IsLocalRing.maximalIdeal.isMaximal O).ne_top
  have hK := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := O ⧸ J) _ hmm
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hmem : (Ideal.Quotient.mk J x : O ⧸ J) ∈
      (⨅ K : ℕ, IsLocalRing.maximalIdeal O ^ K • ⊤ : Submodule O (O ⧸ J)) := by
    rw [Submodule.mem_iInf]
    intro K
    obtain ⟨v, hv, w, hw, hvw⟩ := Submodule.mem_sup.1 (h K)
    rw [← hvw, map_add, Ideal.Quotient.eq_zero_iff_mem.2 hv, zero_add]
    have hw1 : Ideal.Quotient.mk J w = w • (1 : O ⧸ J) := by
      rw [Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq]
    rw [hw1]
    exact Submodule.smul_mem_smul hw trivial
  rw [hK] at hmem
  exact hmem

namespace AffineStage

variable (st : AffineStage R r)

variable {n : ℕ} (χ : (Fin r → ℤ) →+ ZMod n)

private def compB (x : st.algebra) (l : Fin r → ℤ) : st.algebra :=
  ⟨Laurent.component (x : Laurent R r) l, st.algebra_isGraded _ x.2 l⟩

private theorem compB_add (x y : st.algebra) (l : Fin r → ℤ) :
    AffineStage.compB st (x + y) l = AffineStage.compB st x l + AffineStage.compB st y l :=
  Subtype.ext (Laurent.component_add _ _ _)

private theorem compB_zero (l : Fin r → ℤ) : AffineStage.compB st 0 l = 0 :=
  Subtype.ext (Laurent.component_zero _)

private theorem compB_mul_of_homog (a y : st.algebra) {d : Fin r → ℤ}
    (hy : (y : Laurent R r).IsHomogeneousOfDegree d) (l : Fin r → ℤ) :
    AffineStage.compB st (a * y) l = AffineStage.compB st a (l - d) * y :=
  Subtype.ext (Laurent.component_mul_of_isHomogeneousOfDegree _ _ hy l)

private theorem compB_self {y : st.algebra} {d : Fin r → ℤ}
    (hy : (y : Laurent R r).IsHomogeneousOfDegree d) : AffineStage.compB st y d = y :=
  Subtype.ext (Laurent.component_self hy)

private theorem compB_sum {ι : Type*} (s : Finset ι) (x : ι → st.algebra) (l : Fin r → ℤ) :
    AffineStage.compB st (∑ k ∈ s, x k) l = ∑ k ∈ s, AffineStage.compB st (x k) l := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [compB_zero]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, compB_add, ih]

private theorem sum_compB (x : st.algebra) :
    ∑ m ∈ (x : Laurent R r).coeff.support, AffineStage.compB st x m = x := by
  apply Subtype.ext
  rw [← Subalgebra.coe_val, map_sum]
  exact AddMonoidAlgebra.sum_coeff_single (x : Laurent R r)

private theorem exists_mem_degreeSet_of_not (q : Ideal st.algebra)
    (hχ : ¬ ∀ m ∈ degreeGroup q, χ m = 0) : ∃ l ∈ degreeSet q, χ l ≠ 0 := by
  by_contra h
  push Not at h
  apply hχ
  intro m hm
  induction hm using AddSubgroup.closure_induction with
  | mem x hx => exact h x hx
  | zero => exact map_zero χ
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | neg x _ hx => rw [map_neg, hx, neg_zero]

private theorem span_core (q : Ideal st.algebra) [q.IsPrime]
    (hreg : IsRegularLocalRing (Localization.AtPrime q))
    (hχ : ∀ m ∈ degreeGroup q, χ m = 0) {e : ℕ} (t : Fin e → st.algebra) (ds : Fin e → Fin r → ℤ)
    (ht : ∀ k, ((t k : st.algebra) : Laurent R r).IsHomogeneousOfDegree (ds k) ∧ t k ∈ q)
    (hspan : Ideal.span (Set.range (fun k => algebraMap st.algebra (Localization.AtPrime q) (t k))) = IsLocalRing.maximalIdeal (Localization.AtPrime q)) (i : ℤ) :
    (st.chiFiltration χ i).map (algebraMap st.algebra (Localization.AtPrime q)) = monoSpan (fun k => algebraMap st.algebra (Localization.AtPrime q) (t k)) (fun k => chiLevel χ (ds k)) i := by
  have := hreg
  have hdeg : ∀ l ∈ degreeSet q, chiLevel χ l = 0 := fun l hl => by
    unfold chiLevel
    rw [hχ l (AddSubgroup.subset_closure hl), ZMod.val_zero]
  have hcomp : ∀ s : st.algebra, s ∉ q → ∃ m, AffineStage.compB st s m ∉ q := by
    intro s hs
    by_contra h
    push Not at h
    apply hs
    rw [← AffineStage.sum_compB st s]
    exact Ideal.sum_mem _ fun m _ => h m
  have hItop : monoSpan (fun k => algebraMap st.algebra (Localization.AtPrime q) (t k)) (fun k => chiLevel χ (ds k)) 0 = ⊤ := monoSpan_eq_top _ _ le_rfl
  have claim : ∀ K : ℕ, ∀ (y : st.algebra) (l : Fin r → ℤ),
      (y : Laurent R r).IsHomogeneousOfDegree l → algebraMap st.algebra (Localization.AtPrime q) y ∈ monoSpan (fun k => algebraMap st.algebra (Localization.AtPrime q) (t k)) (fun k => chiLevel χ (ds k)) (chiLevel χ l) ⊔ IsLocalRing.maximalIdeal (Localization.AtPrime q) ^ K := by
    intro K
    induction K with
    | zero =>
      intro y l _
      rw [pow_zero, Ideal.one_eq_top, sup_top_eq]
      trivial
    | succ K ih =>
      intro y l hy
      by_cases hyq : y ∈ q
      · have hym : algebraMap st.algebra (Localization.AtPrime q) y ∈ IsLocalRing.maximalIdeal (Localization.AtPrime q) := by
          rw [← Localization.AtPrime.map_eq_maximalIdeal]
          exact Ideal.mem_map_of_mem _ hyq
        rw [← hspan] at hym
        obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hym
        obtain ⟨⟨b, hb⟩, hbint⟩ := IsLocalization.exist_integer_multiples_of_finite q.primeCompl c
        choose a ha using fun k => RingHom.mem_rangeS.1 (hbint k)
        have h1 : algebraMap st.algebra (Localization.AtPrime q) (b * y) = algebraMap st.algebra (Localization.AtPrime q) (∑ k, a k * t k) := by
          rw [map_mul, RingHom.map_finsetSum, ← hc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_mul, ha k, Algebra.smul_def, mul_assoc]
        obtain ⟨⟨u, hu⟩, hu'⟩ := (IsLocalization.eq_iff_exists q.primeCompl (Localization.AtPrime q)).1 h1
        have hs : u * b ∉ q := q.primeCompl.mul_mem hu hb
        obtain ⟨m, hm⟩ := hcomp (u * b) hs
        have hmq : m ∈ degreeSet q :=
          ⟨AffineStage.compB st (u * b) m, Laurent.component_isHomogeneousOfDegree _ _, hm⟩
        have hmdeg : chiLevel χ (m + l) = chiLevel χ l := by
          unfold chiLevel
          rw [map_add, hχ m (AddSubgroup.subset_closure hmq), zero_add]
        have heq : AffineStage.compB st (u * b) m * y = ∑ k, AffineStage.compB st (u * a k) (m + l - ds k) * t k := by
          have h2 : AffineStage.compB st (u * b * y) (m + l) = AffineStage.compB st (u * ∑ k, a k * t k) (m + l) := by
            rw [mul_assoc u b y]
            exact congrArg (fun z => AffineStage.compB st z (m + l)) hu'
          rw [AffineStage.compB_mul_of_homog st _ _ hy, add_sub_cancel_right, Finset.mul_sum, compB_sum] at h2
          rw [h2]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← mul_assoc, AffineStage.compB_mul_of_homog st _ _ (ht k).1]
        have hterm : ∀ k, algebraMap st.algebra (Localization.AtPrime q) (AffineStage.compB st (u * a k) (m + l - ds k) * t k) ∈
            monoSpan (fun k => algebraMap st.algebra (Localization.AtPrime q) (t k)) (fun k => chiLevel χ (ds k)) (chiLevel χ l) ⊔ IsLocalRing.maximalIdeal (Localization.AtPrime q) ^ (K + 1) := by
          intro k
          obtain ⟨v, hv, w, hw, hvw⟩ := Submodule.mem_sup.1
            (ih (AffineStage.compB st (u * a k) (m + l - ds k)) (m + l - ds k)
              (Laurent.component_isHomogeneousOfDegree _ _))
          rw [map_mul, ← hvw, add_mul]
          refine Submodule.add_mem_sup ?_ ?_
          · have hvt := monoSpan_mul _ _ _ _ (Ideal.mul_mem_mul hv
              (mem_monoSpan (fun k => algebraMap st.algebra (Localization.AtPrime q) (t k)) (fun k => chiLevel χ (ds k)) k))
            refine monoSpan_antitone _ _ ?_ hvt
            show ((chiLevel χ l : ℕ) : ℤ) ≤
              ((chiLevel χ (m + l - ds k) : ℕ) : ℤ) + ((chiLevel χ (ds k) : ℕ) : ℤ)
            have hv2 := ZMod.val_add_le (χ (m + l - ds k)) (χ (ds k))
            rw [← map_add, sub_add_cancel] at hv2
            have : chiLevel χ l ≤ chiLevel χ (m + l - ds k) + chiLevel χ (ds k) := by
              rw [← hmdeg]
              exact hv2
            exact_mod_cast this
          · rw [pow_succ]
            refine Ideal.mul_mem_mul hw ?_
            rw [← hspan]
            exact Ideal.subset_span ⟨k, rfl⟩
        have hσy : algebraMap st.algebra (Localization.AtPrime q) (AffineStage.compB st (u * b) m * y) ∈ monoSpan (fun k => algebraMap st.algebra (Localization.AtPrime q) (t k)) (fun k => chiLevel χ (ds k)) (chiLevel χ l) ⊔ IsLocalRing.maximalIdeal (Localization.AtPrime q) ^ (K + 1) := by
          rw [heq, RingHom.map_finsetSum]
          exact Ideal.sum_mem _ fun k _ => hterm k
        rw [map_mul] at hσy
        exact (Ideal.unit_mul_mem_iff_mem _
          (IsLocalization.map_units (Localization.AtPrime q)
            (⟨AffineStage.compB st (u * b) m, hm⟩ : q.primeCompl))).1 hσy
      · have hl : chiLevel χ l = 0 := hdeg l ⟨y, hy, hyq⟩
        rw [hl, Nat.cast_zero, hItop, top_sup_eq]
        trivial
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap, chiFiltration, Ideal.span_le]
    rintro _ ⟨m, h, ls, hh, hs, rfl⟩
    show algebraMap st.algebra (Localization.AtPrime q) (∏ j, h j) ∈ monoSpan (fun k => algebraMap st.algebra (Localization.AtPrime q) (t k)) (fun k => chiLevel χ (ds k)) i
    rw [map_prod]
    exact monoSpan_antitone _ _ hs (filt_prod_mem _ (monoSpan_eq_top _ _ le_rfl)
      (monoSpan_mul _ _) Finset.univ _ _ fun j _ =>
        krull_mem _ _ fun K => claim K (h j) (ls j) (hh j))
  · refine monoSpan_le (fun k => algebraMap st.algebra (Localization.AtPrime q) (t k))
      (fun k => chiLevel χ (ds k))
      (fun j => (st.chiFiltration χ j).map (algebraMap st.algebra (Localization.AtPrime q))) ?_ ?_ ?_
      (fun k => Ideal.mem_map_of_mem _ (st.mem_chiFiltration_of_isHomogeneousOfDegree χ (ht k).1)) i
    · rw [st.chiFiltration_eq_top χ le_rfl, Ideal.map_top]
    · intro a b hab
      exact Ideal.map_mono (st.chiFiltration_antitone χ hab)
    · intro a b
      rw [← Ideal.map_mul]
      exact Ideal.map_mono (st.chiFiltration_mul_le χ a b)

private theorem chiFiltration_cast_eq [NeZero n] (m : Fin r → ℤ) :
    (((∑ k, (chiLevel χ (Pi.single k 1) : ℤ) * m k : ℤ)) : ZMod n) = χ m := by
  conv_rhs => rw [← Finset.univ_sum_single m]
  rw [map_sum]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : (Pi.single k (m k) : Fin r → ℤ) = m k • (Pi.single k 1 : Fin r → ℤ) := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [h1, map_zsmul, zsmul_eq_mul, mul_comm]
  unfold chiLevel
  rw [ZMod.natCast_zmod_val]

private theorem chiFiltration_congr_le [NeZero n] {S : ℤ} {E i : ℤ} (hS : i ≤ S)
    (hd : (n : ℤ) ∣ S - E) : i + (E - i) % n ≤ S := by
  have hn : (0 : ℤ) < n := by exact_mod_cast NeZero.pos n
  obtain ⟨c, hc⟩ := hd
  have h1 := Int.emod_add_mul_ediv (E - i) n
  have h2 := Int.emod_nonneg (E - i) hn.ne'
  have h3 := Int.emod_lt_of_pos (E - i) hn
  by_cases hcq : 0 ≤ c + (E - i) / n
  · nlinarith
  · push Not at hcq
    nlinarith

private theorem chiFiltration_mem_of_congr [NeZero n] (x : st.algebra) (l : Fin r → ℤ) (i : ℤ)
    (hx : (x : Laurent R r).IsHomogeneousOfDegree l) (hxi : x ∈ st.chiFiltration χ i) :
    ∃ i' : ℤ, i ≤ i' ∧ i' < i + n ∧
      (n : ℤ) ∣ i' - ∑ k, (chiLevel χ (Pi.single k 1) : ℤ) * l k ∧ x ∈ st.chiFiltration χ i' := by
  classical
  have hn : (0 : ℤ) < n := by exact_mod_cast NeZero.pos n
  set E : (Fin r → ℤ) → ℤ := fun m => ∑ k, (chiLevel χ (Pi.single k 1) : ℤ) * m k with hE
  have key : ∀ y ∈ st.chiFiltration χ i, ∀ (a : st.algebra) (m : Fin r → ℤ),
      AffineStage.compB st (a * y) m ∈ st.chiFiltration χ (i + (E m - i) % n) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨p, g, ls, hg, hs, rfl⟩ := hy
      intro a m
      have hL : ((∏ j, g j : st.algebra) : Laurent R r).IsHomogeneousOfDegree (∑ j, ls j) := by
        rw [show ((∏ j, g j : st.algebra) : Laurent R r) = ∏ j, (g j : Laurent R r) by
          rw [← Subalgebra.coe_val, map_prod]]
        exact Laurent.isHomogeneousOfDegree_prod _ _ _ fun j _ => hg j
      rw [AffineStage.compB_mul_of_homog st _ _ hL]
      have h1 : AffineStage.compB st a (m - ∑ j, ls j) ∈
          st.chiFiltration χ (chiLevel χ (m - ∑ j, ls j)) :=
        st.mem_chiFiltration_of_isHomogeneousOfDegree χ (Laurent.component_isHomogeneousOfDegree _ _)
      have h2 : (∏ j, g j : st.algebra) ∈ st.chiFiltration χ (∑ j, (chiLevel χ (ls j) : ℤ)) :=
        Ideal.subset_span ⟨p, g, ls, hg, le_rfl, rfl⟩
      refine st.chiFiltration_antitone χ ?_ (st.chiFiltration_mul_le χ _ _ (Ideal.mul_mem_mul h1 h2))
      apply chiFiltration_congr_le
      · have : (0 : ℤ) ≤ chiLevel χ (m - ∑ j, ls j) := by positivity
        linarith
      · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hE]
        simp only
        rw [chiFiltration_cast_eq]
        push_cast
        unfold chiLevel
        simp only [ZMod.natCast_zmod_val]
        rw [← map_sum, ← map_add, sub_add_cancel, sub_self]
    | zero =>
      intro a m
      rw [mul_zero, compB_zero]
      exact Ideal.zero_mem _
    | add y z _ _ hy hz =>
      intro a m
      rw [mul_add, compB_add]
      exact Ideal.add_mem _ (hy a m) (hz a m)
    | smul b y _ hy =>
      intro a m
      rw [smul_eq_mul, ← mul_assoc]
      exact hy (a * b) m
  refine ⟨i + (E l - i) % n, ?_, ?_, ?_, ?_⟩
  · have := Int.emod_nonneg (E l - i) hn.ne'
    linarith
  · have := Int.emod_lt_of_pos (E l - i) hn
    linarith
  · have h1 := Int.emod_add_mul_ediv (E l - i) n
    exact ⟨-((E l - i) / n), by
      show i + (E l - i) % n - E l = (n : ℤ) * -((E l - i) / n)
      linarith⟩
  · have := key x hxi 1 l
    rwa [one_mul, AffineStage.compB_self st hx] at this

namespace StageFiltration

variable {st} (D : st.StageFiltration)

private theorem degreeMap_next_lam_last (M j : ℕ) (hM : 1 ≤ M) :
    D.degreeMap (D.next M j hM).lam (Fin.last r) = -((D.nu : ℤ) * j) := by
  have e1 : D.degreeMap (D.next M j hM).lam (Fin.last r) =
      (D.nu : ℤ) * (D.next M j hM).lam (Fin.last r) -
        ∑ i, (D.eps i : ℤ) * Fin.init (D.next M j hM).lam i := by
    simp only [degreeMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Fin.snoc_last]
  have e2 : (D.next M j hM).lam (Fin.last r) = (M : ℤ) * ∑ i, (D.eps i : ℤ) * st.lam i - j := by
    simp only [next, Fin.snoc_last]
  have e3 : Fin.init (D.next M j hM).lam = ((D.nu * M : ℕ) : ℤ) • st.lam := by
    simp only [next, Fin.init_snoc]
  rw [e1, e2, e3]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ i, (D.eps i : ℤ) * (((D.nu * M : ℕ) : ℤ) * st.lam i) =
      ((D.nu * M : ℕ) : ℤ) * ∑ i, (D.eps i : ℤ) * st.lam i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  push_cast
  ring

end StageFiltration

namespace StageFiltration

variable {st : AffineStage R r} (D : st.StageFiltration)

private theorem degreeMap_snoc (l : Fin r → ℤ) (K : ℤ) :
    D.degreeMap (Fin.snoc l K) = Fin.snoc l ((D.nu : ℤ) * K - ∑ i, (D.eps i : ℤ) * l i) := by
  simp only [degreeMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Fin.init_snoc, Fin.snoc_last]

end StageFiltration

namespace StageFiltration

variable {st : AffineStage R r} (D : st.StageFiltration)

end StageFiltration

namespace StageFiltration

variable {st : AffineStage R r} (D : st.StageFiltration)

private theorem toPlus_tauElem_last (M j : ℕ) (hM : 1 ≤ M) :
    D.toPlus M j hM ((D.next M j hM).tauElem (Fin.last r)) = D.plusT ^ D.nu := by
  classical
  apply Subtype.ext
  show AddMonoidAlgebra.mapDomain D.degreeMap
      (Laurent.monomial (Pi.single (Fin.last r) 1) 1 : Laurent R (r + 1)) =
    (Laurent.monomial (Pi.single (Fin.last r) 1) 1 : Laurent R (r + 1)) ^ D.nu
  simp only [Laurent.monomial, AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_pow,
    one_pow]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [degreeMap, Fin.init]
  · simp [degreeMap, Fin.init, Pi.single_eq_of_ne (Fin.castSucc_ne_last i)]

end StageFiltration

namespace StageFiltration

variable {st : AffineStage R r} (D : st.StageFiltration)

end StageFiltration

namespace StageFiltration

variable {st : AffineStage R r} (D : st.StageFiltration)

end StageFiltration

namespace StageFiltration

variable {st : AffineStage R r} (D : st.StageFiltration)

private theorem exists_next_of_mem_FF (M j : ℕ) (hM : 1 ≤ M) (x : st.algebra) (l : Fin r → ℤ)
    (hx : (x : Laurent R r).IsHomogeneousOfDegree l) (c K : ℤ) (hc : x ∈ D.FF c)
    (hK : (D.nu : ℤ) * K - ∑ i, (D.eps i : ℤ) * l i = -c) :
    ∃ y : (D.next M j hM).algebra, (y : Laurent R (r + 1)).IsHomogeneousOfDegree (Fin.snoc l K) ∧
      ((D.toPlus M j hM y : D.plus) : Laurent R (r + 1)) =
        AddMonoidAlgebra.single (Fin.snoc l (-c)) ((x : Laurent R r).coeff l) := by
  classical
  set a := (x : Laurent R r).coeff l
  have hxa : (x : Laurent R r) = AddMonoidAlgebra.single l a :=
    Laurent.eq_monomial_of_isHomogeneousOfDegree hx
  have ha : a ∈ (D.next M j hM).J (Fin.snoc l K) := by
    show a ∈ D.plusIdeal (D.degreeMap (Fin.snoc l K))
    rw [AffineStage.StageFiltration.degreeMap_snoc D]
    refine Submodule.mem_inf.2 ⟨?_, Submodule.mem_comap.2 ?_⟩
    · rw [Fin.init_snoc]
      exact x.2 l
    · rw [Fin.snoc_last, Fin.init_snoc, hK, neg_neg]
      refine Submodule.mem_map.2 ⟨x, hc, ?_⟩
      show (x : Laurent R r) = AddMonoidAlgebra.single l a
      exact hxa
  refine ⟨⟨Laurent.monomial (Fin.snoc l K) a, (D.next M j hM).monomial_mem_algebra ha⟩,
    Laurent.monomial_isHomogeneousOfDegree _ _, ?_⟩
  show AddMonoidAlgebra.mapDomain D.degreeMap (Laurent.monomial (Fin.snoc l K) a) = _
  simp only [Laurent.monomial, AddMonoidAlgebra.mapDomain_single, AffineStage.StageFiltration.degreeMap_snoc D, hK]

private theorem exists_plus_of_mem_FF (x : st.algebra) (l : Fin r → ℤ)
    (hx : (x : Laurent R r).IsHomogeneousOfDegree l) (c : ℤ) (hc : x ∈ D.FF c) :
    ∃ z : D.plus, (z : Laurent R (r + 1)) =
      AddMonoidAlgebra.single (Fin.snoc l (-c)) ((x : Laurent R r).coeff l) := by
  classical
  set a := (x : Laurent R r).coeff l
  have hxa : (x : Laurent R r) = AddMonoidAlgebra.single l a :=
    Laurent.eq_monomial_of_isHomogeneousOfDegree hx
  have ha : a ∈ D.plusIdeal (Fin.snoc l (-c)) := by
    refine Submodule.mem_inf.2 ⟨?_, Submodule.mem_comap.2 ?_⟩
    · rw [Fin.init_snoc]
      exact x.2 l
    · rw [Fin.snoc_last, Fin.init_snoc, neg_neg]
      refine Submodule.mem_map.2 ⟨x, hc, ?_⟩
      show (x : Laurent R r) = AddMonoidAlgebra.single l a
      exact hxa
  exact ⟨⟨_, (D.plusStage 1 0 le_rfl).monomial_mem_algebra ha⟩, rfl⟩

private theorem single_snoc_mul_plusT_pow (l : Fin r → ℤ) (a : R) (c : ℤ) (k : ℕ) :
    (AddMonoidAlgebra.single (Fin.snoc l c) a : Laurent R (r + 1)) *
        ((D.plusT : D.plus) : Laurent R (r + 1)) ^ k =
      AddMonoidAlgebra.single (Fin.snoc l (c + k)) a := by
  show _ * (Laurent.monomial (Pi.single (Fin.last r) 1) 1 : Laurent R (r + 1)) ^ k = _
  simp only [Laurent.monomial, AddMonoidAlgebra.single_pow, one_pow,
    AddMonoidAlgebra.single_mul_single, mul_one]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp
  · simp [Pi.single_eq_of_ne (Fin.castSucc_ne_last i)]

private theorem coe_includeBase_homog (x : st.algebra) (l : Fin r → ℤ)
    (hx : (x : Laurent R r).IsHomogeneousOfDegree l) :
    ((D.includeBase x : D.plus) : Laurent R (r + 1)) =
      AddMonoidAlgebra.single (Fin.snoc l 0) ((x : Laurent R r).coeff l) := by
  show AddMonoidAlgebra.mapDomain baseDegree (x : Laurent R r) = _
  conv_lhs => rw [Laurent.eq_monomial_of_isHomogeneousOfDegree hx]
  simp only [Laurent.monomial, AddMonoidAlgebra.mapDomain_single]
  rfl

end StageFiltration

private theorem chi_eq_zero_of_plusT_mem [NeZero n] (hS1 : st.S1)
    (qp : Ideal (st.chiStageFiltration χ hS1).plus) [qp.IsPrime]
    (hT : (st.chiStageFiltration χ hS1).plusT ∈ qp) :
    ∀ m ∈ degreeGroup (qp.comap (st.chiStageFiltration χ hS1).includeBase), χ m = 0 := by
  by_contra hne
  obtain ⟨l, ⟨x, hx, hxq⟩, hχl⟩ := AffineStage.exists_mem_degreeSet_of_not st χ _ hne
  have hlev : (1 : ℤ) ≤ chiLevel χ l := by
    have : chiLevel χ l ≠ 0 := fun h => hχl ((ZMod.val_eq_zero _).1 h)
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  have hx1 : x ∈ (st.chiStageFiltration χ hS1).FF 1 :=
    st.chiFiltration_antitone χ hlev (st.mem_chiFiltration_of_isHomogeneousOfDegree χ hx)
  obtain ⟨z, hz⟩ := AffineStage.StageFiltration.exists_plus_of_mem_FF (st.chiStageFiltration χ hS1) x l hx 1 hx1
  have hzT : z * (st.chiStageFiltration χ hS1).plusT ^ 1 = (st.chiStageFiltration χ hS1).includeBase x := by
    apply Subtype.ext
    rw [MulMemClass.coe_mul, SubmonoidClass.coe_pow, hz,
      AffineStage.StageFiltration.single_snoc_mul_plusT_pow (st.chiStageFiltration χ hS1),
      AffineStage.StageFiltration.coe_includeBase_homog (st.chiStageFiltration χ hS1) x l hx]
    norm_num
  apply hxq
  rw [Ideal.mem_comap, ← hzT]
  exact Ideal.mul_mem_left _ _ (by simpa using hT)

namespace StageFiltration

variable {st : AffineStage R r} (D : st.StageFiltration)

private theorem toPlus_isHomogeneous (M j : ℕ) (hM : 1 ≤ M) (y : (D.next M j hM).algebra)
    {v : Fin (r + 1) → ℤ} (hy : (y : Laurent R (r + 1)).IsHomogeneousOfDegree v) :
    ((D.toPlus M j hM y : D.plus) : Laurent R (r + 1)).IsHomogeneousOfDegree (D.degreeMap v) := by
  have hz : ((D.toPlus M j hM y : D.plus) : Laurent R (r + 1)) =
      AddMonoidAlgebra.single (D.degreeMap v) ((y : Laurent R (r + 1)).coeff v) := by
    show AddMonoidAlgebra.mapDomain D.degreeMap (y : Laurent R (r + 1)) = _
    conv_lhs => rw [Laurent.eq_monomial_of_isHomogeneousOfDegree hy]
    simp only [Laurent.monomial, AddMonoidAlgebra.mapDomain_single]
  rw [hz]
  exact Laurent.monomial_isHomogeneousOfDegree _ _

private theorem single_snoc_eq_mul (l : Fin r → ℤ) (a : R) (c : ℤ) :
    (AddMonoidAlgebra.single (Fin.snoc l c) a : Laurent R (r + 1)) =
      AddMonoidAlgebra.single (Fin.snoc l 0) a * Laurent.monomial (Pi.single (Fin.last r) c) 1 := by
  simp only [Laurent.monomial, AddMonoidAlgebra.single_mul_single, mul_one]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp
  · simp [Pi.single_eq_of_ne (Fin.castSucc_ne_last i)]

private theorem snoc_add' (x y : Fin r → ℤ) (a b : ℤ) :
    (Fin.snoc (x + y) (a + b) : Fin (r + 1) → ℤ) = Fin.snoc x a + Fin.snoc y b := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

private theorem snoc_neg' (x : Fin r → ℤ) (a : ℤ) :
    (Fin.snoc (-x) (-a) : Fin (r + 1) → ℤ) = -Fin.snoc x a := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

end StageFiltration

private theorem index_lt_of_plusT_mem [NeZero n] (hn : 2 ≤ n) (hS1 : st.S1) (M j : ℕ)
    (hM : 1 ≤ M) (hj : 1 ≤ j) (qp : Ideal (st.chiStageFiltration χ hS1).plus) [qp.IsPrime] (hT : (st.chiStageFiltration χ hS1).plusT ∈ qp)
    (hq' : ((st.chiStageFiltration χ hS1).next M j hM).IsPoint (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM)))
    {e : ℕ} (t : Fin e → st.algebra) (d : Fin e → Fin r → ℤ)
    (ht : ∀ k, ((t k : st.algebra) : Laurent R r).IsHomogeneousOfDegree (d k) ∧ t k ∈ (qp.comap (st.chiStageFiltration χ hS1).includeBase))
    (hFF : ∀ i : ℤ, ((st.chiStageFiltration χ hS1).FF i).map (algebraMap st.algebra (Localization.AtPrime (qp.comap (st.chiStageFiltration χ hS1).includeBase))) =
      Ideal.span {y | ∃ b : Fin e →₀ ℕ, i ≤ ∑ k, (b k : ℤ) * ((chiLevel χ (d k) : ℕ) : ℤ) ∧
        ∏ k, algebraMap st.algebra (Localization.AtPrime (qp.comap (st.chiStageFiltration χ hS1).includeBase)) (t k) ^ b k = y})
    (hfin : (degreeGroup (qp.comap (st.chiStageFiltration χ hS1).includeBase)).index ≠ 0) :
    0 < (degreeGroup (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))).index ∧ (degreeGroup (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))).index < (degreeGroup (qp.comap (st.chiStageFiltration χ hS1).includeBase)).index := by
  classical
  have hχ0 := AffineStage.chi_eq_zero_of_plusT_mem st χ hS1 qp hT
  have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast NeZero.one_le
  set E : (Fin r → ℤ) → ℤ := fun m => ∑ k, (chiLevel χ (Pi.single k 1) : ℤ) * m k with hE
  have hEadd : ∀ x y, E (x + y) = E x + E y := fun x y => by
    simp only [hE, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hEneg : ∀ x, E (-x) = -E x := fun x => by
    simp only [hE, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  have hε : ∀ l ∈ degreeGroup (qp.comap (st.chiStageFiltration χ hS1).includeBase), (n : ℤ) ∣ E l := fun l hl => by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hE]
    simp only
    rw [chiFiltration_cast_eq]
    exact hχ0 l hl
  have hN : ∀ l ∈ degreeSet (qp.comap (st.chiStageFiltration χ hS1).includeBase), (Fin.snoc l (E l / n) : Fin (r + 1) → ℤ) ∈ degreeSet (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM)) := by
    rintro l ⟨x, hx, hxq⟩
    have hdvd := hε l (AddSubgroup.subset_closure ⟨x, hx, hxq⟩)
    have hx0 : x ∈ (st.chiStageFiltration χ hS1).FF 0 := by
      rw [(st.chiStageFiltration χ hS1).FF_of_nonpos 0 le_rfl]
      trivial
    obtain ⟨y, hy, hye⟩ := AffineStage.StageFiltration.exists_next_of_mem_FF (st.chiStageFiltration χ hS1) M j hM x l hx 0 (E l / n) hx0
      (by show (n : ℤ) * (E l / n) - E l = -0; rw [Int.mul_ediv_cancel' hdvd]; simp)
    refine ⟨y, hy, fun hyq => hxq ?_⟩
    have hyx : (st.chiStageFiltration χ hS1).toPlus M j hM y = (st.chiStageFiltration χ hS1).includeBase x := by
      apply Subtype.ext
      rw [hye, AffineStage.StageFiltration.coe_includeBase_homog (st.chiStageFiltration χ hS1) x l hx, neg_zero]
    rw [Ideal.mem_comap, ← hyx]
    exact Ideal.mem_comap.1 hyq
  have hbase : ∀ l ∈ degreeGroup (qp.comap (st.chiStageFiltration χ hS1).includeBase),
      (Fin.snoc l (E l / n) : Fin (r + 1) → ℤ) ∈ degreeGroup (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM)) := by
    intro l hl
    induction hl using AddSubgroup.closure_induction with
    | mem x hx => exact AddSubgroup.subset_closure (hN x hx)
    | zero =>
      have : E 0 = 0 := by simp [hE]
      rw [this, Int.zero_ediv]
      have h0 : (Fin.snoc (0 : Fin r → ℤ) (0 : ℤ) : Fin (r + 1) → ℤ) = 0 := by
        funext i
        refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
      rw [h0]
      exact zero_mem _
    | add x y hx hy ihx ihy =>
      rw [hEadd, Int.add_ediv_of_dvd_left (hε x hx), StageFiltration.snoc_add']
      exact add_mem ihx ihy
    | neg x hx ih =>
      rw [hEneg, Int.neg_ediv_of_dvd (hε x hx), StageFiltration.snoc_neg']
      exact neg_mem ih
  obtain ⟨y₀, hy₀, hy₀q⟩ := hq'.2.2
  have hz₀q : (st.chiStageFiltration χ hS1).toPlus M j hM y₀ ∉ qp := fun h => hy₀q (Ideal.mem_comap.2 h)
  have hv : (st.chiStageFiltration χ hS1).degreeMap ((st.chiStageFiltration χ hS1).next M j hM).lam (Fin.last r) < 0 := by
    rw [AffineStage.StageFiltration.degreeMap_next_lam_last (st.chiStageFiltration χ hS1) M j hM]
    have h1 : (1 : ℤ) ≤ ((st.chiStageFiltration χ hS1).nu : ℤ) := by exact_mod_cast (st.chiStageFiltration χ hS1).one_le_nu
    have h2 : (1 : ℤ) ≤ j := by exact_mod_cast hj
    nlinarith
  obtain ⟨k₀, ha₀, hk₀⟩ := PhaseTwoLocal.exists_notMem_of_monomial_presentation (st.chiStageFiltration χ hS1) qp t
    (fun k => chiLevel χ (d k))
    (fun k => st.mem_chiFiltration_of_isHomogeneousOfDegree χ (ht k).1) hFF
    ((st.chiStageFiltration χ hS1).toPlus M j hM y₀) _ (AffineStage.StageFiltration.toPlus_isHomogeneous (st.chiStageFiltration χ hS1) M j hM y₀ hy₀) hv hz₀q
  have hdvd₀ : (n : ℤ) ∣ E (d k₀) - (chiLevel χ (d k₀) : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hE]
    simp only
    rw [chiFiltration_cast_eq]
    push_cast
    unfold chiLevel
    rw [ZMod.natCast_zmod_val, sub_self]
  set K₀ := (E (d k₀) - (chiLevel χ (d k₀) : ℤ)) / n
  have hK₀ : (n : ℤ) * K₀ - E (d k₀) = -((chiLevel χ (d k₀) : ℕ) : ℤ) := by
    rw [Int.mul_ediv_cancel' hdvd₀]
    ring
  obtain ⟨w₀, hw₀, hw₀e⟩ := AffineStage.StageFiltration.exists_next_of_mem_FF (st.chiStageFiltration χ hS1) M j hM (t k₀) (d k₀) (ht k₀).1
    (chiLevel χ (d k₀)) K₀ (st.mem_chiFiltration_of_isHomogeneousOfDegree χ (ht k₀).1) hK₀
  have hw₀q : w₀ ∉ (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM)) := by
    intro h
    refine hk₀ ((st.chiStageFiltration χ hS1).toPlus M j hM w₀) ?_ (Ideal.mem_comap.1 h)
    rw [hw₀e, StageFiltration.single_snoc_eq_mul, ← AffineStage.StageFiltration.coe_includeBase_homog (st.chiStageFiltration χ hS1) _ _ (ht k₀).1]
    rfl
  have hw₀M : (Fin.snoc (d k₀) K₀ : Fin (r + 1) → ℤ) ∈ degreeGroup (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM)) :=
    AddSubgroup.subset_closure ⟨w₀, hw₀, hw₀q⟩
  have ha₀n : chiLevel χ (d k₀) < n := ZMod.val_lt _
  exact PhaseTwoLocal.index_lt_of_mem (degreeGroup (qp.comap (st.chiStageFiltration χ hS1).includeBase)) (degreeGroup (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))) n (by omega)
    (fun k => chiLevel χ (Pi.single k 1)) hε hbase (d k₀) K₀ (chiLevel χ (d k₀)) ha₀ ha₀n hK₀ hw₀M hfin

private theorem nonunit_of_mem_map_maximalIdeal {O : Type*} [CommRing O] [IsLocalRing O]
    (J : Ideal O) (hJ : J ≤ IsLocalRing.maximalIdeal O) {x : O ⧸ J}
    (hx : x ∈ (IsLocalRing.maximalIdeal O).map (Ideal.Quotient.mk J)) : ¬ IsUnit x := by
  obtain ⟨w, hw, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hx
  rintro ⟨u, hu⟩
  obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : O ⧸ J)
  have h1 : Ideal.Quotient.mk J (w * v) = 1 := by
    rw [map_mul, hv, ← hu, Units.mul_inv]
  have h2 : w * v - 1 ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, h1, map_one, sub_self]
  have h3 : w * v ∈ IsLocalRing.maximalIdeal O := Ideal.mul_mem_right _ _ hw
  have h4 : (1 : O) ∈ IsLocalRing.maximalIdeal O := by
    have := Ideal.sub_mem _ h3 (hJ h2)
    simpa using this
  exact (IsLocalRing.maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).2 h4)

private theorem mem_map_maximalIdeal_of_nonunit {O : Type*} [CommRing O] [IsLocalRing O]
    (J : Ideal O) {x : O ⧸ J} (hx : ¬ IsUnit x) :
    x ∈ (IsLocalRing.maximalIdeal O).map (Ideal.Quotient.mk J) := by
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine Ideal.mem_map_of_mem _ ?_
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  exact fun hw => hx (hw.map _)

private theorem tauElem_last_mem_nonZeroDivisors {S : AffineStage R (r + 1)} :
    S.tauElem (Fin.last r) ∈ nonZeroDivisors S.algebra := by
  rw [mem_nonZeroDivisors_iff_right]
  intro x hx
  apply Subtype.ext
  have h := congrArg (fun y : S.algebra => (y : Laurent R (r + 1)) *
    Laurent.monomial (-(Pi.single (Fin.last r) 1 : Fin (r + 1) → ℤ)) 1) hx
  simp only [MulMemClass.coe_mul, ZeroMemClass.coe_zero, zero_mul] at h
  rw [mul_assoc] at h
  have e1 : ((S.tauElem (Fin.last r) : S.algebra) : Laurent R (r + 1)) *
      Laurent.monomial (-(Pi.single (Fin.last r) 1 : Fin (r + 1) → ℤ)) 1 = 1 := by
    show Laurent.monomial _ 1 * Laurent.monomial _ 1 = 1
    simp only [Laurent.monomial, AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one,
      AddMonoidAlgebra.one_def]
  rw [e1, mul_one] at h
  exact h

private theorem map_maximalIdeal_quotient_eq {O : Type*} [CommRing O] [IsLocalRing O]
    (J : Ideal O) (hJ : J ≤ IsLocalRing.maximalIdeal O) [IsLocalRing (O ⧸ J)] :
    (IsLocalRing.maximalIdeal O).map (Ideal.Quotient.mk J) = IsLocalRing.maximalIdeal (O ⧸ J) := by
  ext x
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  exact ⟨nonunit_of_mem_map_maximalIdeal J hJ, mem_map_maximalIdeal_of_nonunit J⟩

private theorem indep_transfer {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A]
    [IsLocalRing B] (φ : A ≃+* B) {s m : ℕ} (zA : Fin s → A) (zB : Fin m → B) (P : Fin m → Prop)
    [DecidablePred P] (σ : Fin s ≃ {k // P k}) (hzz : ∀ i, φ (zA i) = zB (σ i).1)
    (hB : ∀ α : Fin m → B, (∑ k ∈ Finset.univ.filter P, α k * zB k) ∈
        IsLocalRing.maximalIdeal B ^ 2 → ∀ k, P k → α k ∈ IsLocalRing.maximalIdeal B) :
    ∀ α : Fin s → A, ∑ i, α i * zA i ∈ IsLocalRing.maximalIdeal A ^ 2 →
      ∀ i, α i ∈ IsLocalRing.maximalIdeal A := by
  classical
  intro α hα i
  let α' : Fin m → B := fun k => if h : P k then φ (α (σ.symm ⟨k, h⟩)) else 0
  have hsum : ∑ k ∈ Finset.univ.filter P, α' k * zB k = φ (∑ i, α i * zA i) := by
    rw [map_sum, Finset.sum_subtype _ (p := P) (fun k => by simp), ← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [map_mul, hzz]
    simp only [α', dif_pos (σ i').2, Subtype.coe_eta, Equiv.symm_apply_apply]
  have hmA : ∀ y : A, y ∈ IsLocalRing.maximalIdeal A ↔ φ y ∈ IsLocalRing.maximalIdeal B := by
    intro y
    rw [IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      mem_nonunits_iff]
    exact ⟨fun h hu => h (by simpa using hu.map φ.symm), fun h hu => h (hu.map φ)⟩
  have hle : IsLocalRing.maximalIdeal A ≤ Ideal.comap φ (IsLocalRing.maximalIdeal B) :=
    fun y hy => (hmA y).1 hy
  have hsq : φ (∑ i, α i * zA i) ∈ IsLocalRing.maximalIdeal B ^ 2 := by
    have h2 := Ideal.mul_mono hle hle
    have h3 := Ideal.le_comap_mul φ (K := IsLocalRing.maximalIdeal B) (L := IsLocalRing.maximalIdeal B)
    rw [pow_two] at hα ⊢
    exact h3 (h2 hα)
  rw [← hsum] at hsq
  have hk := hB α' hsq (σ i).1 (σ i).2
  simp only [α', dif_pos (σ i).2, Subtype.coe_eta, Equiv.symm_apply_apply] at hk
  exact (hmA _).2 hk

private theorem indep_split {O : Type*} [CommRing O] [IsLocalRing O] {r : ℕ}
    (τ : Fin (r + 1) → O) (P : Fin (r + 1) → Prop) (F : Finset (Fin (r + 1)))
    (hF : ∀ i, i ∈ F ↔ P i) (hlast : P (Fin.last r))
    {s : ℕ} (σ : Fin s ≃ {k : Fin r // P (Fin.castSucc k)})
    (h5 : ∀ (a₀ : O) (a : Fin s → O),
      a₀ * τ (Fin.last r) + ∑ i, a i * τ (Fin.castSucc (σ i).1) ∈ IsLocalRing.maximalIdeal O ^ 2 →
        a₀ ∈ IsLocalRing.maximalIdeal O ∧ ∀ i, a i ∈ IsLocalRing.maximalIdeal O) :
    ∀ a : Fin (r + 1) → O, (∑ i ∈ F, a i * τ i) ∈ IsLocalRing.maximalIdeal O ^ 2 →
      ∀ i, P i → a i ∈ IsLocalRing.maximalIdeal O := by
  classical
  intro a ha i hi
  have hlastF : Fin.last r ∈ F := (hF _).2 hlast
  have hsplit : ∑ i ∈ F, a i * τ i =
      a (Fin.last r) * τ (Fin.last r) + ∑ i', a (Fin.castSucc (σ i').1) * τ (Fin.castSucc (σ i').1) := by
    rw [← Finset.add_sum_erase _ _ hlastF]
    congr 1
    rw [Equiv.sum_comp σ (fun x : {k : Fin r // P (Fin.castSucc k)} =>
      a (Fin.castSucc x.1) * τ (Fin.castSucc x.1))]
    symm
    refine Finset.sum_bij (fun x _ => Fin.castSucc x.1) ?_ ?_ ?_ ?_
    · intro x _
      exact Finset.mem_erase.2 ⟨Fin.castSucc_ne_last _, (hF _).2 x.2⟩
    · intro x₁ _ x₂ _ h
      exact Subtype.ext (Fin.castSucc_injective _ h)
    · intro i' hi'
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.1 hi'
      refine ⟨⟨i'.castPred hne, ?_⟩, Finset.mem_univ _, ?_⟩
      · rw [Fin.castSucc_castPred]
        exact (hF _).1 hmem
      · exact Fin.castSucc_castPred i' hne
    · intro x _
      rfl
  rw [hsplit] at ha
  obtain ⟨h0, hrest⟩ := h5 _ _ ha
  induction i using Fin.lastCases with
  | last => exact h0
  | cast k =>
    have := hrest (σ.symm ⟨k, hi⟩)
    simpa using this

open Classical in
private theorem regular_of_plusT_mem_core {k : Type*} [Field k]
    [Algebra k R] [NeZero n] (hS1 : st.S1) (M j : ℕ) (hM : 1 ≤ M)
    (hA : IsNoetherianRing ((st.chiStageFiltration χ hS1).next M j hM).algebra)
    (qp : Ideal (st.chiStageFiltration χ hS1).plus) [qp.IsPrime] (hqph : IsHomogeneousIdealOf qp) (hT : (st.chiStageFiltration χ hS1).plusT ∈ qp)
    (hreg : IsRegularLocalRing (Localization.AtPrime (qp.comap (st.chiStageFiltration χ hS1).includeBase)))
    {e : ℕ} (t : Fin e → st.algebra) (d : Fin e → Fin r → ℤ)
    (ι : ∀ k', st.tauElem k' ∈ (qp.comap (st.chiStageFiltration χ hS1).includeBase) → Fin e)
    (ht : ∀ i, ((t i : st.algebra) : Laurent R r).IsHomogeneousOfDegree (d i) ∧ t i ∈ (qp.comap (st.chiStageFiltration χ hS1).includeBase))
    (hspan : Ideal.span (Set.range fun i => algebraMap st.algebra (Localization.AtPrime (qp.comap (st.chiStageFiltration χ hS1).includeBase)) (t i)) =
      IsLocalRing.maximalIdeal (Localization.AtPrime (qp.comap (st.chiStageFiltration χ hS1).includeBase)))
    (hdim : ringKrullDim (Localization.AtPrime (qp.comap (st.chiStageFiltration χ hS1).includeBase)) = ((e : ℕ∞) : WithBot ℕ∞))
    (hιτ : ∀ k' (hk : st.tauElem k' ∈ (qp.comap (st.chiStageFiltration χ hS1).includeBase)), t (ι k' hk) = st.tauElem k')
    (hιinj : ∀ k₁ k₂ (h₁ : st.tauElem k₁ ∈ (qp.comap (st.chiStageFiltration χ hS1).includeBase)) (h₂ : st.tauElem k₂ ∈ (qp.comap (st.chiStageFiltration χ hS1).includeBase)), ι k₁ h₁ = ι k₂ h₂ → k₁ = k₂)
    (hFF : ∀ i : ℤ, ((st.chiStageFiltration χ hS1).FF i).map (algebraMap st.algebra (Localization.AtPrime (qp.comap (st.chiStageFiltration χ hS1).includeBase))) =
      Ideal.span {y | ∃ b : Fin e →₀ ℕ, i ≤ ∑ k, (b k : ℤ) * ((chiLevel χ (d k) : ℕ) : ℤ) ∧
        ∏ k, algebraMap st.algebra (Localization.AtPrime (qp.comap (st.chiStageFiltration χ hS1).includeBase)) (t k) ^ b k = y}) :
    IsRegularLocalRing (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))) ∧
      ∀ a : Fin (r + 1) → Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM)),
        (∑ i ∈ Finset.univ.filter (fun i => ((st.chiStageFiltration χ hS1).next M j hM).tauElem i ∈ (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))),
          a i * algebraMap ((st.chiStageFiltration χ hS1).next M j hM).algebra (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM)))
            (((st.chiStageFiltration χ hS1).next M j hM).tauElem i)) ∈ IsLocalRing.maximalIdeal (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))) ^ 2 →
        ∀ i, ((st.chiStageFiltration χ hS1).next M j hM).tauElem i ∈ (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM)) →
          a i ∈ IsLocalRing.maximalIdeal (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))) := by
  have hOq' : IsNoetherianRing (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))) :=
    IsLocalization.isNoetherianRing ((qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))).primeCompl _ hA
  have hntR : Nontrivial R := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    apply (inferInstance : ((qp.comap (st.chiStageFiltration χ hS1).includeBase)).IsPrime).ne_top
    rw [Ideal.eq_top_iff_one]
    have h1 : (1 : st.algebra) = 0 := Subtype.ext (Subsingleton.elim _ _)
    rw [h1]
    exact Ideal.zero_mem _
  have hιa : ∀ k' (hk : st.tauElem k' ∈ (qp.comap (st.chiStageFiltration χ hS1).includeBase)), chiLevel χ (d (ι k' hk)) = (st.chiStageFiltration χ hS1).eps k' := by
    intro k' hk
    have hd : d (ι k' hk) = Pi.single k' 1 := by
      by_contra hne
      have h1 := (ht (ι k' hk)).1 (Pi.single k' 1) (Ne.symm hne)
      rw [hιτ k' hk] at h1
      have h2 : ((st.tauElem k' : st.algebra) : Laurent R r).coeff (Pi.single k' 1) = 1 := by
        show (Laurent.monomial (Pi.single k' 1) (1 : R)).coeff (Pi.single k' 1) = 1
        simp [Laurent.monomial, AddMonoidAlgebra.coeff_single]
      rw [h2] at h1
      exact one_ne_zero h1
    rw [hd]
    rfl
  obtain ⟨hregT, hindT⟩ := PhaseTwoLocal.isRegularLocalRing_quotient_plusT (k := k)
    (st.chiStageFiltration χ hS1) M j hM qp hqph hT hreg t d (fun k => chiLevel χ (d k)) ht hspan hdim hFF ι
    (fun k' hk => ⟨hιτ k' hk, hιa k' hk⟩) hιinj
  obtain ⟨φ, hφ⟩ := PhaseTwoLocal.exists_quotientEquiv_of_plusT_mem (st.chiStageFiltration χ hS1)
    (fun x l i hx hxi => AffineStage.chiFiltration_mem_of_congr st χ x l i hx hxi) M j hM qp hqph hT
  have := hregT
  have hregS : IsRegularLocalRing (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM)) ⧸ Ideal.span
      {algebraMap ((st.chiStageFiltration χ hS1).next M j hM).algebra (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM)))
        (((st.chiStageFiltration χ hS1).next M j hM).tauElem (Fin.last r))}) := IsRegularLocalRing.of_ringEquiv φ.symm
  have hlastmem : ((st.chiStageFiltration χ hS1).next M j hM).tauElem (Fin.last r) ∈ (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM)) := by
    rw [Ideal.mem_comap, AffineStage.StageFiltration.toPlus_tauElem_last (st.chiStageFiltration χ hS1)]
    exact Ideal.pow_mem_of_mem _ hT _ (by have := (st.chiStageFiltration χ hS1).one_le_nu; omega)
  have hS : (algebraMap ((st.chiStageFiltration χ hS1).next M j hM).algebra (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))) (((st.chiStageFiltration χ hS1).next M j hM).tauElem (Fin.last r))) ∈ IsLocalRing.maximalIdeal (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))) :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))) _ _).2 hlastmem
  have hSnz : (algebraMap ((st.chiStageFiltration χ hS1).next M j hM).algebra (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))) (((st.chiStageFiltration χ hS1).next M j hM).tauElem (Fin.last r))) ∈ nonZeroDivisors (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))) :=
    IsLocalization.map_nonZeroDivisors_le ((qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))).primeCompl (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM)))
      ⟨_, tauElem_last_mem_nonZeroDivisors, rfl⟩
  let σ := (Fintype.equivFin {k' : Fin r //
    (st.chiStageFiltration χ hS1).toPlus M j hM (((st.chiStageFiltration χ hS1).next M j hM).tauElem (Fin.castSucc k')) ∈ qp}).symm
  have hzm : ∀ i, algebraMap ((st.chiStageFiltration χ hS1).next M j hM).algebra (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM)))
      (((st.chiStageFiltration χ hS1).next M j hM).tauElem (Fin.castSucc (σ i).1)) ∈ IsLocalRing.maximalIdeal (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))) :=
    fun i => (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))) _ _).2 (Ideal.mem_comap.2 (σ i).2)
  have hTm : Ideal.span {(algebraMap (st.chiStageFiltration χ hS1).plus (Localization.AtPrime qp) (st.chiStageFiltration χ hS1).plusT)} ≤ IsLocalRing.maximalIdeal (Localization.AtPrime qp) := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ qp _).2 hT
  have hmapeq := map_maximalIdeal_quotient_eq (Ideal.span {(algebraMap (st.chiStageFiltration χ hS1).plus (Localization.AtPrime qp) (st.chiStageFiltration χ hS1).plusT)}) hTm
  rw [hmapeq] at hindT
  have hz := indep_transfer φ
    (fun i => Ideal.Quotient.mk (Ideal.span {(algebraMap ((st.chiStageFiltration χ hS1).next M j hM).algebra (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))) (((st.chiStageFiltration χ hS1).next M j hM).tauElem (Fin.last r)))}) (algebraMap ((st.chiStageFiltration χ hS1).next M j hM).algebra (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM)))
      (((st.chiStageFiltration χ hS1).next M j hM).tauElem (Fin.castSucc (σ i).1))))
    (fun k' => Ideal.Quotient.mk (Ideal.span {(algebraMap (st.chiStageFiltration χ hS1).plus (Localization.AtPrime qp) (st.chiStageFiltration χ hS1).plusT)}) (algebraMap (st.chiStageFiltration χ hS1).plus (Localization.AtPrime qp)
      ((st.chiStageFiltration χ hS1).toPlus M j hM (((st.chiStageFiltration χ hS1).next M j hM).tauElem (Fin.castSucc k')))))
    (fun k' => (st.chiStageFiltration χ hS1).toPlus M j hM (((st.chiStageFiltration χ hS1).next M j hM).tauElem (Fin.castSucc k')) ∈ qp) σ
    (fun i => hφ _) hindT
  obtain ⟨hreg', hind5⟩ := PhaseTwoLocal.isRegularLocalRing_of_quotient (algebraMap ((st.chiStageFiltration χ hS1).next M j hM).algebra (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))) (((st.chiStageFiltration χ hS1).next M j hM).tauElem (Fin.last r))) hS hSnz
    (fun i => algebraMap ((st.chiStageFiltration χ hS1).next M j hM).algebra (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM)))
      (((st.chiStageFiltration χ hS1).next M j hM).tauElem (Fin.castSucc (σ i).1))) hzm hz
  refine ⟨hreg', fun a ha i hi => indep_split (fun i => algebraMap ((st.chiStageFiltration χ hS1).next M j hM).algebra (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM)))
    (((st.chiStageFiltration χ hS1).next M j hM).tauElem i)) (fun i => ((st.chiStageFiltration χ hS1).next M j hM).tauElem i ∈ (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))) _
    (fun i => by simp) hlastmem
    (σ.trans (Equiv.subtypeEquivRight fun k' => Ideal.mem_comap.symm)) ?_ a ha i hi⟩
  intro a₀ a' h
  simp only [Equiv.trans_apply, Equiv.subtypeEquivRight_apply_coe] at h
  exact hind5 a₀ a' h

open Classical in

theorem regular_of_plusT_mem {k : Type*} [Field k]
    [Algebra k R] [NeZero n] [IsNoetherianRing R] (hn : 2 ≤ n) (hχ : Function.Surjective χ)
    (hS1 : st.S1) (hS2 : st.S2) (hS3 : st.S3) (hS6 : st.S6) (M j : ℕ) (hM : 1 ≤ M) (hj : 1 ≤ j)
    (q' : Ideal ((st.chiStageFiltration χ hS1).next M j hM).algebra) [q'.IsPrime]
    (hq' : ((st.chiStageFiltration χ hS1).next M j hM).IsPoint q')
    (qp : Ideal (st.chiStageFiltration χ hS1).plus) [qp.IsPrime]
    (hover : qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM) = q')
    (hq : st.IsPoint (qp.comap (st.chiStageFiltration χ hS1).includeBase))
    (hT : (st.chiStageFiltration χ hS1).plusT ∈ qp) :
    IsRegularLocalRing (Localization.AtPrime q') ∧
      (∀ a : Fin (r + 1) → Localization.AtPrime q',
        (∑ i ∈ Finset.univ.filter
            (fun i => ((st.chiStageFiltration χ hS1).next M j hM).tauElem i ∈ q'),
          a i * algebraMap _ (Localization.AtPrime q')
            (((st.chiStageFiltration χ hS1).next M j hM).tauElem i)) ∈
          IsLocalRing.maximalIdeal (Localization.AtPrime q') ^ 2 →
        ∀ i, ((st.chiStageFiltration χ hS1).next M j hM).tauElem i ∈ q' →
          a i ∈ IsLocalRing.maximalIdeal (Localization.AtPrime q')) ∧
      ((degreeGroup (qp.comap (st.chiStageFiltration χ hS1).includeBase)).index ≠ 0 →
        0 < (degreeGroup q').index ∧
          (degreeGroup q').index <
            (degreeGroup (qp.comap (st.chiStageFiltration χ hS1).includeBase)).index) := by
  classical
  have hBB : IsNoetherianRing st.algebra := by
    have : Algebra.FiniteType R st.algebra := ⟨(Subalgebra.fg_top _).2 hS1⟩
    exact Algebra.FiniteType.isNoetherianRing R st.algebra
  have hA : IsNoetherianRing ((st.chiStageFiltration χ hS1).next M j hM).algebra := by
    have : Algebra.FiniteType R ((st.chiStageFiltration χ hS1).next M j hM).algebra :=
      ⟨(Subalgebra.fg_top _).2 ((st.chiStageFiltration χ hS1).next_S1 hS1 M j hM)⟩
    exact Algebra.FiniteType.isNoetherianRing R _
  obtain ⟨Q, -, -, hQh, -, huniq⟩ :=
    (st.chiStageFiltration χ hS1).exists_plus_prime hM q' hq'.2.1
  have hqph : IsHomogeneousIdealOf qp := (huniq qp inferInstance hover) ▸ hQh
  obtain ⟨hreg, hind⟩ := hS6 _ hq
  have hχ0 := AffineStage.chi_eq_zero_of_plusT_mem st χ hS1 qp hT
  obtain ⟨e, t, d, ι, ht, hspan, hdim, hιτ, hιinj⟩ :=
    PhaseTwoLocal.exists_homogeneous_regular_system st _ hq.2.1 hreg hind
  have hFF := fun i => AffineStage.span_core st χ _ hreg hχ0 t d ht hspan i
  subst hover
  obtain ⟨h1, h2⟩ := AffineStage.regular_of_plusT_mem_core st χ (k := k) hS1 M j hM hA qp hqph hT hreg
    t d ι ht hspan hdim hιτ hιinj hFF
  exact ⟨h1, h2, fun hfin => AffineStage.index_lt_of_plusT_mem st χ hn hS1 M j hM hj qp hT hq' t d ht hFF hfin⟩

end AffineStage

end LargeCharacteristic.Excellent

end
