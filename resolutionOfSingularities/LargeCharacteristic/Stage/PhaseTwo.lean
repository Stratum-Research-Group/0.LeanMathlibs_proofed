import Desingularization.MathlibCompat.RingHom
import LargeCharacteristic.Stage.GeneralStep
import LargeCharacteristic.Stage.PhaseTwoLocal

noncomputable section

namespace LargeCharacteristic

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

private theorem zmod_val_nsmul_le {n : ℕ} (z : ZMod n) (m : ℕ) : (m • z).val ≤ m * z.val := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [succ_nsmul, Nat.succ_mul]
    exact (ZMod.val_add_le _ _).trans (by omega)

private theorem zmod_val_sum_le {n : ℕ} {ι : Type*} (s : Finset ι) (z : ι → ZMod n) :
    (∑ k ∈ s, z k).val ≤ ∑ k ∈ s, (z k).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    exact (ZMod.val_add_le _ _).trans (by omega)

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

private theorem isHomogeneousOfDegree_pow {x : Laurent R r} {a : Fin r → ℤ}
    (hx : x.IsHomogeneousOfDegree a) (m : ℕ) : (x ^ m).IsHomogeneousOfDegree (m • a) := by
  induction m with
  | zero => simpa using isHomogeneousOfDegree_one
  | succ m ih =>
    rw [pow_succ, succ_nsmul]
    exact isHomogeneousOfDegree_mul ih hx

private theorem isHomogeneousOfDegree_zero (a : Fin r → ℤ) :
    (0 : Laurent R r).IsHomogeneousOfDegree a := fun _ _ => by simp

private theorem component_add (x y : Laurent R r) (l : Fin r → ℤ) :
    component (x + y) l = component x l + component y l := by
  simp [component, monomial, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.single_add]

private theorem component_smul (c : R) (x : Laurent R r) (l : Fin r → ℤ) :
    component (c • x) l = c • component x l := by
  simp [component, monomial, AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.smul_single]

private theorem component_zero (l : Fin r → ℤ) : component (0 : Laurent R r) l = 0 := by
  simp [component, monomial]

private theorem component_self {x : Laurent R r} {d : Fin r → ℤ}
    (hx : x.IsHomogeneousOfDegree d) : component x d = x :=
  (eq_monomial_of_isHomogeneousOfDegree hx).symm

private theorem component_of_ne {x : Laurent R r} {d l : Fin r → ℤ}
    (hx : x.IsHomogeneousOfDegree d) (hl : l ≠ d) : component x l = 0 := by
  simp [component, hx l hl, monomial]

private theorem component_isHomogeneousOfDegree (x : Laurent R r) (l : Fin r → ℤ) :
    (component x l).IsHomogeneousOfDegree l :=
  monomial_isHomogeneousOfDegree _ _

end Laurent

namespace Laurent

private theorem algebraMap_isHomogeneousOfDegree (c : R) :
    (algebraMap R (Laurent R r) c).IsHomogeneousOfDegree 0 := by
  intro m hm
  simp [AddMonoidAlgebra.coe_algebraMap, AddMonoidAlgebra.coeff_single, Ne.symm hm]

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

def chiLevel {n : ℕ} (χ : (Fin r → ℤ) →+ ZMod n) (l : Fin r → ℤ) : ℕ :=
  (χ l).val

theorem exists_chi_of_ne_top (M : AddSubgroup (Fin r → ℤ)) (hM : M ≠ ⊤) (hfin : M.index ≠ 0) :
    ∃ n : ℕ, 2 ≤ n ∧ ∃ χ : (Fin r → ℤ) →+ ZMod n, Function.Surjective χ ∧ ∀ x ∈ M, χ x = 0 := by
  classical
  have h1 : M.index ≠ 1 := fun h => hM (AddSubgroup.index_eq_one.1 h)
  set p := M.index.minFac with hpdef
  have hp : p.Prime := Nat.minFac_prime h1
  have := Fact.mk hp
  let π : (Fin r → ℤ) →+ (Fin r → ZMod p) := AddMonoidHom.compLeft (Int.castAddHom (ZMod p)) (Fin r)
  have hπ : ∀ z i, π z i = (z i : ZMod p) := fun _ _ => rfl
  have hπs : Function.Surjective π := by
    intro v
    refine ⟨fun i => (v i).cast, ?_⟩
    funext i
    rw [hπ]
    exact ZMod.intCast_zmod_cast (v i)
  have hW : M.map π ≠ ⊤ := by
    intro hW
    have : M.FiniteIndex := ⟨hfin⟩
    have hdvd : p ∣ Nat.card ((Fin r → ℤ) ⧸ M) := by
      rw [← AddSubgroup.index_eq_card]
      exact Nat.minFac_dvd _
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' p hdvd
    have hsurj : Function.Surjective (fun y : (Fin r → ℤ) ⧸ M => p • y) := by
      intro y
      induction y using QuotientAddGroup.induction_on with
      | H z =>
        have hz : π z ∈ M.map π := hW ▸ AddSubgroup.mem_top _
        obtain ⟨m, hm, hmz⟩ := AddSubgroup.mem_map.1 hz
        have hd : ∀ i, (p : ℤ) ∣ (z - m) i := by
          intro i
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          have := congrFun hmz i
          rw [hπ, hπ] at this
          simp [this]
        refine ⟨((z - m : Fin r → ℤ) / fun _ => (p : ℤ) : Fin r → ℤ), ?_⟩
        have hw : p • ((z - m : Fin r → ℤ) / fun _ => (p : ℤ)) = z - m := by
          funext i
          simp only [Pi.smul_apply, Pi.div_apply, nsmul_eq_mul]
          exact Int.mul_ediv_cancel' (hd i)
        show p • ((QuotientAddGroup.mk _ : (Fin r → ℤ) ⧸ M)) = _
        rw [← QuotientAddGroup.mk_nsmul, hw, QuotientAddGroup.eq]
        simpa using M.neg_mem hm
    have hinj := (Finite.injective_iff_surjective.2 hsurj)
    have hx0 : x ≠ 0 := by
      intro h
      rw [h, addOrderOf_zero] at hx
      exact hp.one_lt.ne hx
    apply hx0
    apply hinj
    simp only [smul_zero]
    rw [← hx]
    exact addOrderOf_nsmul_eq_zero x
  obtain ⟨f, hf0, hfW⟩ := Submodule.exists_le_ker_of_lt_top
    (AddSubgroup.toZModSubmodule p (M.map π))
    (lt_top_iff_ne_top.2 (fun h => hW ((AddSubgroup.toZModSubmodule p).injective
      (h.trans (map_top (AddSubgroup.toZModSubmodule p)).symm))))
  refine ⟨p, hp.two_le, f.toAddMonoidHom.comp π, ?_, ?_⟩
  · obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
      by_contra h
      push Not at h
      exact hf0 (LinearMap.ext h)
    intro c
    obtain ⟨z, hz⟩ := hπs ((c * (f v)⁻¹) • v)
    refine ⟨z, ?_⟩
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, LinearMap.toAddMonoidHom_coe, hz,
      map_smul, smul_eq_mul]
    rw [mul_assoc, inv_mul_cancel₀ hv, mul_one]
  · intro x hx
    have : π x ∈ AddSubgroup.toZModSubmodule p (M.map π) :=
      (AddSubgroup.mem_toZModSubmodule p).2 (AddSubgroup.mem_map_of_mem π hx)
    exact hfW this

namespace AffineStage

variable (st : AffineStage R r)

def chiFiltration {n : ℕ} (χ : (Fin r → ℤ) →+ ZMod n) (i : ℤ) : Ideal st.algebra :=
  Ideal.span {x | ∃ (m : ℕ) (g : Fin m → st.algebra) (ls : Fin m → Fin r → ℤ),
    (∀ j, ((g j : st.algebra) : Laurent R r).IsHomogeneousOfDegree (ls j)) ∧
      i ≤ ∑ j, (chiLevel χ (ls j) : ℤ) ∧ ∏ j, g j = x}

variable {n : ℕ} (χ : (Fin r → ℤ) →+ ZMod n)

theorem chiFiltration_eq_top {i : ℤ} (hi : i ≤ 0) : st.chiFiltration χ i = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  exact Ideal.subset_span ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simpa using hi, by simp⟩

theorem chiFiltration_antitone : Antitone (st.chiFiltration χ) := fun _ _ h =>
  Ideal.span_mono fun _ ⟨m, g, ls, hg, hs, hx⟩ => ⟨m, g, ls, hg, h.trans hs, hx⟩

theorem mem_chiFiltration_of_isHomogeneousOfDegree {g : st.algebra} {l : Fin r → ℤ}
    (hg : (g : Laurent R r).IsHomogeneousOfDegree l) : g ∈ st.chiFiltration χ (chiLevel χ l) :=
  Ideal.subset_span ⟨1, fun _ => g, fun _ => l, fun _ => hg, by simp, by simp⟩

theorem chiFiltration_mul_le (i j : ℤ) :
    st.chiFiltration χ i * st.chiFiltration χ j ≤ st.chiFiltration χ (i + j) := by
  rw [chiFiltration, chiFiltration, Ideal.span_mul_span', Ideal.span_le]
  rintro _ ⟨_, ⟨m₁, g₁, l₁, hg₁, hs₁, rfl⟩, _, ⟨m₂, g₂, l₂, hg₂, hs₂, rfl⟩, rfl⟩
  refine Ideal.subset_span ⟨m₁ + m₂, Fin.append g₁ g₂, Fin.append l₁ l₂, ?_, ?_, ?_⟩
  · intro a
    refine Fin.addCases (fun b => ?_) (fun b => ?_) a
    · simpa using hg₁ b
    · simpa using hg₂ b
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    linarith
  · rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]

theorem tauElem_mem_chiFiltration (j : Fin r) :
    st.tauElem j ∈ st.chiFiltration χ (chiLevel χ (Pi.single j 1)) :=
  st.mem_chiFiltration_of_isHomogeneousOfDegree χ (Laurent.monomial_isHomogeneousOfDegree _ _)

private def compB (x : st.algebra) (l : Fin r → ℤ) : st.algebra :=
  ⟨Laurent.component (x : Laurent R r) l, st.algebra_isGraded _ x.2 l⟩

private theorem compB_add (x y : st.algebra) (l : Fin r → ℤ) :
    st.compB (x + y) l = st.compB x l + st.compB y l :=
  Subtype.ext (Laurent.component_add _ _ _)

private theorem compB_smul (c : R) (x : st.algebra) (l : Fin r → ℤ) :
    st.compB (c • x) l = c • st.compB x l :=
  Subtype.ext (Laurent.component_smul _ _ _)

private theorem compB_zero (l : Fin r → ℤ) : st.compB 0 l = 0 :=
  Subtype.ext (Laurent.component_zero _)

private theorem compB_mul_of_homog (a y : st.algebra) {d : Fin r → ℤ}
    (hy : (y : Laurent R r).IsHomogeneousOfDegree d) (l : Fin r → ℤ) :
    st.compB (a * y) l = st.compB a (l - d) * y :=
  Subtype.ext (Laurent.component_mul_of_isHomogeneousOfDegree _ _ hy l)

private theorem compB_self {y : st.algebra} {d : Fin r → ℤ}
    (hy : (y : Laurent R r).IsHomogeneousOfDegree d) : st.compB y d = y :=
  Subtype.ext (Laurent.component_self hy)

private theorem compB_of_ne {y : st.algebra} {d l : Fin r → ℤ}
    (hy : (y : Laurent R r).IsHomogeneousOfDegree d) (hl : l ≠ d) : st.compB y l = 0 :=
  Subtype.ext (Laurent.component_of_ne hy hl)

private theorem compB_sum {ι : Type*} (s : Finset ι) (x : ι → st.algebra) (l : Fin r → ℤ) :
    st.compB (∑ k ∈ s, x k) l = ∑ k ∈ s, st.compB (x k) l := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [compB_zero]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, compB_add, ih]

private theorem sum_compB (x : st.algebra) :
    ∑ m ∈ (x : Laurent R r).coeff.support, st.compB x m = x := by
  apply Subtype.ext
  rw [← Subalgebra.coe_val, map_sum]
  exact AddMonoidAlgebra.sum_coeff_single (x : Laurent R r)

private theorem isHomogeneousIdealOf_span (s : Set st.algebra)
    (hs : ∀ x ∈ s, (x : Laurent R r).IsHomogeneous) : IsHomogeneousIdealOf (Ideal.span s) := by
  have key : ∀ x ∈ Ideal.span s, ∀ (a : st.algebra) (l : Fin r → ℤ),
      st.compB (a * x) l ∈ Ideal.span s := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      intro a l
      obtain ⟨d, hd⟩ := hs y hy
      rw [st.compB_mul_of_homog a y hd l]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span hy)
    | zero =>
      intro a l
      rw [mul_zero, compB_zero]
      exact Ideal.zero_mem _
    | add y z _ _ hy hz =>
      intro a l
      rw [mul_add, compB_add]
      exact Ideal.add_mem _ (hy a l) (hz a l)
    | smul b y _ hy =>
      intro a l
      rw [smul_eq_mul, ← mul_assoc]
      exact hy (a * b) l
  intro x hx l hl
  have := key x hx 1 l
  rwa [one_mul] at this

private theorem coe_prod_pow {e : ℕ} (g : Fin e → st.algebra) (b : Fin e → ℕ) :
    ((∏ k, g k ^ b k : st.algebra) : Laurent R r) = ∏ k, (g k : Laurent R r) ^ b k := by
  rw [← Subalgebra.coe_val, map_prod]
  simp

private theorem chiLevel_sum_le {e : ℕ} (ds : Fin e → Fin r → ℤ) (b : Fin e → ℕ) :
    chiLevel χ (∑ k, b k • ds k) ≤ ∑ k, b k * chiLevel χ (ds k) := by
  unfold chiLevel
  rw [map_sum]
  refine (zmod_val_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [map_nsmul]
  exact zmod_val_nsmul_le _ _

private theorem homog_mem_monoSpan {e : ℕ} (g : Fin e → st.algebra) (ds : Fin e → Fin r → ℤ)
    (hg : ∀ k, ((g k : st.algebra) : Laurent R r).IsHomogeneousOfDegree (ds k))
    (hgen : Algebra.adjoin R (Set.range g) = ⊤) (x : st.algebra) (l : Fin r → ℤ) :
    st.compB x l ∈ monoSpan g (fun k => chiLevel χ (ds k)) (chiLevel χ l) := by
  have hx : x ∈ Subalgebra.toSubmodule (Algebra.adjoin R (Set.range g)) := by
    rw [hgen]
    trivial
  rw [Algebra.adjoin_eq_span] at hx
  induction hx using Submodule.span_induction generalizing l with
  | mem y hy =>
    obtain ⟨b, rfl⟩ := Submonoid.mem_closure_range_iff_of_fintype.1 hy
    have hh : ((∏ k, g k ^ b k : st.algebra) : Laurent R r).IsHomogeneousOfDegree
        (∑ k, b k • ds k) := by
      rw [st.coe_prod_pow]
      exact Laurent.isHomogeneousOfDegree_prod _ _ _ fun k _ =>
        Laurent.isHomogeneousOfDegree_pow (hg k) _
    by_cases hl : l = ∑ k, b k • ds k
    · subst hl
      rw [st.compB_self hh]
      refine Ideal.subset_span ⟨Finsupp.equivFunOnFinite.symm b, ?_, by simp⟩
      have := chiLevel_sum_le χ ds b
      simp only [Finsupp.coe_equivFunOnFinite_symm]
      exact_mod_cast this
    · rw [st.compB_of_ne hh hl]
      exact Ideal.zero_mem _
  | zero =>
    rw [compB_zero]
    exact Ideal.zero_mem _
  | add y z _ _ hy hz =>
    rw [compB_add]
    exact Ideal.add_mem _ (hy l) (hz l)
  | smul c y _ hy =>
    rw [compB_smul, Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (hy l)

private theorem exists_homogeneous_generators (hS1 : st.S1) :
    ∃ (e : ℕ) (g : Fin e → st.algebra) (ds : Fin e → Fin r → ℤ),
      (∀ k, ((g k : st.algebra) : Laurent R r).IsHomogeneousOfDegree (ds k)) ∧
      Algebra.adjoin R (Set.range g) = ⊤ := by
  classical
  obtain ⟨t, ht⟩ := hS1
  let C : Finset (Laurent R r) :=
    t.biUnion fun x => x.coeff.support.image fun m => Laurent.component x m
  have hCmem : ∀ c ∈ C, c ∈ st.algebra := by
    intro c hc
    simp only [C, Finset.mem_biUnion, Finset.mem_image] at hc
    obtain ⟨x, hx, m, -, rfl⟩ := hc
    exact st.algebra_isGraded x (ht ▸ Algebra.subset_adjoin hx) m
  have hChom : ∀ c ∈ C, ∃ d, c.IsHomogeneousOfDegree d := by
    intro c hc
    simp only [C, Finset.mem_biUnion, Finset.mem_image] at hc
    obtain ⟨x, -, m, -, rfl⟩ := hc
    exact ⟨m, Laurent.component_isHomogeneousOfDegree x m⟩
  let g : Fin C.card → st.algebra := fun k =>
    ⟨(C.equivFin.symm k : Laurent R r), hCmem _ (C.equivFin.symm k).2⟩
  refine ⟨C.card, g, fun k => (hChom _ (C.equivFin.symm k).2).choose,
    fun k => (hChom _ (C.equivFin.symm k).2).choose_spec, ?_⟩
  have hC : st.algebra ≤ (Algebra.adjoin R (Set.range g)).map st.algebra.val := by
    rw [AlgHom.map_adjoin]
    refine le_trans (le_of_eq ht.symm) ?_
    rw [Algebra.adjoin_le_iff]
    intro x hx
    have hx' : x = ∑ m ∈ x.coeff.support, Laurent.component x m :=
      (AddMonoidAlgebra.sum_coeff_single x).symm
    rw [hx']
    refine Subalgebra.sum_mem _ fun m hm => Algebra.subset_adjoin ?_
    have hmem : Laurent.component x m ∈ C :=
      Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_image.2 ⟨m, hm, rfl⟩⟩
    refine ⟨g (C.equivFin ⟨_, hmem⟩), Set.mem_range_self _, ?_⟩
    simp [g]
  rw [eq_top_iff]
  rintro y -
  obtain ⟨z, hz, hzy⟩ := Subalgebra.mem_map.1 (hC y.2)
  have : z = y := Subtype.ext hzy
  exact this ▸ hz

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

private theorem chiFiltration_le_of_chi_eq_zero (q : Ideal st.algebra) [q.IsPrime]
    (hχ : ∀ m ∈ degreeGroup q, χ m = 0) {i : ℤ} (hi : 1 ≤ i) : st.chiFiltration χ i ≤ q := by
  classical
  rw [chiFiltration, Ideal.span_le]
  rintro _ ⟨m, g, ls, hg, hs, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, chiLevel χ (ls k) ≠ 0 := by
    by_contra h
    push Not at h
    simp [h] at hs
    omega
  have hgk : g k ∈ q := by
    by_contra hgq
    apply hk
    unfold chiLevel
    rw [hχ _ (AddSubgroup.subset_closure ⟨g k, hg k, hgq⟩), ZMod.val_zero]
  show ∏ j, g j ∈ q
  rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ k)]
  exact Ideal.mul_mem_right _ _ hgk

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
  have hcomp : ∀ s : st.algebra, s ∉ q → ∃ m, st.compB s m ∉ q := by
    intro s hs
    by_contra h
    push Not at h
    apply hs
    rw [← st.sum_compB s]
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
          ⟨st.compB (u * b) m, Laurent.component_isHomogeneousOfDegree _ _, hm⟩
        have hmdeg : chiLevel χ (m + l) = chiLevel χ l := by
          unfold chiLevel
          rw [map_add, hχ m (AddSubgroup.subset_closure hmq), zero_add]
        have heq : st.compB (u * b) m * y = ∑ k, st.compB (u * a k) (m + l - ds k) * t k := by
          have h2 : st.compB (u * b * y) (m + l) = st.compB (u * ∑ k, a k * t k) (m + l) := by
            rw [mul_assoc u b y]
            exact congrArg (fun z => st.compB z (m + l)) hu'
          rw [st.compB_mul_of_homog _ _ hy, add_sub_cancel_right, Finset.mul_sum, compB_sum] at h2
          rw [h2]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← mul_assoc, st.compB_mul_of_homog _ _ (ht k).1]
        have hterm : ∀ k, algebraMap st.algebra (Localization.AtPrime q) (st.compB (u * a k) (m + l - ds k) * t k) ∈
            monoSpan (fun k => algebraMap st.algebra (Localization.AtPrime q) (t k)) (fun k => chiLevel χ (ds k)) (chiLevel χ l) ⊔ IsLocalRing.maximalIdeal (Localization.AtPrime q) ^ (K + 1) := by
          intro k
          obtain ⟨v, hv, w, hw, hvw⟩ := Submodule.mem_sup.1
            (ih (st.compB (u * a k) (m + l - ds k)) (m + l - ds k)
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
        have hσy : algebraMap st.algebra (Localization.AtPrime q) (st.compB (u * b) m * y) ∈ monoSpan (fun k => algebraMap st.algebra (Localization.AtPrime q) (t k)) (fun k => chiLevel χ (ds k)) (chiLevel χ l) ⊔ IsLocalRing.maximalIdeal (Localization.AtPrime q) ^ (K + 1) := by
          rw [heq, RingHom.map_finsetSum]
          exact Ideal.sum_mem _ fun k _ => hterm k
        rw [map_mul] at hσy
        exact (Ideal.unit_mul_mem_iff_mem _
          (IsLocalization.map_units (Localization.AtPrime q)
            (⟨st.compB (u * b) m, hm⟩ : q.primeCompl))).1 hσy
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

theorem chiFiltration_isHomogeneous (i : ℤ) :
    IsHomogeneousIdealOf (st.chiFiltration χ i) := by
  apply st.isHomogeneousIdealOf_span
  rintro _ ⟨m, g, ls, hg, -, rfl⟩
  refine ⟨∑ j, ls j, ?_⟩
  have : ((∏ j, g j : st.algebra) : Laurent R r) = ∏ j, (g j : Laurent R r) := by
    rw [← Subalgebra.coe_val, map_prod]
  rw [this]
  exact Laurent.isHomogeneousOfDegree_prod _ _ _ fun j _ => hg j

theorem chiFiltration_eq_span_monomials {e : ℕ} (g : Fin e → st.algebra) (ds : Fin e → Fin r → ℤ)
    (hg : ∀ k, ((g k : st.algebra) : Laurent R r).IsHomogeneousOfDegree (ds k))
    (hgen : Algebra.adjoin R (Set.range g) = ⊤) (i : ℤ) :
    st.chiFiltration χ i = Ideal.span {x | ∃ b : Fin e →₀ ℕ,
      i ≤ ∑ k, (b k : ℤ) * (chiLevel χ (ds k) : ℤ) ∧ ∏ k, g k ^ b k = x} := by
  change _ = monoSpan g (fun k => chiLevel χ (ds k)) i
  apply le_antisymm
  · rw [chiFiltration, Ideal.span_le]
    rintro _ ⟨m, h, ls, hh, hs, rfl⟩
    have hmem : ∀ j, h j ∈ monoSpan g (fun k => chiLevel χ (ds k)) (chiLevel χ (ls j)) := by
      intro j
      have := st.homog_mem_monoSpan χ g ds hg hgen (h j) (ls j)
      rwa [st.compB_self (hh j)] at this
    exact monoSpan_antitone _ _ hs (filt_prod_mem _ (monoSpan_eq_top _ _ le_rfl)
      (monoSpan_mul _ _) Finset.univ h _ fun j _ => hmem j)
  · exact monoSpan_le _ _ _ (st.chiFiltration_eq_top χ le_rfl) (st.chiFiltration_antitone χ)
      (st.chiFiltration_mul_le χ) (fun k => st.mem_chiFiltration_of_isHomogeneousOfDegree χ (hg k)) i

theorem chiFiltration_fg [NeZero n] (hS1 : st.S1) :
    ∃ (s : ℕ) (h : Fin s → st.algebra) (ds : Fin s → Fin r → ℤ) (lev : Fin s → ℕ),
      (∀ a, ((h a : st.algebra) : Laurent R r).IsHomogeneousOfDegree (ds a) ∧ 1 ≤ lev a ∧
        lev a ≤ n ∧ h a ∈ st.chiFiltration χ (lev a)) ∧
      ∀ i : ℤ, st.chiFiltration χ i = Ideal.span {x | ∃ b : Fin s →₀ ℕ,
        i ≤ ∑ a, (b a : ℤ) * (lev a : ℤ) ∧ ∏ a, h a ^ b a = x} := by
  classical
  obtain ⟨e, g, ds, hg, hgen⟩ := st.exists_homogeneous_generators hS1
  let lev : Fin e → ℕ := fun k => if chiLevel χ (ds k) = 0 then n else chiLevel χ (ds k)
  let h : Fin e → st.algebra := fun k => if chiLevel χ (ds k) = 0 then 0 else g k
  have hmem : ∀ k, h k ∈ st.chiFiltration χ (lev k) := by
    intro k
    by_cases hk : chiLevel χ (ds k) = 0
    · simp only [h, hk, if_true]
      exact Ideal.zero_mem _
    · simp only [h, lev, hk, if_false]
      exact st.mem_chiFiltration_of_isHomogeneousOfDegree χ (hg k)
  refine ⟨e, h, ds, lev, fun k => ⟨?_, ?_, ?_, hmem k⟩, fun i => ?_⟩
  · by_cases hk : chiLevel χ (ds k) = 0
    · simp only [h, hk, if_true]
      exact Laurent.isHomogeneousOfDegree_zero _
    · simp only [h, hk, if_false]
      exact hg k
  · by_cases hk : chiLevel χ (ds k) = 0
    · simp only [lev, hk, if_true]
      exact Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
    · simp only [lev, hk, if_false]
      omega
  · by_cases hk : chiLevel χ (ds k) = 0
    · simp [lev, hk]
    · simp only [lev, hk, if_false]
      exact (ZMod.val_lt _).le
  · change _ = monoSpan h lev i
    apply le_antisymm
    · rw [st.chiFiltration_eq_span_monomials χ g ds hg hgen i]
      change monoSpan g (fun k => chiLevel χ (ds k)) i ≤ _
      refine monoSpan_le _ _ _ (monoSpan_eq_top _ _ le_rfl) (monoSpan_antitone _ _)
        (monoSpan_mul _ _) (fun k => ?_) i
      show g k ∈ monoSpan h lev ((chiLevel χ (ds k) : ℕ) : ℤ)
      by_cases hk : chiLevel χ (ds k) = 0
      · have h0 : ((chiLevel χ (ds k) : ℕ) : ℤ) = 0 := by exact_mod_cast hk
        rw [h0, monoSpan_eq_top _ _ le_rfl]
        trivial
      · have e1 : h k = g k := by simp [h, hk]
        have e2 : lev k = chiLevel χ (ds k) := by simp [lev, hk]
        have := mem_monoSpan h lev k
        rwa [e1, e2] at this
    · exact monoSpan_le _ _ _ (st.chiFiltration_eq_top χ le_rfl) (st.chiFiltration_antitone χ)
        (st.chiFiltration_mul_le χ) hmem i

theorem chiFiltration_trivial_of_S4 (Z : Set (Ideal R)) (hS4 : st.S4 Z) (hχ : χ ≠ 0)
    (x : Ideal R) [x.IsPrime] (hx : x ∈ Z) (i : ℤ) :
    ∃ a : R, a ∉ x ∧ algebraMap R st.algebra a ∈ st.chiFiltration χ i := by
  obtain ⟨l, hl⟩ : ∃ l, χ l ≠ 0 := by
    by_contra h
    push Not at h
    exact hχ (AddMonoidHom.ext h)
  obtain ⟨a, ha, hax⟩ := SetLike.not_le_iff_exists.1 (hS4 x hx l)
  obtain ⟨a', ha', hax'⟩ := SetLike.not_le_iff_exists.1 (hS4 x hx (-l))
  have hlev : 1 ≤ chiLevel χ l :=
    Nat.one_le_iff_ne_zero.2 (fun h => hl ((ZMod.val_eq_zero _).1 h))
  let u : st.algebra := ⟨Laurent.monomial l a, st.monomial_mem_algebra ha⟩
  let u' : st.algebra := ⟨Laurent.monomial (-l) a', st.monomial_mem_algebra ha'⟩
  have hu : u ∈ st.chiFiltration χ (chiLevel χ l) :=
    st.mem_chiFiltration_of_isHomogeneousOfDegree χ (Laurent.monomial_isHomogeneousOfDegree _ _)
  have hu' : u' ∈ st.chiFiltration χ 0 := by
    rw [st.chiFiltration_eq_top χ le_rfl]
    trivial
  have huu : u * u' = algebraMap R st.algebra (a * a') := by
    apply Subtype.ext
    show Laurent.monomial l a * Laurent.monomial (-l) a' = algebraMap R (Laurent R r) (a * a')
    simp [Laurent.monomial, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.coe_algebraMap]
  refine ⟨(a * a') ^ i.toNat, ?_, ?_⟩
  · intro h
    have h' := (inferInstance : x.IsPrime).mem_of_pow_mem _ h
    rcases (inferInstance : x.IsPrime).mem_or_mem h' with h'' | h''
    · exact hax h''
    · exact hax' h''
  · rw [map_pow, ← huu, mul_pow]
    have h1 := filt_pow_mem _ (st.chiFiltration_eq_top χ le_rfl) (st.chiFiltration_mul_le χ) hu
      i.toNat
    have h2 := filt_pow_mem _ (st.chiFiltration_eq_top χ le_rfl) (st.chiFiltration_mul_le χ) hu'
      i.toNat
    have h3 := st.chiFiltration_mul_le χ _ _ (Ideal.mul_mem_mul h1 h2)
    refine st.chiFiltration_antitone χ ?_ h3
    have : i ≤ (i.toNat : ℤ) := Int.self_le_toNat i
    have : (1 : ℤ) ≤ chiLevel χ l := by exact_mod_cast hlev
    nlinarith

theorem chiFiltration_map_eq_top (q : Ideal st.algebra) [q.IsPrime] (hq : st.IsPoint q)
    (hχ : ¬ ∀ m ∈ degreeGroup q, χ m = 0) (i : ℤ) :
    (st.chiFiltration χ i).map (algebraMap st.algebra (Localization.AtPrime q)) = ⊤ := by
  obtain ⟨l, ⟨y, hy, hyq⟩, hχl⟩ := st.exists_mem_degreeSet_of_not χ q hχ
  have hlev : 1 ≤ chiLevel χ l :=
    Nat.one_le_iff_ne_zero.2 (fun h => hχl ((ZMod.val_eq_zero _).1 h))
  have hmem := filt_pow_mem _ (st.chiFiltration_eq_top χ le_rfl) (st.chiFiltration_mul_le χ)
    (st.mem_chiFiltration_of_isHomogeneousOfDegree χ hy) i.toNat
  have hmem' : y ^ i.toNat ∈ st.chiFiltration χ i := by
    refine st.chiFiltration_antitone χ ?_ hmem
    have : i ≤ (i.toNat : ℤ) := Int.self_le_toNat i
    have : (1 : ℤ) ≤ chiLevel χ l := by exact_mod_cast hlev
    nlinarith
  have hnq : y ^ i.toNat ∈ q.primeCompl := fun h =>
    hyq ((inferInstance : q.IsPrime).mem_of_pow_mem _ h)
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hmem')
    (IsLocalization.map_units (Localization.AtPrime q) ⟨_, hnq⟩)

theorem chiFiltration_map_eq_span_monomials (hS1 : st.S1) (q : Ideal st.algebra) [q.IsPrime]
    (hq : st.IsPoint q) (hreg : IsRegularLocalRing (Localization.AtPrime q))
    (hχ : ∀ m ∈ degreeGroup q, χ m = 0) {e : ℕ} (t : Fin e → st.algebra) (ds : Fin e → Fin r → ℤ)
    (ht : ∀ k, ((t k : st.algebra) : Laurent R r).IsHomogeneousOfDegree (ds k) ∧ t k ∈ q)
    (hspan : Ideal.span (Set.range (fun k => algebraMap st.algebra (Localization.AtPrime q) (t k))) =
      IsLocalRing.maximalIdeal (Localization.AtPrime q))
    (hdim : Module.finrank (IsLocalRing.ResidueField (Localization.AtPrime q))
      (IsLocalRing.CotangentSpace (Localization.AtPrime q)) = e) (i : ℤ) :
    (st.chiFiltration χ i).map (algebraMap st.algebra (Localization.AtPrime q)) =
      Ideal.span {y | ∃ b : Fin e →₀ ℕ, i ≤ ∑ k, (b k : ℤ) * (chiLevel χ (ds k) : ℤ) ∧
        ∏ k, algebraMap st.algebra (Localization.AtPrime q) (t k) ^ b k = y} := by
  exact st.span_core χ q hreg hχ t ds ht hspan i

theorem chiFiltration_map_of_isLocalization {R' : Type*} [CommRing R'] (st' : AffineStage R' r)
    (ρ : R →+* R') (φ : st.algebra →+* st'.algebra)
    (hφ : ∀ (x : st.algebra) (l : Fin r → ℤ),
      (φ x : Laurent R' r).coeff l = ρ ((x : Laurent R r).coeff l))
    (a : R) (hloc : letI := φ.toAlgebra; IsLocalization.Away (algebraMap R st.algebra a) st'.algebra)
    (i : ℤ) : st'.chiFiltration χ i = (st.chiFiltration χ i).map φ := by
  letI := φ.toAlgebra
  have : IsLocalization.Away (algebraMap R st.algebra a) st'.algebra := hloc
  have hhom : ∀ (x : st.algebra) (l : Fin r → ℤ), (x : Laurent R r).IsHomogeneousOfDegree l →
      (φ x : Laurent R' r).IsHomogeneousOfDegree l := by
    intro x l hx m hm
    rw [hφ, hx m hm, map_zero]
  apply le_antisymm
  · rw [chiFiltration, Ideal.span_le]
    rintro _ ⟨m, y, ls, hy, hs, rfl⟩
    have hA : ((φ (algebraMap R st.algebra a) : st'.algebra) : Laurent R' r).IsHomogeneousOfDegree 0 :=
      hhom _ 0 (Laurent.algebraMap_isHomogeneousOfDegree a)
    have key : ∀ j, ∃ (k : ℕ) (x : st.algebra), (x : Laurent R r).IsHomogeneousOfDegree (ls j) ∧
        y j * φ (algebraMap R st.algebra a) ^ k = φ x := by
      intro j
      obtain ⟨k, z, hz⟩ := IsLocalization.Away.surj (algebraMap R st.algebra a) (y j)
      have hz' : y j * φ (algebraMap R st.algebra a) ^ k = φ z := hz
      refine ⟨k, st.compB z (ls j), Laurent.component_isHomogeneousOfDegree _ _, ?_⟩
      have hhz : ((φ z : st'.algebra) : Laurent R' r).IsHomogeneousOfDegree (ls j) := by
        rw [← hz']
        have := Laurent.isHomogeneousOfDegree_mul (hy j) (Laurent.isHomogeneousOfDegree_pow hA k)
        simpa using this
      rw [hz']
      apply Subtype.ext
      apply AddMonoidAlgebra.coeff_injective
      ext m'
      by_cases hm : m' = ls j
      · subst hm
        rw [hφ, hφ]
        simp [compB, Laurent.component, Laurent.monomial, AddMonoidAlgebra.coeff_single]
      · rw [hhz m' hm, hφ]
        simp [compB, Laurent.component, Laurent.monomial, AddMonoidAlgebra.coeff_single, Ne.symm hm]
    choose k x hx hxy using key
    have hunit : IsUnit (φ (algebraMap R st.algebra a)) :=
      IsLocalization.Away.algebraMap_isUnit (algebraMap R st.algebra a)
    have hprod : (∏ j, y j) * φ (algebraMap R st.algebra a) ^ (∑ j, k j) = φ (∏ j, x j) := by
      rw [map_prod, ← Finset.prod_congr rfl (fun j _ => hxy j), Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum]
    have hmem : φ (∏ j, x j) ∈ (st.chiFiltration χ i).map φ :=
      Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨m, x, ls, hx, hs, rfl⟩)
    rw [← hprod] at hmem
    exact (Ideal.mul_unit_mem_iff_mem _ (hunit.pow _)).1 hmem
  · rw [Ideal.map_le_iff_le_comap, chiFiltration, Ideal.span_le]
    rintro _ ⟨m, y, ls, hy, hs, rfl⟩
    show φ (∏ j, y j) ∈ st'.chiFiltration χ i
    rw [map_prod]
    exact Ideal.subset_span ⟨m, fun j => φ (y j), ls, fun j => hhom _ _ (hy j), hs, rfl⟩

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
      st.compB (a * y) m ∈ st.chiFiltration χ (i + (E m - i) % n) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨p, g, ls, hg, hs, rfl⟩ := hy
      intro a m
      have hL : ((∏ j, g j : st.algebra) : Laurent R r).IsHomogeneousOfDegree (∑ j, ls j) := by
        rw [show ((∏ j, g j : st.algebra) : Laurent R r) = ∏ j, (g j : Laurent R r) by
          rw [← Subalgebra.coe_val, map_prod]]
        exact Laurent.isHomogeneousOfDegree_prod _ _ _ fun j _ => hg j
      rw [st.compB_mul_of_homog _ _ hL]
      have h1 : st.compB a (m - ∑ j, ls j) ∈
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
    rwa [one_mul, st.compB_self hx] at this

def chiStageFiltration [NeZero n] (hS1 : st.S1) : st.StageFiltration where
  N := n
  nu := n
  eps j := chiLevel χ (Pi.single j 1)
  FF := st.chiFiltration χ
  m := (st.chiFiltration_fg χ hS1).choose
  gen := (st.chiFiltration_fg χ hS1).choose_spec.choose
  lvl := (st.chiFiltration_fg χ hS1).choose_spec.choose_spec.choose_spec.choose
  one_le_N := Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  one_le_nu := Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  FF_of_nonpos _ hi := st.chiFiltration_eq_top χ hi
  FF_antitone := st.chiFiltration_antitone χ
  FF_mul := st.chiFiltration_mul_le χ
  FF_homogeneous := st.chiFiltration_isHomogeneous χ
  gen_homogeneous t :=
    ⟨_, ((st.chiFiltration_fg χ hS1).choose_spec.choose_spec.choose_spec.choose_spec.1 t).1⟩
  one_le_lvl t := ((st.chiFiltration_fg χ hS1).choose_spec.choose_spec.choose_spec.choose_spec.1 t).2.1
  lvl_le t := ((st.chiFiltration_fg χ hS1).choose_spec.choose_spec.choose_spec.choose_spec.1 t).2.2.1
  FF_eq_span := (st.chiFiltration_fg χ hS1).choose_spec.choose_spec.choose_spec.choose_spec.2
  tau_mem := st.tauElem_mem_chiFiltration χ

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

private theorem exists_mul_plusT_pow_eq_includeBase (M j : ℕ) (hM : 1 ≤ M)
    (y : (D.next M j hM).algebra)
    (hy : (y : Laurent R (r + 1)).IsHomogeneousOfDegree (D.next M j hM).lam) :
    ∃ x ∈ D.FF ((D.nu : ℤ) * j), D.toPlus M j hM y * D.plusT ^ (D.nu * j) = D.includeBase x := by
  classical
  have hvlast := D.degreeMap_next_lam_last M j hM
  have hz : ((D.toPlus M j hM y : D.plus) : Laurent R (r + 1)) =
      AddMonoidAlgebra.single (D.degreeMap (D.next M j hM).lam)
        ((y : Laurent R (r + 1)).coeff (D.next M j hM).lam) := by
    show AddMonoidAlgebra.mapDomain D.degreeMap (y : Laurent R (r + 1)) = _
    conv_lhs => rw [Laurent.eq_monomial_of_isHomogeneousOfDegree hy]
    simp only [Laurent.monomial, AddMonoidAlgebra.mapDomain_single]
  have hcmem : (y : Laurent R (r + 1)).coeff (D.next M j hM).lam ∈
      D.plusIdeal (D.degreeMap (D.next M j hM).lam) := by
    have h := (D.plusStage 1 0 le_rfl).mem_algebra.1 (D.toPlus M j hM y).2
      (D.degreeMap (D.next M j hM).lam)
    rw [hz] at h
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h
    exact h
  obtain ⟨-, hc2⟩ := Submodule.mem_inf.1 hcmem
  obtain ⟨x, hx, hxc⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hc2)
  rw [Submodule.restrictScalars_mem, hvlast, neg_neg] at hx
  refine ⟨x, hx, ?_⟩
  have hxc' : (x : Laurent R r) =
      AddMonoidAlgebra.single (Fin.init (D.degreeMap (D.next M j hM).lam))
        ((y : Laurent R (r + 1)).coeff (D.next M j hM).lam) := hxc
  apply Subtype.ext
  show ((D.toPlus M j hM y : D.plus) : Laurent R (r + 1)) *
      (Laurent.monomial (Pi.single (Fin.last r) 1) 1 : Laurent R (r + 1)) ^ (D.nu * j) =
    AddMonoidAlgebra.mapDomain baseDegree (x : Laurent R r)
  rw [hz, hxc', AddMonoidAlgebra.mapDomain_single]
  simp only [Laurent.monomial, AddMonoidAlgebra.single_pow, one_pow,
    AddMonoidAlgebra.single_mul_single, mul_one]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, hvlast]
    show _ = Fin.snoc (α := fun _ => ℤ) _ (0 : ℤ) (Fin.last r)
    rw [Fin.snoc_last]
    ring
  · simp only [Pi.add_apply, Pi.smul_apply,
      Pi.single_eq_of_ne (Fin.castSucc_ne_last i), smul_zero, add_zero]
    show _ = Fin.snoc (α := fun _ => ℤ) _ (0 : ℤ) (Fin.castSucc i)
    rw [Fin.snoc_castSucc]
    rfl

end StageFiltration

theorem chi_ne_zero_of_plusT_notMem [NeZero n] (hS1 : st.S1) (M j : ℕ) (hM : 1 ≤ M) (hj : 1 ≤ j)
    (q' : Ideal ((st.chiStageFiltration χ hS1).next M j hM).algebra)
    (hq' : ((st.chiStageFiltration χ hS1).next M j hM).IsPoint q')
    (qp : Ideal (st.chiStageFiltration χ hS1).plus) [qp.IsPrime]
    (hover : qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM) = q')
    (hT : (st.chiStageFiltration χ hS1).plusT ∉ qp) :
    ∃ m ∈ degreeGroup (qp.comap (st.chiStageFiltration χ hS1).includeBase), χ m ≠ 0 := by
  obtain ⟨y, hy, hyq⟩ := hq'.2.2
  have hzq : (st.chiStageFiltration χ hS1).toPlus M j hM y ∉ qp := by
    intro h
    apply hyq
    rw [← hover]
    exact Ideal.mem_comap.2 h
  obtain ⟨x, hx, hprod⟩ := (st.chiStageFiltration χ hS1).exists_mul_plusT_pow_eq_includeBase M j hM y hy
  have hFF : (st.chiStageFiltration χ hS1).FF = st.chiFiltration χ := rfl
  have hnu : (st.chiStageFiltration χ hS1).nu = n := rfl
  rw [hFF, hnu] at hx
  have hxq : x ∉ qp.comap (st.chiStageFiltration χ hS1).includeBase := by
    intro h
    rw [Ideal.mem_comap, ← hprod] at h
    rcases (inferInstance : qp.IsPrime).mem_or_mem h with h' | h'
    · exact hzq h'
    · exact hT ((inferInstance : qp.IsPrime).mem_of_pow_mem _ h')
  by_contra hne
  push Not at hne
  have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast NeZero.one_le
  have hj1 : (1 : ℤ) ≤ j := by exact_mod_cast hj
  have h1 : (1 : ℤ) ≤ (n : ℤ) * j := by nlinarith
  exact hxq (st.chiFiltration_le_of_chi_eq_zero χ _ hne h1 hx)

namespace StageFiltration

variable {st : AffineStage R r} (D : st.StageFiltration)

private theorem degreeMap_snoc (l : Fin r → ℤ) (K : ℤ) :
    D.degreeMap (Fin.snoc l K) = Fin.snoc l ((D.nu : ℤ) * K - ∑ i, (D.eps i : ℤ) * l i) := by
  simp only [degreeMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Fin.init_snoc, Fin.snoc_last]

private theorem init_degreeMap (v : Fin (r + 1) → ℤ) : Fin.init (D.degreeMap v) = Fin.init v := by
  simp only [degreeMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Fin.init_snoc]

private theorem exists_includeBase_of_homogeneous (M j : ℕ) (hM : 1 ≤ M)
    (y : (D.next M j hM).algebra) {v : Fin (r + 1) → ℤ}
    (hy : (y : Laurent R (r + 1)).IsHomogeneousOfDegree v) :
    ∃ x ∈ D.FF (-(D.degreeMap v (Fin.last r))),
      (x : Laurent R r).IsHomogeneousOfDegree (Fin.init v) ∧
      D.toPlus M j hM y * D.plusT ^ (-(D.degreeMap v (Fin.last r))).toNat =
        D.includeBase x * D.plusT ^ (D.degreeMap v (Fin.last r)).toNat := by
  classical
  have hz : ((D.toPlus M j hM y : D.plus) : Laurent R (r + 1)) =
      AddMonoidAlgebra.single (D.degreeMap v) ((y : Laurent R (r + 1)).coeff v) := by
    show AddMonoidAlgebra.mapDomain D.degreeMap (y : Laurent R (r + 1)) = _
    conv_lhs => rw [Laurent.eq_monomial_of_isHomogeneousOfDegree hy]
    simp only [Laurent.monomial, AddMonoidAlgebra.mapDomain_single]
  have hcmem : (y : Laurent R (r + 1)).coeff v ∈ D.plusIdeal (D.degreeMap v) := by
    have h := (D.plusStage 1 0 le_rfl).mem_algebra.1 (D.toPlus M j hM y).2 (D.degreeMap v)
    rw [hz] at h
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h
    exact h
  obtain ⟨-, hc2⟩ := Submodule.mem_inf.1 hcmem
  obtain ⟨x, hx, hxc⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hc2)
  rw [Submodule.restrictScalars_mem] at hx
  have hxc' : (x : Laurent R r) =
      AddMonoidAlgebra.single (Fin.init v) ((y : Laurent R (r + 1)).coeff v) := by
    rw [← D.init_degreeMap v]
    exact hxc
  refine ⟨x, hx, ?_, ?_⟩
  · rw [hxc']
    exact Laurent.monomial_isHomogeneousOfDegree _ _
  apply Subtype.ext
  show ((D.toPlus M j hM y : D.plus) : Laurent R (r + 1)) *
      (Laurent.monomial (Pi.single (Fin.last r) 1) 1 : Laurent R (r + 1)) ^
        (-(D.degreeMap v (Fin.last r))).toNat =
    AddMonoidAlgebra.mapDomain baseDegree (x : Laurent R r) *
      (Laurent.monomial (Pi.single (Fin.last r) 1) 1 : Laurent R (r + 1)) ^
        (D.degreeMap v (Fin.last r)).toNat
  rw [hz, hxc', AddMonoidAlgebra.mapDomain_single]
  simp only [Laurent.monomial, AddMonoidAlgebra.single_pow, one_pow,
    AddMonoidAlgebra.single_mul_single, mul_one]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, nsmul_one]
    show _ = Fin.snoc (α := fun _ => ℤ) _ (0 : ℤ) (Fin.last r) + _
    rw [Fin.snoc_last]
    omega
  · simp only [Pi.add_apply, Pi.smul_apply,
      Pi.single_eq_of_ne (Fin.castSucc_ne_last i), smul_zero, add_zero]
    show _ = Fin.snoc (α := fun _ => ℤ) _ (0 : ℤ) (Fin.castSucc i)
    rw [Fin.snoc_castSucc, ← D.init_degreeMap v]
    rfl

end StageFiltration

namespace StageFiltration

variable {st : AffineStage R r} (D : st.StageFiltration)

private def initHom : (Fin (r + 1) → ℤ) →+ (Fin r → ℤ) where
  toFun := Fin.init
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem snoc_eq_add (l : Fin r → ℤ) (c : ℤ) :
    (Fin.snoc l c : Fin (r + 1) → ℤ) = Fin.snoc l 0 + c • (Fin.snoc 0 1 : Fin (r + 1) → ℤ) := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp
  · simp

private theorem toPlus_monomial_snoc (M j : ℕ) (hM : 1 ≤ M) (x : st.algebra) (l : Fin r → ℤ)
    (hx : (x : Laurent R r).IsHomogeneousOfDegree l) (K : ℤ)
    (hK : ∑ i, (D.eps i : ℤ) * l i ≤ (D.nu : ℤ) * K) :
    ∃ y : (D.next M j hM).algebra, (y : Laurent R (r + 1)).IsHomogeneousOfDegree (Fin.snoc l K) ∧
      D.toPlus M j hM y =
        D.includeBase x * D.plusT ^ ((D.nu : ℤ) * K - ∑ i, (D.eps i : ℤ) * l i).toNat := by
  classical
  set a := (x : Laurent R r).coeff l
  have hxa : (x : Laurent R r) = AddMonoidAlgebra.single l a :=
    Laurent.eq_monomial_of_isHomogeneousOfDegree hx
  have ha : a ∈ (D.next M j hM).J (Fin.snoc l K) := by
    show a ∈ D.plusIdeal (D.degreeMap (Fin.snoc l K))
    rw [D.degreeMap_snoc]
    refine Submodule.mem_inf.2 ⟨?_, Submodule.mem_comap.2 ?_⟩
    · rw [Fin.init_snoc]
      exact x.2 l
    · rw [Fin.snoc_last, Fin.init_snoc, D.FF_of_nonpos _ (by linarith)]
      refine Submodule.mem_map.2 ⟨x, by simp, ?_⟩
      show (x : Laurent R r) = AddMonoidAlgebra.single l a
      exact hxa
  refine ⟨⟨Laurent.monomial (Fin.snoc l K) a, (D.next M j hM).monomial_mem_algebra ha⟩,
    Laurent.monomial_isHomogeneousOfDegree _ _, ?_⟩
  apply Subtype.ext
  show AddMonoidAlgebra.mapDomain D.degreeMap (Laurent.monomial (Fin.snoc l K) a) =
    AddMonoidAlgebra.mapDomain baseDegree (x : Laurent R r) *
      (Laurent.monomial (Pi.single (Fin.last r) 1) 1 : Laurent R (r + 1)) ^
        ((D.nu : ℤ) * K - ∑ i, (D.eps i : ℤ) * l i).toNat
  rw [hxa]
  simp only [Laurent.monomial, AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_pow,
    one_pow, AddMonoidAlgebra.single_mul_single, mul_one, D.degreeMap_snoc]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [Fin.snoc_last, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, nsmul_one]
    show _ = Fin.snoc (α := fun _ => ℤ) l (0 : ℤ) (Fin.last r) + _
    rw [Fin.snoc_last]
    omega
  · simp only [Fin.snoc_castSucc, Pi.add_apply, Pi.smul_apply,
      Pi.single_eq_of_ne (Fin.castSucc_ne_last i), smul_zero, add_zero]
    show _ = Fin.snoc (α := fun _ => ℤ) l (0 : ℤ) (Fin.castSucc i)
    rw [Fin.snoc_castSucc]

private theorem mem_degreeGroup_next_iff (M j : ℕ) (hM : 1 ≤ M)
    (q' : Ideal (D.next M j hM).algebra) (qp : Ideal D.plus) [qp.IsPrime]
    (hover : qp.comap (D.toPlus M j hM) = q') (hT : D.plusT ∉ qp) (v : Fin (r + 1) → ℤ) :
    v ∈ degreeGroup q' ↔ Fin.init v ∈ degreeGroup (qp.comap D.includeBase) := by
  classical
  have hTpow : ∀ n : ℕ, D.plusT ^ n ∉ qp := fun n h =>
    hT ((inferInstance : qp.IsPrime).mem_of_pow_mem _ h)
  constructor
  · intro hv
    have hle : degreeGroup q' ≤ (degreeGroup (qp.comap D.includeBase)).comap initHom := by
      rw [degreeGroup, AddSubgroup.closure_le]
      rintro w ⟨y, hy, hyq⟩
      obtain ⟨x, -, hxh, hxe⟩ := D.exists_includeBase_of_homogeneous M j hM y hy
      show Fin.init w ∈ degreeGroup (qp.comap D.includeBase)
      refine AddSubgroup.subset_closure ⟨x, hxh, fun hx => ?_⟩
      have h1 : D.includeBase x * D.plusT ^ (D.degreeMap w (Fin.last r)).toNat ∈ qp :=
        Ideal.mul_mem_right _ _ (Ideal.mem_comap.1 hx)
      rw [← hxe] at h1
      rcases (inferInstance : qp.IsPrime).mem_or_mem h1 with h2 | h2
      · apply hyq
        rw [← hover]
        exact Ideal.mem_comap.2 h2
      · exact hTpow _ h2
    exact hle hv
  · intro hv
    have key : ∀ l ∈ degreeSet (qp.comap D.includeBase), ∀ K : ℤ,
        ∑ i, (D.eps i : ℤ) * l i ≤ (D.nu : ℤ) * K →
          (Fin.snoc l K : Fin (r + 1) → ℤ) ∈ degreeSet q' := by
      rintro l ⟨x, hx, hxq⟩ K hK
      obtain ⟨y, hy, hye⟩ := D.toPlus_monomial_snoc M j hM x l hx K hK
      refine ⟨y, hy, fun hyq => ?_⟩
      rw [← hover, Ideal.mem_comap, hye] at hyq
      rcases (inferInstance : qp.IsPrime).mem_or_mem hyq with h2 | h2
      · exact hxq (Ideal.mem_comap.2 h2)
      · exact hTpow _ h2
    have hnu : (1 : ℤ) ≤ D.nu := by exact_mod_cast D.one_le_nu
    have h0 : (0 : Fin r → ℤ) ∈ degreeSet (qp.comap D.includeBase) :=
      ⟨1, Laurent.isHomogeneousOfDegree_one,
        fun h => (inferInstance : (qp.comap D.includeBase).IsPrime).ne_top
          ((Ideal.eq_top_iff_one _).2 h)⟩
    have he : (Fin.snoc 0 1 : Fin (r + 1) → ℤ) ∈ degreeGroup q' :=
      AddSubgroup.subset_closure (key 0 h0 1 (by simp))
    have hbase : ∀ l ∈ degreeGroup (qp.comap D.includeBase),
        (Fin.snoc l 0 : Fin (r + 1) → ℤ) ∈ degreeGroup q' := by
      have hle : degreeGroup (qp.comap D.includeBase) ≤ (degreeGroup q').comap baseDegree := by
        rw [degreeGroup, AddSubgroup.closure_le]
        intro l hl
        set K : ℤ := |∑ i, (D.eps i : ℤ) * l i|
        have hK : ∑ i, (D.eps i : ℤ) * l i ≤ (D.nu : ℤ) * K := by
          have h1 := le_abs_self (∑ i, (D.eps i : ℤ) * l i)
          have h2 := abs_nonneg (∑ i, (D.eps i : ℤ) * l i)
          nlinarith
        have h1 := AddSubgroup.subset_closure (key l hl K hK)
        have h2 : (Fin.snoc l 0 : Fin (r + 1) → ℤ) =
            Fin.snoc l K - K • (Fin.snoc 0 1 : Fin (r + 1) → ℤ) := by
          rw [snoc_eq_add l K]
          abel
        show (Fin.snoc l 0 : Fin (r + 1) → ℤ) ∈ degreeGroup q'
        rw [h2]
        exact sub_mem h1 (AddSubgroup.zsmul_mem _ he K)
      exact fun l hl => hle hl
    rw [← Fin.snoc_init_self v, snoc_eq_add]
    exact add_mem (hbase _ hv) (AddSubgroup.zsmul_mem _ he _)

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

private theorem toPlus_tauElem_castSucc (M j : ℕ) (hM : 1 ≤ M) (k : Fin r) :
    ((D.toPlus M j hM ((D.next M j hM).tauElem (Fin.castSucc k)) : D.plus) : Laurent R (r + 1)) =
      AddMonoidAlgebra.mapDomain baseDegree ((st.tauElem k : st.algebra) : Laurent R r) *
        Laurent.monomial (Pi.single (Fin.last r) (-(D.eps k : ℤ))) 1 := by
  classical
  show AddMonoidAlgebra.mapDomain D.degreeMap
      (Laurent.monomial (Pi.single (Fin.castSucc k) 1) 1 : Laurent R (r + 1)) =
    AddMonoidAlgebra.mapDomain baseDegree (Laurent.monomial (Pi.single k 1) 1 : Laurent R r) *
      Laurent.monomial (Pi.single (Fin.last r) (-(D.eps k : ℤ))) 1
  simp only [Laurent.monomial, AddMonoidAlgebra.mapDomain_single,
    AddMonoidAlgebra.single_mul_single, mul_one]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [degreeMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Fin.snoc_last, Pi.add_apply,
      Pi.single_eq_same]
    have h1 : (Pi.single (Fin.castSucc k) 1 : Fin (r + 1) → ℤ) (Fin.last r) = 0 :=
      Pi.single_eq_of_ne (Fin.castSucc_ne_last k).symm _
    have h2 : ∀ i, Fin.init (Pi.single (Fin.castSucc k) 1 : Fin (r + 1) → ℤ) i =
        (Pi.single k 1 : Fin r → ℤ) i := by
      intro i
      simp only [Fin.init]
      by_cases hik : i = k
      · subst hik
        simp
      · rw [Pi.single_eq_of_ne (fun h => hik (Fin.castSucc_injective _ h)),
          Pi.single_eq_of_ne hik]
    simp only [h1, h2, mul_zero, zero_sub]
    show _ = Fin.snoc (α := fun _ => ℤ) (Pi.single k 1) (0 : ℤ) (Fin.last r) + _
    rw [Fin.snoc_last, zero_add]
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb
      simp [Pi.single_eq_of_ne hb]
    · simp
  · simp only [degreeMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Fin.snoc_castSucc, Pi.add_apply,
      Pi.single_eq_of_ne (Fin.castSucc_ne_last i), add_zero]
    show Fin.init (Pi.single (Fin.castSucc k) 1 : Fin (r + 1) → ℤ) i =
      Fin.snoc (α := fun _ => ℤ) (Pi.single k 1) (0 : ℤ) (Fin.castSucc i)
    rw [Fin.snoc_castSucc]
    simp only [Fin.init]
    by_cases hik : i = k
    · subst hik
      simp
    · rw [Pi.single_eq_of_ne (fun h => hik (Fin.castSucc_injective _ h)), Pi.single_eq_of_ne hik]

end StageFiltration

namespace StageFiltration

variable {st : AffineStage R r} (D : st.StageFiltration)

private theorem toPlus_tauElem_castSucc_mul (M j : ℕ) (hM : 1 ≤ M) (k : Fin r) :
    D.toPlus M j hM ((D.next M j hM).tauElem (Fin.castSucc k)) * D.plusT ^ D.eps k =
      D.includeBase (st.tauElem k) := by
  apply Subtype.ext
  show ((D.toPlus M j hM ((D.next M j hM).tauElem (Fin.castSucc k)) : D.plus) :
      Laurent R (r + 1)) * (Laurent.monomial (Pi.single (Fin.last r) 1) 1 : Laurent R (r + 1)) ^
        D.eps k = AddMonoidAlgebra.mapDomain baseDegree ((st.tauElem k : st.algebra) : Laurent R r)
  rw [D.toPlus_tauElem_castSucc, mul_assoc]
  conv_rhs => rw [← mul_one (AddMonoidAlgebra.mapDomain baseDegree _)]
  congr 1
  simp only [Laurent.monomial, AddMonoidAlgebra.single_pow, one_pow,
    AddMonoidAlgebra.single_mul_single, mul_one, AddMonoidAlgebra.one_def]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp
  · simp [Pi.single_eq_of_ne (Fin.castSucc_ne_last i)]

private theorem tauElem_castSucc_mem_iff (M j : ℕ) (hM : 1 ≤ M) (qp : Ideal D.plus) [qp.IsPrime]
    (hT : D.plusT ∉ qp) (k : Fin r) :
    D.toPlus M j hM ((D.next M j hM).tauElem (Fin.castSucc k)) ∈ qp ↔
      st.tauElem k ∈ qp.comap D.includeBase := by
  rw [Ideal.mem_comap, ← D.toPlus_tauElem_castSucc_mul M j hM k]
  constructor
  · intro h
    exact Ideal.mul_mem_right _ _ h
  · intro h
    rcases (inferInstance : qp.IsPrime).mem_or_mem h with h' | h'
    · exact h'
    · exact absurd ((inferInstance : qp.IsPrime).mem_of_pow_mem _ h') hT

private theorem tauElem_last_notMem (M j : ℕ) (hM : 1 ≤ M) (qp : Ideal D.plus) [qp.IsPrime]
    (hT : D.plusT ∉ qp) : D.toPlus M j hM ((D.next M j hM).tauElem (Fin.last r)) ∉ qp := by
  rw [D.toPlus_tauElem_last]
  exact fun h => hT ((inferInstance : qp.IsPrime).mem_of_pow_mem _ h)

end StageFiltration

namespace StageFiltration

variable {st : AffineStage R r} (D : st.StageFiltration)

open Classical in
private theorem regular_next_of_plusT_notMem_core [IsNoetherianRing st.algebra]
    (M j : ℕ) (hM : 1 ≤ M) (hA : IsNoetherianRing (D.next M j hM).algebra)
    (qp : Ideal D.plus) [qp.IsPrime] (hqph : IsHomogeneousIdealOf qp) (hT : D.plusT ∉ qp)
    (hq : IsHomogeneousIdealOf (qp.comap D.includeBase))
    (hreg : IsRegularLocalRing (Localization.AtPrime (qp.comap D.includeBase)))
    (hind : ∀ a : Fin r → Localization.AtPrime (qp.comap D.includeBase),
      (∑ k ∈ Finset.univ.filter (fun k => st.tauElem k ∈ qp.comap D.includeBase),
          a k * algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (st.tauElem k)) ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime (qp.comap D.includeBase)) ^ 2 →
      ∀ k, st.tauElem k ∈ qp.comap D.includeBase →
        a k ∈ IsLocalRing.maximalIdeal (Localization.AtPrime (qp.comap D.includeBase))) :
    IsRegularLocalRing (Localization.AtPrime (qp.comap (D.toPlus M j hM))) ∧
      (∀ a : Fin (r + 1) → Localization.AtPrime (qp.comap (D.toPlus M j hM)),
        (∑ i ∈ Finset.univ.filter
            (fun i => (D.next M j hM).tauElem i ∈ qp.comap (D.toPlus M j hM)),
          a i * algebraMap (D.next M j hM).algebra (Localization.AtPrime (qp.comap (D.toPlus M j hM)))
            ((D.next M j hM).tauElem i)) ∈
          IsLocalRing.maximalIdeal (Localization.AtPrime (qp.comap (D.toPlus M j hM))) ^ 2 →
        ∀ i, (D.next M j hM).tauElem i ∈ qp.comap (D.toPlus M j hM) →
          a i ∈ IsLocalRing.maximalIdeal (Localization.AtPrime (qp.comap (D.toPlus M j hM)))) := by
  have hOq' : IsNoetherianRing (Localization.AtPrime (qp.comap (D.toPlus M j hM))) :=
    IsLocalization.isNoetherianRing (qp.comap (D.toPlus M j hM)).primeCompl _ hA
  obtain ⟨e, t, d, ι, ht, hspan, hdim, hιτ, hιinj⟩ :=
    PhaseTwoLocal.exists_homogeneous_regular_system st (qp.comap D.includeBase) hq hreg hind
  have hlift : ∀ i, ∃ (y : (D.next M j hM).algebra) (c : ℤ),
      ((D.toPlus M j hM y : D.plus) : Laurent R (r + 1)) =
        AddMonoidAlgebra.mapDomain baseDegree ((t i : st.algebra) : Laurent R r) *
          Laurent.monomial (Pi.single (Fin.last r) c) 1 ∧
      ∀ k (hk : st.tauElem k ∈ qp.comap D.includeBase), ι k hk = i →
        y = (D.next M j hM).tauElem (Fin.castSucc k) := by
    intro i
    by_cases h : ∃ k, ∃ hk : st.tauElem k ∈ qp.comap D.includeBase, ι k hk = i
    · obtain ⟨k, hk, rfl⟩ := h
      refine ⟨(D.next M j hM).tauElem (Fin.castSucc k), -(D.eps k : ℤ), ?_, ?_⟩
      · rw [D.toPlus_tauElem_castSucc, hιτ k hk]
      · intro k' hk' hkk
        obtain rfl := hιinj k' k hk' hk hkk
        rfl
    · push Not at h
      set K : ℤ := |∑ l, (D.eps l : ℤ) * d i l|
      have hnu : (1 : ℤ) ≤ D.nu := by exact_mod_cast D.one_le_nu
      have hK : ∑ l, (D.eps l : ℤ) * d i l ≤ (D.nu : ℤ) * K := by
        have h1 := le_abs_self (∑ l, (D.eps l : ℤ) * d i l)
        have h2 := abs_nonneg (∑ l, (D.eps l : ℤ) * d i l)
        nlinarith
      obtain ⟨y, -, hye⟩ := D.toPlus_monomial_snoc M j hM (t i) (d i) (ht i).1 K hK
      refine ⟨y, (((D.nu : ℤ) * K - ∑ l, (D.eps l : ℤ) * d i l).toNat : ℤ), ?_,
        fun k hk hki => absurd hki (h k hk)⟩
      rw [hye]
      show AddMonoidAlgebra.mapDomain baseDegree ((t i : st.algebra) : Laurent R r) *
          (Laurent.monomial (Pi.single (Fin.last r) 1) 1 : Laurent R (r + 1)) ^ _ = _
      simp only [Laurent.monomial, AddMonoidAlgebra.single_pow, one_pow]
      congr 2
      funext l
      refine Fin.lastCases ?_ (fun l => ?_) l
      · simp
      · simp
  choose t' c ht' ht'τ using hlift
  have hspan' := PhaseTwoLocal.span_eq_maximalIdeal_of_plusT_notMem D M j hM qp hqph hT t d
    (fun i => (ht i).1) (fun i => (ht i).2) hspan t' c ht'
  have hdim' := PhaseTwoLocal.ringKrullDim_le_of_plusT_notMem D M j hM qp hT
  rw [hdim] at hdim'
  obtain ⟨hreg', hind'⟩ := PhaseTwoLocal.isRegularLocalRing_of_span_eq _ hspan' hdim'
  refine ⟨hreg', fun a ha i hi => ?_⟩
  obtain ⟨b, hb, hb0⟩ : ∃ b : Fin e → Localization.AtPrime (qp.comap (D.toPlus M j hM)),
      (∀ k (hk : st.tauElem k ∈ qp.comap D.includeBase), b (ι k hk) = a (Fin.castSucc k)) ∧
      ∀ i', (¬ ∃ k, ∃ hk : st.tauElem k ∈ qp.comap D.includeBase, ι k hk = i') → b i' = 0 := by
    refine ⟨fun i' => if h : ∃ k, ∃ hk : st.tauElem k ∈ qp.comap D.includeBase, ι k hk = i'
      then a (Fin.castSucc h.choose) else 0, ?_, ?_⟩
    · intro k hk
      have hex : ∃ k', ∃ hk' : st.tauElem k' ∈ qp.comap D.includeBase, ι k' hk' = ι k hk :=
        ⟨k, hk, rfl⟩
      simp only [dif_pos hex]
      obtain ⟨hk', hkk⟩ := hex.choose_spec
      rw [hιinj _ _ hk' hk hkk]
    · intro i' h
      simp only [dif_neg h]
  have hval : ∀ k (hk : st.tauElem k ∈ qp.comap D.includeBase),
      b (ι k hk) * algebraMap (D.next M j hM).algebra (Localization.AtPrime (qp.comap (D.toPlus M j hM))) (t' (ι k hk)) =
        a (Fin.castSucc k) * algebraMap (D.next M j hM).algebra (Localization.AtPrime (qp.comap (D.toPlus M j hM)))
          ((D.next M j hM).tauElem (Fin.castSucc k)) := by
    intro k hk
    rw [hb k hk, ht'τ _ k hk rfl]
  have hmemiff : ∀ i : Fin (r + 1), (D.next M j hM).tauElem i ∈ qp.comap (D.toPlus M j hM) ↔
      ∃ k, i = Fin.castSucc k ∧ st.tauElem k ∈ qp.comap D.includeBase := by
    intro i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · refine ⟨fun h => absurd (Ideal.mem_comap.1 h) (D.tauElem_last_notMem M j hM qp hT), ?_⟩
      rintro ⟨k, hk, -⟩
      exact absurd hk.symm (Fin.castSucc_ne_last k)
    · rw [Ideal.mem_comap, D.tauElem_castSucc_mem_iff M j hM qp hT k]
      refine ⟨fun h => ⟨k, rfl, h⟩, ?_⟩
      rintro ⟨k', hk', h⟩
      rwa [Fin.castSucc_injective _ hk']
  have hkey : ∀ i (hi : (D.next M j hM).tauElem i ∈ qp.comap (D.toPlus M j hM)),
      ∃ k, i = Fin.castSucc k ∧ st.tauElem k ∈ qp.comap D.includeBase := fun i hi => (hmemiff i).1 hi
  have hsum : ∑ i ∈ Finset.univ.filter
          (fun i => (D.next M j hM).tauElem i ∈ qp.comap (D.toPlus M j hM)),
        a i * algebraMap (D.next M j hM).algebra (Localization.AtPrime (qp.comap (D.toPlus M j hM)))
          ((D.next M j hM).tauElem i) =
      ∑ i', b i' * algebraMap (D.next M j hM).algebra
        (Localization.AtPrime (qp.comap (D.toPlus M j hM))) (t' i') := by
    refine Finset.sum_bij_ne_zero
      (fun i hi _ => ι (hkey i (Finset.mem_filter.1 hi).2).choose
        (hkey i (Finset.mem_filter.1 hi).2).choose_spec.2) ?_ ?_ ?_ ?_
    · intro i hi _
      exact Finset.mem_univ _
    · intro i₁ hi₁ _ i₂ hi₂ _ h
      have e₁ := (hkey i₁ (Finset.mem_filter.1 hi₁).2).choose_spec.1
      have e₂ := (hkey i₂ (Finset.mem_filter.1 hi₂).2).choose_spec.1
      rw [e₁, e₂, hιinj _ _ _ _ h]
    · intro i' _ hne
      by_cases h : ∃ k, ∃ hk : st.tauElem k ∈ qp.comap D.includeBase, ι k hk = i'
      · obtain ⟨k, hk, rfl⟩ := h
        have hmem : Fin.castSucc k ∈ Finset.univ.filter
            (fun i => (D.next M j hM).tauElem i ∈ qp.comap (D.toPlus M j hM)) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, (hmemiff _).2 ⟨k, rfl, hk⟩⟩
        refine ⟨Fin.castSucc k, hmem, ?_, ?_⟩
        · intro h0
          apply hne
          rw [hval k hk]
          exact h0
        · have e₁ := (hkey (Fin.castSucc k) (Finset.mem_filter.1 hmem).2).choose_spec.1
          have := Fin.castSucc_injective _ e₁
          have hιc : ∀ k₁ k₂ (h₁ : st.tauElem k₁ ∈ qp.comap D.includeBase)
              (h₂ : st.tauElem k₂ ∈ qp.comap D.includeBase), k₁ = k₂ → ι k₁ h₁ = ι k₂ h₂ := by
            rintro k₁ k₂ h₁ h₂ rfl
            rfl
          exact hιc _ _ _ _ this.symm
      · exfalso
        apply hne
        rw [hb0 i' h, zero_mul]
    · intro i hi _
      have e₁ := (hkey i (Finset.mem_filter.1 hi).2).choose_spec
      rw [hval _ e₁.2, ← e₁.1]
  rw [hsum] at ha
  have hall := hind' b ha
  obtain ⟨k, rfl, hk⟩ := (hmemiff i).1 hi
  rw [← hb k hk]
  exact hall _

end StageFiltration

open Classical in

theorem regular_of_plusT_notMem [NeZero n] [IsNoetherianRing R] (hn : 2 ≤ n)
    (hχ : Function.Surjective χ) (hS1 : st.S1) (hS2 : st.S2) (hS3 : st.S3) (hS6 : st.S6)
    (M j : ℕ) (hM : 1 ≤ M)
    (q' : Ideal ((st.chiStageFiltration χ hS1).next M j hM).algebra) [q'.IsPrime]
    (hq' : ((st.chiStageFiltration χ hS1).next M j hM).IsPoint q')
    (qp : Ideal (st.chiStageFiltration χ hS1).plus) [qp.IsPrime]
    (hover : qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM) = q')
    (hq : st.IsPoint (qp.comap (st.chiStageFiltration χ hS1).includeBase))
    (hT : (st.chiStageFiltration χ hS1).plusT ∉ qp) :
    IsRegularLocalRing (Localization.AtPrime q') ∧
      (∀ a : Fin (r + 1) → Localization.AtPrime q',
        (∑ i ∈ Finset.univ.filter
            (fun i => ((st.chiStageFiltration χ hS1).next M j hM).tauElem i ∈ q'),
          a i * algebraMap _ (Localization.AtPrime q')
            (((st.chiStageFiltration χ hS1).next M j hM).tauElem i)) ∈
          IsLocalRing.maximalIdeal (Localization.AtPrime q') ^ 2 →
        ∀ i, ((st.chiStageFiltration χ hS1).next M j hM).tauElem i ∈ q' →
          a i ∈ IsLocalRing.maximalIdeal (Localization.AtPrime q')) ∧
      ∀ v : Fin (r + 1) → ℤ, v ∈ degreeGroup q' ↔
        Fin.init v ∈ degreeGroup (qp.comap (st.chiStageFiltration χ hS1).includeBase) := by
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
  subst hover
  obtain ⟨h1, h2⟩ := (st.chiStageFiltration χ hS1).regular_next_of_plusT_notMem_core M j hM hA qp
    hqph hT hq.2.1 hreg hind
  exact ⟨h1, h2, fun v =>
    (st.chiStageFiltration χ hS1).mem_degreeGroup_next_iff M j hM _ qp rfl hT v⟩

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
    rw [D.degreeMap_snoc]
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
  simp only [Laurent.monomial, AddMonoidAlgebra.mapDomain_single, D.degreeMap_snoc, hK]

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
  obtain ⟨l, ⟨x, hx, hxq⟩, hχl⟩ := st.exists_mem_degreeSet_of_not χ _ hne
  have hlev : (1 : ℤ) ≤ chiLevel χ l := by
    have : chiLevel χ l ≠ 0 := fun h => hχl ((ZMod.val_eq_zero _).1 h)
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  have hx1 : x ∈ (st.chiStageFiltration χ hS1).FF 1 :=
    st.chiFiltration_antitone χ hlev (st.mem_chiFiltration_of_isHomogeneousOfDegree χ hx)
  obtain ⟨z, hz⟩ := (st.chiStageFiltration χ hS1).exists_plus_of_mem_FF x l hx 1 hx1
  have hzT : z * (st.chiStageFiltration χ hS1).plusT ^ 1 = (st.chiStageFiltration χ hS1).includeBase x := by
    apply Subtype.ext
    rw [MulMemClass.coe_mul, SubmonoidClass.coe_pow, hz,
      (st.chiStageFiltration χ hS1).single_snoc_mul_plusT_pow,
      (st.chiStageFiltration χ hS1).coe_includeBase_homog x l hx]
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
  have hχ0 := st.chi_eq_zero_of_plusT_mem χ hS1 qp hT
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
    obtain ⟨y, hy, hye⟩ := (st.chiStageFiltration χ hS1).exists_next_of_mem_FF M j hM x l hx 0 (E l / n) hx0
      (by show (n : ℤ) * (E l / n) - E l = -0; rw [Int.mul_ediv_cancel' hdvd]; simp)
    refine ⟨y, hy, fun hyq => hxq ?_⟩
    have hyx : (st.chiStageFiltration χ hS1).toPlus M j hM y = (st.chiStageFiltration χ hS1).includeBase x := by
      apply Subtype.ext
      rw [hye, (st.chiStageFiltration χ hS1).coe_includeBase_homog x l hx, neg_zero]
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
    rw [(st.chiStageFiltration χ hS1).degreeMap_next_lam_last M j hM]
    have h1 : (1 : ℤ) ≤ ((st.chiStageFiltration χ hS1).nu : ℤ) := by exact_mod_cast (st.chiStageFiltration χ hS1).one_le_nu
    have h2 : (1 : ℤ) ≤ j := by exact_mod_cast hj
    nlinarith
  obtain ⟨k₀, ha₀, hk₀⟩ := PhaseTwoLocal.exists_notMem_of_monomial_presentation (st.chiStageFiltration χ hS1) qp t
    (fun k => chiLevel χ (d k))
    (fun k => st.mem_chiFiltration_of_isHomogeneousOfDegree χ (ht k).1) hFF
    ((st.chiStageFiltration χ hS1).toPlus M j hM y₀) _ ((st.chiStageFiltration χ hS1).toPlus_isHomogeneous M j hM y₀ hy₀) hv hz₀q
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
  obtain ⟨w₀, hw₀, hw₀e⟩ := (st.chiStageFiltration χ hS1).exists_next_of_mem_FF M j hM (t k₀) (d k₀) (ht k₀).1
    (chiLevel χ (d k₀)) K₀ (st.mem_chiFiltration_of_isHomogeneousOfDegree χ (ht k₀).1) hK₀
  have hw₀q : w₀ ∉ (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM)) := by
    intro h
    refine hk₀ ((st.chiStageFiltration χ hS1).toPlus M j hM w₀) ?_ (Ideal.mem_comap.1 h)
    rw [hw₀e, StageFiltration.single_snoc_eq_mul, ← (st.chiStageFiltration χ hS1).coe_includeBase_homog _ _ (ht k₀).1]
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
private theorem regular_of_plusT_mem_core {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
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
  obtain ⟨hregT, hindT⟩ := PhaseTwoLocal.isRegularLocalRing_quotient_plusT (k := k) (p := p)
    (st.chiStageFiltration χ hS1) M j hM qp hqph hT hreg t d (fun k => chiLevel χ (d k)) ht hspan hdim hFF ι
    (fun k' hk => ⟨hιτ k' hk, hιa k' hk⟩) hιinj
  obtain ⟨φ, hφ⟩ := PhaseTwoLocal.exists_quotientEquiv_of_plusT_mem (st.chiStageFiltration χ hS1)
    (fun x l i hx hxi => st.chiFiltration_mem_of_congr χ x l i hx hxi) M j hM qp hqph hT
  have := hregT
  have hregS : IsRegularLocalRing (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM)) ⧸ Ideal.span
      {algebraMap ((st.chiStageFiltration χ hS1).next M j hM).algebra (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM)))
        (((st.chiStageFiltration χ hS1).next M j hM).tauElem (Fin.last r))}) := IsRegularLocalRing.of_ringEquiv φ.symm
  have hlastmem : ((st.chiStageFiltration χ hS1).next M j hM).tauElem (Fin.last r) ∈ (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM)) := by
    rw [Ideal.mem_comap, (st.chiStageFiltration χ hS1).toPlus_tauElem_last]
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

theorem regular_of_plusT_mem {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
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
  have hχ0 := st.chi_eq_zero_of_plusT_mem χ hS1 qp hT
  obtain ⟨e, t, d, ι, ht, hspan, hdim, hιτ, hιinj⟩ :=
    PhaseTwoLocal.exists_homogeneous_regular_system st _ hq.2.1 hreg hind
  have hFF := fun i => st.span_core χ _ hreg hχ0 t d ht hspan i
  subst hover
  obtain ⟨h1, h2⟩ := st.regular_of_plusT_mem_core χ (k := k) (p := p) hS1 M j hM hA qp hqph hT hreg
    t d ι ht hspan hdim hιτ hιinj hFF
  exact ⟨h1, h2, fun hfin => st.index_lt_of_plusT_mem χ hn hS1 M j hM hj qp hT hq' t d ht hFF hfin⟩

end AffineStage

end LargeCharacteristic

end
