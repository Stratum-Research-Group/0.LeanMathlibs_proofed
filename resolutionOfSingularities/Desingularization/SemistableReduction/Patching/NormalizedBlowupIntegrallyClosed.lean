import Desingularization.SemistableReduction.Patching.NormalizedBlowupCenter
namespace Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Submodule
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j}

theorem coe_ne_zero_of_not_mem {A : Subalgebra k K} {p : Ideal A} {b : A} (hb : b ∉ p) : (b : K) ≠ 0 :=
  fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact zero_mem _)

theorem mem_localizationAt_iff {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) {x : K} :
    x ∈ Desingularization.LogRegularModels.localizationAt A p ↔ ∃ a b : A, b ∉ p ∧ x = a / b := by
  have h1 : (1 : A) ∉ p := (Ideal.ne_top_iff_one p).1 hp.ne_top
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨b, hb, rfl⟩
      · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
      · exact ⟨1, b, hb, by simp⟩
    | algebraMap r => exact ⟨algebraMap k A r, 1, h1, by simp⟩
    | add x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a
      obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * t + s * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by
        push_cast; rw [div_add_div _ _ (coe_ne_zero_of_not_mem hs) (coe_ne_zero_of_not_mem ht)]⟩
    | mul x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a
      obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by
        push_cast; rw [div_mul_div_comm]⟩
  · rintro ⟨a, b, hb, rfl⟩
    rw [div_eq_mul_inv]
    exact mul_mem (le_localizationAt A p a.2) (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩))

theorem isUnitIn_localizationAt {A : Subalgebra k K} {p : Ideal A} {b : A} (hb : b ∉ p) :
    Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A p) (b : K) :=
  ⟨le_localizationAt _ p b.2, coe_ne_zero_of_not_mem hb, Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)⟩

theorem mem_localizationAt_of_isIntegral {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime)
    (hA : ∀ x : K, IsIntegral A x → x ∈ A)
    (x : K) (hx : IsIntegral (Desingularization.LogRegularModels.localizationAt A p) x) : x ∈ Desingularization.LogRegularModels.localizationAt A p := by
  letI : Algebra A (Desingularization.LogRegularModels.localizationAt A p) := (Subalgebra.inclusion (le_localizationAt A p)).toRingHom.toAlgebra
  haveI : IsScalarTower A (Desingularization.LogRegularModels.localizationAt A p) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsLocalization p.primeCompl (Desingularization.LogRegularModels.localizationAt A p) := by
    refine ⟨⟨fun y => ?_, fun z => ?_, fun {a b} h => ⟨1, ?_⟩⟩⟩
    · have u := isUnitIn_localizationAt y.2
      exact IsUnit.of_mul_eq_one ⟨_, u.2.2⟩ (Subtype.ext (mul_inv_cancel₀ u.2.1))
    · obtain ⟨a, b, hb, e⟩ := (mem_localizationAt_iff hp).1 z.2
      refine ⟨(a, ⟨b, hb⟩), Subtype.ext ?_⟩
      show (z : K) * b = a
      rw [e, div_mul_cancel₀ _ (coe_ne_zero_of_not_mem hb)]
    · rw [show a = b from Subtype.ext (congrArg Subtype.val h :)]
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization p.primeCompl x hx
  refine (mem_localizationAt_iff hp).2 ⟨⟨_, hA _ hm⟩, m, m.2, ?_⟩
  show x = ((m : A) : K) * x / _
  rw [mul_div_cancel_left₀ _ (coe_ne_zero_of_not_mem m.2)]

theorem mem_normalization_iff {A : Subalgebra k K} {x : K} : x ∈ Desingularization.LogRegularModels.normalization A ↔ IsIntegral A x := by
  refine ⟨fun hx => ?_, fun hx => Algebra.subset_adjoin hx⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hx
  | algebraMap r => exact isIntegral_algebraMap (R := A) (x := algebraMap k A r)
  | add x y _ _ a b => exact a.add b
  | mul x y _ _ a b => exact a.mul b

theorem normalizedBlowupIntegrallyClosed : NormalizedBlowupIntegrallyClosed k := by
  rintro K _ _ W J S ⟨R, -, f, -, -, A, rfl, ⟨p, hp, rfl⟩, -⟩
  refine mem_localizationAt_of_isIntegral hp fun x hx => mem_normalization_iff.2 ?_
  generalize Algebra.adjoin k ((R : Set K) ∪ (fun g => g / f) '' J R) = A at hx
  letI : Algebra A (Desingularization.LogRegularModels.normalization A) :=
    (Subalgebra.inclusion fun y hy =>
      mem_normalization_iff.2 (isIntegral_algebraMap (R := A) (x := ⟨y, hy⟩))).toRingHom.toAlgebra
  haveI : IsScalarTower A (Desingularization.LogRegularModels.normalization A) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.IsIntegral A (Desingularization.LogRegularModels.normalization A) :=
    ⟨fun y => (isIntegral_algebraMap_iff (B := K)).1 (mem_normalization_iff.1 y.2)⟩
  exact isIntegral_trans x hx

theorem isAdmissibleIdeal_top : F.IsAdmissibleIdeal F.X fun R => (R : Set K) :=
  ⟨fun A _ _ => ⟨{1}, Set.finite_singleton _, by simp, ⟨1, rfl, one_ne_zero⟩,
      fun R _ => (spanIn_singleton_one R).symm⟩,
   fun A _ _ _ => ⟨{1}, by simp, fun f hf => ⟨0, hf ▸ F.G.one⟩, fun R _ => (spanIn_singleton_one R).symm⟩,
   fun R _ f hf => by
    have : f ∈ R := mem_of_mem_span_of_subset (fun x hx => by
      obtain ⟨R', a, b, c⟩ := hx
      exact b.1 (subset_of_isCoherentIdeal F.inv F.idl a c)) f hf
    exact And.intro this ⟨1, subset_span (by simpa using this)⟩⟩

theorem isModelSelf_of_normalizedBlowupIsVariety (nv : NormalizedBlowupIsVariety k) : IsModelSelf k := by
  intro K _ _ j F
  refine ⟨_, isAdmissibleIdeal_top, Set.Subset.antisymm (fun R hR =>
    (nv K j F F.X _ F.var F.inv isAdmissibleIdeal_top.1 isAdmissibleIdeal_top.2.1).2.2.2.1 R hR (one_mem _)) ?_⟩
  rintro S ⟨R, hR, f, hf, f0, A, rfl, ⟨p, hp, rfl⟩, d⟩
  have un : ∀ x ∈ R, Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt _ p) x → Desingularization.LogRegularModels.IsUnitIn R x := fun x hx u => by
    by_contra h
    exact (d.2 ⟨hx, h⟩).2 u
  have uf : Desingularization.LogRegularModels.IsUnitIn R f := un f hf ⟨d.1 hf, f0, le_localizationAt _ p (mem_normalization_iff.2 (isIntegral_algebraMap
    (R := Algebra.adjoin k ((R : Set K) ∪ (fun g => g / f) '' R))
    (x := ⟨f⁻¹, Algebra.subset_adjoin (Or.inr ⟨1, one_mem R, one_div f⟩)⟩)))⟩
  have a0 : Algebra.adjoin k ((R : Set K) ∪ (fun g => g / f) '' R) ≤ R := Algebra.adjoin_le (by
    rintro x (hx | ⟨y, hy, rfl⟩)
    · exact hx
    · show y / f ∈ R
      rw [div_eq_mul_inv]
      exact mul_mem hy uf.2.2)
  have hn : ∀ x : K, IsIntegral R x → x ∈ R := by
    obtain ⟨A, a, -, ⟨q, hq, rfl⟩, -⟩ := F.inv R hR
    exact mem_localizationAt_of_isIntegral hq a.2.2
  have a1 : Desingularization.LogRegularModels.normalization (Algebra.adjoin k ((R : Set K) ∪ (fun g => g / f) '' R)) ≤ R :=
    fun x hx => hn x
      (IsIntegral.map_of_comp_eq (Subalgebra.inclusion a0).toRingHom (RingHom.id K) (by ext; rfl)
        (mem_normalization_iff.1 hx))
  have : Desingularization.LogRegularModels.localizationAt _ p = R := le_antisymm (Algebra.adjoin_le (by
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact a1 hx
    · exact (un b (a1 b.2) (isUnitIn_localizationAt hb)).2.2)) d.1
  rw [this]
  exact hR

open Classical in
noncomputable def trivialWithSupport (w : Desingularization.LogRegularModels.SeminormPoint k K) : Desingularization.LogRegularModels.SeminormPoint k K where
  R := w.R
  v x := if w.v x = 0 then 0 else 1
  junk x hx := if_pos (w.junk x hx)
  nonneg x := by split_ifs <;> norm_num
  one := by simp [w.one]
  mul x hx y hy := by rw [w.mul x hx y hy]; by_cases a : w.v x = 0 <;> by_cases b : w.v y = 0 <;> simp [a, b]
  add x hx y hy := by
    have := w.add x hx y hy
    by_cases a : w.v x = 0 <;> by_cases b : w.v y = 0 <;> by_cases c : w.v (x + y) = 0 <;> simp [a, b, c]
    rw [a, b, max_self] at this
    exact (c (le_antisymm this (w.nonneg _))).elim
  triv c := by split_ifs <;> norm_num
  supp x hx := by rw [← w.supp x hx]; by_cases a : w.v x = 0 <;> simp [a]

theorem trivialWithSupport_toFun_le_one_and_lt_one_iff (w : Desingularization.LogRegularModels.SeminormPoint k K) (x : K) : (trivialWithSupport w).v x ≤ 1 ∧ ((trivialWithSupport w).v x < 1 ↔ w.v x = 0) := by
  by_cases a : w.v x = 0 <;> simp [trivialWithSupport, a]

theorem existsMemIdealValuationPos_of_normalizedBlowupIsVariety (nv : NormalizedBlowupIsVariety k) : ExistsMemIdealValuationPos k := by
  intro K _ _ j F J hJ w hw R hR c
  obtain ⟨A, a, -, hA, s⟩ := F.inv R hR
  obtain ⟨T, -, t2, -, t4⟩ := hJ.1 A a s
  have AR : A ≤ R := by
    obtain ⟨q, -, rfl⟩ := hA
    exact le_localizationAt A q
  have Aw := AR.trans c.1
  let p : Ideal A := { carrier := {x | w.v x = 0}
                       add_mem' := fun {x y} hx hy => le_antisymm
                         ((w.add _ (Aw x.2) _ (Aw y.2)).trans (max_le (le_of_eq hx) (le_of_eq hy)))
                         (w.nonneg _)
                       zero_mem' := toFun_zero c
                       smul_mem' := fun r x hx =>
                         (w.mul _ (Aw r.2) _ (Aw x.2)).trans (mul_eq_zero_of_right _ hx) }
  have hp : p.IsPrime := ⟨(Ideal.ne_top_iff_one p).2 fun h => one_ne_zero (w.one.symm.trans h),
    fun {x y} h => mul_eq_zero.1 ((w.mul _ (Aw x.2) _ (Aw y.2)).symm.trans h)⟩
  have u : ∀ b : A, b ∉ p → Desingularization.LogRegularModels.IsUnitIn w.R b := fun b hb => by
    by_contra h
    exact hb ((w.supp _ (Aw b.2)).2 h)
  have le : Desingularization.LogRegularModels.localizationAt A p ≤ w.R := Algebra.adjoin_le (by
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact Aw hx
    · exact (u b hb).2.2)
  have c1 : (trivialWithSupport w).HasCenter w.R :=
    ⟨le_rfl, fun f hf => ⟨(trivialWithSupport_toFun_le_one_and_lt_one_iff w f).1, (trivialWithSupport_toFun_le_one_and_lt_one_iff w f).2.trans (w.supp f hf)⟩⟩
  have c2 : (trivialWithSupport w).HasCenter (Desingularization.LogRegularModels.localizationAt A p) := ⟨le, fun f hf => ⟨(trivialWithSupport_toFun_le_one_and_lt_one_iff w f).1, (trivialWithSupport_toFun_le_one_and_lt_one_iff w f).2.trans
    ⟨fun h v => (w.supp f (le hf)).1 h ⟨le hf, v.2.1, le v.2.2⟩, fun h => by
      obtain ⟨x, b, hb, rfl⟩ := (mem_localizationAt_iff hp).1 hf
      by_cases hx : x ∈ p
      · rw [div_eq_mul_inv, w.mul _ (Aw x.2) _ (u b hb).2.2]
        exact mul_eq_zero_of_left hx _
      · exact (h ⟨hf, div_ne_zero (coe_ne_zero_of_not_mem hx) (coe_ne_zero_of_not_mem hb),
          (mem_localizationAt_iff hp).2 ⟨b, x, hx, inv_div _ _⟩⟩).elim⟩⟩⟩
  obtain ⟨-, -, -, m, b⟩ := nv K j F F.X _ F.var F.inv isAdmissibleIdeal_top.1 isAdmissibleIdeal_top.2.1
  have e : Desingularization.LogRegularModels.localizationAt A p = w.R := (b (trivialWithSupport w) ⟨_, hw.1, c1⟩ ⟨w.R, hw.1, rfl, one_mem _⟩).unique
    ⟨m _ (s ⟨p, hp, rfl⟩) (one_mem _), c2⟩ ⟨m _ hw.1 (one_mem _), c1⟩
  have h1 : (1 : K) ∈ Desingularization.LogRegularModels.pullback F.X F.π w.R := subset_span ⟨w.R, hw.1, ⟨le_rfl, subset_rfl⟩, hw.2.1⟩
  obtain ⟨-, n, hn⟩ := hJ.2.2 _ hw.1 h1
  rw [one_pow, spanIn_eq_self_of_isCoherentIdeal F.inv hJ.1 hw.1, t4 w.R ⟨p, hp, e.symm⟩] at hn
  by_contra h
  push Not at h
  have := (toFun_le_of_mem_span c1 (t2.trans Aw) le_rfl (fun f hf => by
    have : w.v f = 0 := le_antisymm (h f (t4 R hA ▸ subset_span hf)) (w.nonneg f)
    simp [trivialWithSupport, this]) 1 hn).2
  rw [(trivialWithSupport w).one] at this
  norm_num at this

end Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
