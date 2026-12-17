import Foliation.AllRanks.Global.Stages.UnitIdealLocusEtaleChart
import Foliation.AllRanks.Global.Stages.InvariantMaximum
import Foliation.AllRanks.Global.InvariantIdeals.ReesValuationsOfStableIdeals
import Foliation.Compat.Algebra.ValuativeBlowupProperties

noncomputable section

namespace Foliation.AllRanks.Global.Stages.CentreLocus

open Desingularization.LogRegularModels Compat.Torification Resolution Stages Statement.RationalCharts

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem isUnit_subring_mk_iff {S : Subring E} {f : E} (hf : f ∈ S) :
    IsUnit (⟨f, hf⟩ : S) ↔ (f ≠ 0 ∧ f⁻¹ ∈ S) := by
  constructor
  · rintro ⟨u, hu⟩
    have h1 : f * (((u⁻¹ : Sˣ) : S) : E) = 1 := by
      have h := congrArg (fun z : S => (z : E)) u.mul_inv
      have hu' : ((u : S) : E) = f := by rw [hu]
      simp only [Subring.coe_mul, Subring.coe_one, hu'] at h
      exact h
    refine ⟨?_, ?_⟩
    · intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
    · rw [← eq_inv_of_mul_eq_one_right h1]; exact (((u⁻¹ : Sˣ) : S)).2
  · rintro ⟨h0, hinv⟩
    exact isUnit_iff_exists_inv.2 ⟨⟨f⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ h0)⟩

theorem div_mem_nonUnits_localizationAt {A : Subalgebra k E} {p : Ideal A} (hp : p.IsPrime) {a b : A} (ha : a ∈ p)
    (hb : b ∉ p) : (a : E) / b ∈ nonUnits (Desingularization.LogRegularModels.localizationAt A p) := by
  refine ⟨?_, ?_⟩
  · rw [div_eq_mul_inv]
    exact (Desingularization.LogRegularModels.localizationAt A p).mul_mem (InvariantIdeals.self_le_localizationAt A p a.2) (InvariantIdeals.inv_mem_localizationAt_of_not_mem b hb)
  · rintro ⟨-, h0, hinv⟩
    obtain ⟨c, d, hd, hcd⟩ := (InvariantIdeals.mem_localizationAt_iff_div hp).1 hinv
    have hb0 : (b : E) ≠ 0 := InvariantIdeals.coe_ne_zero_of_not_mem hb
    have hd0 : (d : E) ≠ 0 := InvariantIdeals.coe_ne_zero_of_not_mem hd
    have ha0 : (a : E) ≠ 0 := by
      intro h; apply h0; rw [h, zero_div]
    have e : (b : E) * d = a * c := by
      rw [inv_div, div_eq_div_iff ha0 hd0] at hcd
      linear_combination hcd
    have e' : b * d = a * c := Subtype.ext (by simpa using e)
    have hmem : b * d ∈ p := by rw [e']; exact p.mul_mem_right c ha
    rcases hp.mem_or_mem hmem with h | h
    · exact hb h
    · exact hd h

theorem exists_div_of_mem_nonUnits_localizationAt {A : Subalgebra k E} {p : Ideal A} (hp : p.IsPrime) {x : E}
    (hx : x ∈ nonUnits (Desingularization.LogRegularModels.localizationAt A p)) : ∃ a b : A, a ∈ p ∧ b ∉ p ∧ x = (a : E) / b := by
  obtain ⟨hxR, hxU⟩ := hx
  obtain ⟨a, b, hb, rfl⟩ := (InvariantIdeals.mem_localizationAt_iff_div hp).1 hxR
  refine ⟨a, b, ?_, hb, rfl⟩
  by_contra ha
  apply hxU
  have ha0 : (a : E) ≠ 0 := InvariantIdeals.coe_ne_zero_of_not_mem ha
  have hb0 : (b : E) ≠ 0 := InvariantIdeals.coe_ne_zero_of_not_mem hb
  refine ⟨hxR, div_ne_zero ha0 hb0, ?_⟩
  rw [inv_div, div_eq_mul_inv]
  exact (Desingularization.LogRegularModels.localizationAt A p).mul_mem (InvariantIdeals.self_le_localizationAt A p b.2) (InvariantIdeals.inv_mem_localizationAt_of_not_mem a ha)

theorem isLocalRing_localizationAt {A : Subalgebra k E} {p : Ideal A} (hp : p.IsPrime) :
    IsLocalRing (Desingularization.LogRegularModels.localizationAt A p).toSubring := by
  have key : ∀ z : (Desingularization.LogRegularModels.localizationAt A p).toSubring, ¬ IsUnit z →
      ∃ a b : A, a ∈ p ∧ b ∉ p ∧ (z : E) = a / b := by
    intro z hz
    have hN : (z : E) ∈ nonUnits (Desingularization.LogRegularModels.localizationAt A p) :=
      ⟨z.2, fun hU => hz ((isUnit_subring_mk_iff z.2).2 ⟨hU.2.1, hU.2.2⟩)⟩
    exact exists_div_of_mem_nonUnits_localizationAt hp hN
  refine IsLocalRing.of_nonunits_add ?_
  intro z1 z2 h1 h2
  obtain ⟨a1, b1, ha1, hb1, hz1⟩ := key z1 h1
  obtain ⟨a2, b2, ha2, hb2, hz2⟩ := key z2 h2
  have hb12 : b1 * b2 ∉ p := fun h => (hp.mem_or_mem h).elim hb1 hb2
  have hz : ((z1 + z2 : (Desingularization.LogRegularModels.localizationAt A p).toSubring) : E) =
      ((a1 * b2 + b1 * a2 : A) : E) / ((b1 * b2 : A) : E) := by
    push_cast
    rw [hz1, hz2, div_add_div _ _ (InvariantIdeals.coe_ne_zero_of_not_mem hb1) (InvariantIdeals.coe_ne_zero_of_not_mem hb2)]
  have hN := div_mem_nonUnits_localizationAt hp (a := a1 * b2 + b1 * a2)
    (p.add_mem (p.mul_mem_right b2 ha1) (p.mul_mem_left b1 ha2)) hb12
  rw [← hz] at hN
  show ¬ IsUnit (z1 + z2)
  intro hU
  obtain ⟨h0, hi⟩ := (isUnit_subring_mk_iff (z1 + z2).2).1 hU
  exact hN.2 ⟨(z1 + z2).2, h0, hi⟩

variable (K : IntermediateField k E)

theorem nonUnits_toE_of_nonUnits {R : Subalgebra k K} {x : K} (hx : x ∈ nonUnits R) : ((x : K) : E) ∈ nonUnits (Statement.mapToExtension K R) := by
  refine ⟨⟨x, hx.1, rfl⟩, fun hU => hx.2 ⟨hx.1, fun h0 => hU.2.1 (by rw [h0]; rfl), ?_⟩⟩
  obtain ⟨z, hz, hzeq⟩ := hU.2.2
  have hz' : z = x⁻¹ := by
    apply (K.val : K →+* E).injective
    exact hzeq.trans (map_inv₀ K.val x).symm
  rw [← hz']; exact hz

theorem eq_of_liesOver_of_isVariety (W : Model k K) (hW : IsNormalVariety W) {R₁ R₂ : Subalgebra k K} (h1 : R₁ ∈ W) (h2 : R₂ ∈ W)
    (B : Subalgebra k E) (Q : Ideal B) (hQ : Q.IsPrime) (hl1 : LiesOverPoint K B Q R₁) (hl2 : LiesOverPoint K B Q R₂) :
    R₁ = R₂ := by
  haveI : IsLocalRing (Desingularization.LogRegularModels.localizationAt B Q).toSubring := isLocalRing_localizationAt hQ
  obtain ⟨V, hVle⟩ := LocalSubring.exists_le_valuationSubring
    (LocalSubring.mk (Desingularization.LogRegularModels.localizationAt B Q).toSubring)
  obtain ⟨hsub, hloc⟩ := (LocalSubring.le_def).1 hVle
  have hmem : ∀ x : E, x ∈ Desingularization.LogRegularModels.localizationAt B Q → x ∈ V := fun x hx => hsub hx
  let V' : Subalgebra k E :=
    { V.toSubring with algebraMap_mem' := fun c => hmem _ ((Desingularization.LogRegularModels.localizationAt B Q).algebraMap_mem c) }
  let O : Subalgebra k K := V'.comap K.val
  have hO : ∀ x : K, x ∈ O ↔ ((x : K) : E) ∈ V := fun x => Iff.rfl
  have hval : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O := by
    intro x
    rcases V.mem_or_inv_mem ((x : K) : E) with h | h
    · exact Or.inl h
    · right
      rw [hO, show (((x⁻¹ : K)) : E) = ((x : K) : E)⁻¹ from map_inv₀ K.val x]
      exact h
  have hdom : ∀ R : Subalgebra k K, LiesOverPoint K B Q R → Dominates O R := by
    intro R hl
    refine ⟨fun x hx => hmem _ (hl.1 ⟨x, hx, rfl⟩), ?_⟩
    intro x hxN
    have hE : ((x : K) : E) ∈ nonUnits (Desingularization.LogRegularModels.localizationAt B Q) := hl.2 (CentreLocus.nonUnits_toE_of_nonUnits K hxN)
    refine ⟨hmem _ hE.1, ?_⟩
    rintro ⟨-, hx0, hxinv⟩
    apply hE.2
    have hxV : ((x : K) : E) ∈ V.toLocalSubring.toSubring := hmem _ hE.1
    have hU : IsUnit (⟨((x : K) : E), hxV⟩ : V.toLocalSubring.toSubring) := by
      refine (isUnit_subring_mk_iff hxV).2 ⟨(map_ne_zero K.val).2 hx0, ?_⟩
      have : ((x⁻¹ : K) : E) ∈ V := hxinv
      rw [show ((x⁻¹ : K) : E) = ((x : K) : E)⁻¹ from map_inv₀ K.val x] at this
      exact this
    have hU' : IsUnit (⟨((x : K) : E), hE.1⟩ : (Desingularization.LogRegularModels.localizationAt B Q).toSubring) :=
      hloc.map_nonunit ⟨((x : K) : E), hE.1⟩ hU
    obtain ⟨h0, hi⟩ := (isUnit_subring_mk_iff hE.1).1 hU'
    exact ⟨hE.1, h0, hi⟩
  exact hW.2 R₁ h1 R₂ h2 O hval (hdom R₁ hl1) (hdom R₂ hl2)

omit K in
theorem localizationAt_comap_le_localizationAt {A S : Subalgebra k E} (h : A ≤ S) (Q : Ideal S) :
    Desingularization.LogRegularModels.localizationAt A (Q.comap (Subalgebra.inclusion h)) ≤ Desingularization.LogRegularModels.localizationAt S Q := by
  apply Algebra.adjoin_le
  rintro z (hz | ⟨b, hb, rfl⟩)
  · exact InvariantIdeals.self_le_localizationAt S Q (h hz)
  · exact InvariantIdeals.inv_mem_localizationAt_of_not_mem (⟨b, h b.2⟩ : S) hb

omit K in
theorem dominates_localizationAt_comap {A S : Subalgebra k E} (h : A ≤ S) {Q : Ideal S} (hQ : Q.IsPrime) :
    Dominates (Desingularization.LogRegularModels.localizationAt S Q) (Desingularization.LogRegularModels.localizationAt A (Q.comap (Subalgebra.inclusion h))) := by
  refine ⟨localizationAt_comap_le_localizationAt h Q, ?_⟩
  intro x hx
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_div_of_mem_nonUnits_localizationAt (Ideal.IsPrime.comap (Subalgebra.inclusion h)) hx
  exact div_mem_nonUnits_localizationAt hQ (a := Subalgebra.inclusion h a) (b := Subalgebra.inclusion h b) ha hb

omit K in
theorem idealSet_comap {B B₁ : Subalgebra k E} (h : B ≤ B₁) (Q₁ : Ideal B₁) :
    idealSet (Q₁.comap (Subalgebra.inclusion h)) = idealSet Q₁ ∩ (B : Set E) := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨_, hz, rfl⟩, z.2⟩
  · rintro ⟨hy, hyB⟩
    obtain ⟨hyB', hyQ⟩ := CentreLocus.mem_idealSet_iff.1 hy
    exact ⟨⟨y, hyB⟩, hyQ, rfl⟩

omit K in
theorem ideal_eq_comap_of_idealSet {B B₁ : Subalgebra k E} (h : B ≤ B₁) {Q : Ideal B} {Q₁ : Ideal B₁}
    (htr : idealSet Q₁ ∩ (B : Set E) = idealSet Q) : Q = Q₁.comap (Subalgebra.inclusion h) := by
  ext b
  constructor
  · intro hb
    have hm : (b : E) ∈ idealSet Q₁ ∩ (B : Set E) := by rw [htr]; exact ⟨b, hb, rfl⟩
    obtain ⟨_, hyQ⟩ := CentreLocus.mem_idealSet_iff.1 hm.1
    exact hyQ
  · intro hb
    have hm : (b : E) ∈ idealSet Q₁ ∩ (B : Set E) := ⟨⟨_, hb, rfl⟩, b.2⟩
    rw [htr] at hm
    obtain ⟨_, hyQ⟩ := CentreLocus.mem_idealSet_iff.1 hm
    exact hyQ

theorem liesOver_of_le_of_trace {B B₁ : Subalgebra k E} (h : B ≤ B₁) {Q : Ideal B}
    {Q₁ : Ideal B₁} (hQ₁ : Q₁.IsPrime) (htr : idealSet Q₁ ∩ (B : Set E) = idealSet Q) {R : Subalgebra k K}
    (hl : LiesOverPoint K B Q R) : LiesOverPoint K B₁ Q₁ R := by
  have hQ := ideal_eq_comap_of_idealSet h htr
  subst hQ
  exact ⟨le_trans hl.1 (dominates_localizationAt_comap h hQ₁).1, hl.2.trans (dominates_localizationAt_comap h hQ₁).2⟩

theorem algEquiv_apply_coe_intermediateField (σ : E ≃ₐ[K] E) (x : K) : σ (x : E) = x := σ.commutes x

theorem apply_mem_autImage {σ : E ≃ₐ[K] E} {B : Subalgebra k E} {x : E} (hx : x ∈ B) : σ x ∈ autImage K σ B :=
  Subalgebra.mem_map.2 ⟨x, hx, rfl⟩

theorem liesOver_autImage (σ : E ≃ₐ[K] E) {B : Subalgebra k E} {Q : Ideal B} (hQ : Q.IsPrime)
    {Q' : Ideal (autImage K σ B)} (hQ' : Q'.IsPrime) (hQQ' : idealSet Q' = σ '' idealSet Q) {R : Subalgebra k K}
    (hl : LiesOverPoint K B Q R) : LiesOverPoint K (autImage K σ B) Q' R := by
  have hin : ∀ b : B, (b : E) ∈ idealSet Q → σ b ∈ idealSet Q' := fun b hb => by rw [hQQ']; exact ⟨_, hb, rfl⟩
  have hout : ∀ b : B, b ∉ Q → (⟨σ b, CentreLocus.apply_mem_autImage K b.2⟩ : autImage K σ B) ∉ Q' := by
    intro b hb hb'
    have : σ b ∈ idealSet Q' := ⟨_, hb', rfl⟩
    rw [hQQ'] at this
    obtain ⟨y, hy, hyb⟩ := this
    have : y = b := σ.injective hyb
    rw [this] at hy
    exact hb (by obtain ⟨_, h⟩ := CentreLocus.mem_idealSet_iff.1 hy; exact h)
  have h1 : ∀ x ∈ Desingularization.LogRegularModels.localizationAt B Q, σ x ∈ Desingularization.LogRegularModels.localizationAt (autImage K σ B) Q' := by
    intro x hx
    obtain ⟨a, b, hb, rfl⟩ := (InvariantIdeals.mem_localizationAt_iff_div hQ).1 hx
    rw [map_div₀]
    exact (InvariantIdeals.mem_localizationAt_iff_div hQ').2 ⟨⟨σ a, CentreLocus.apply_mem_autImage K a.2⟩, ⟨σ b, CentreLocus.apply_mem_autImage K b.2⟩, hout b hb, rfl⟩
  have h2 : ∀ x ∈ nonUnits (Desingularization.LogRegularModels.localizationAt B Q), σ x ∈ nonUnits (Desingularization.LogRegularModels.localizationAt (autImage K σ B) Q') := by
    intro x hx
    obtain ⟨a, b, ha, hb, rfl⟩ := exists_div_of_mem_nonUnits_localizationAt hQ hx
    rw [map_div₀]
    have ha' : (⟨σ a, CentreLocus.apply_mem_autImage K a.2⟩ : autImage K σ B) ∈ Q' := by
      obtain ⟨_, h⟩ := CentreLocus.mem_idealSet_iff.1 (hin a ⟨a, ha, rfl⟩); exact h
    exact div_mem_nonUnits_localizationAt hQ' (a := ⟨σ a, CentreLocus.apply_mem_autImage K a.2⟩) (b := ⟨σ b, CentreLocus.apply_mem_autImage K b.2⟩) ha' (hout b hb)
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have := h1 _ (hl.1 ⟨x, hx, rfl⟩)
    convert this using 1 <;> first | rfl | exact (algEquiv_apply_coe_intermediateField K σ x).symm
  · intro y hy
    have hy' := hy
    obtain ⟨⟨x, hx, rfl⟩, -⟩ := hy'
    have := h2 _ (hl.2 hy)
    convert this using 1 <;> first | rfl | exact (algEquiv_apply_coe_intermediateField K σ x).symm

omit K in
theorem isEtaleOverAt_self {A : Subalgebra k E} {P : Ideal A} (hP : P.IsPrime) : IsEtaleOverAt A A (idealSet P) :=
  ⟨le_rfl, 1, A.one_mem, CentreLocus.one_not_mem_idealSet hP, isEtaleOver_awayE A 1 A.one_mem one_ne_zero⟩

omit K in
theorem isEtaleOverAt_of_isEtaleOver {A C : Subalgebra k E} {P : Ideal C} (hP : P.IsPrime) (h : IsEtaleOver A C) :
    IsEtaleOverAt A C (idealSet P) :=
  ⟨h.1, 1, C.one_mem, CentreLocus.one_not_mem_idealSet hP, CentreLocus.isEtaleOver_trans h (isEtaleOver_awayE C 1 C.one_mem one_ne_zero)⟩

theorem isEtaleChart_autImage_chart (C0 : ChartFamily k E) (c : C0.ι) (hn : IsNormalDomE (C0.chart c))
    (hK : ∀ a : K, (a : E) ∈ fracE (C0.chart c)) (σ : E ≃ₐ[K] E) : IsEtaleChart K C0 (autImage K σ (C0.chart c)) := by
  refine ⟨isNormalDomE_autImage K σ hn, fun a => ?_, fun P hP => ?_⟩
  · obtain ⟨x, hx, y, hy, hy0, hxy⟩ := hK a
    refine ⟨σ x, CentreLocus.apply_mem_autImage K hx, σ y, CentreLocus.apply_mem_autImage K hy, (map_ne_zero σ).2 hy0, ?_⟩
    rw [← map_div₀, ← hxy, algEquiv_apply_coe_intermediateField K σ a]
  · exact ⟨c, σ, autImage K σ (C0.chart c), P, hP, le_rfl, le_rfl, isNormalDomE_autImage K σ hn,
      Set.inter_eq_left.2 (idealSet_subset P), isEtaleOverAt_self hP, isEtaleOverAt_self hP⟩

theorem autImage_refl (B : Subalgebra k E) : autImage K (AlgEquiv.refl) B = B := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩; exact hy
  · intro hx; exact ⟨x, hx, rfl⟩

theorem isEtaleChart_chart (C0 : ChartFamily k E) (c : C0.ι) (hn : IsNormalDomE (C0.chart c))
    (hK : ∀ a : K, (a : E) ∈ fracE (C0.chart c)) : IsEtaleChart K C0 (C0.chart c) := by
  have := isEtaleChart_autImage_chart K C0 c hn hK AlgEquiv.refl
  rwa [autImage_refl] at this

theorem isEtaleChart_of_isEtaleOver (C0 : ChartFamily k E) (c : C0.ι) (σ : E ≃ₐ[K] E) {C : Subalgebra k E}
    (hC : IsNormalDomE C) (hK : ∀ a : K, (a : E) ∈ fracE C) (hσ : IsEtaleOver (autImage K σ (C0.chart c)) C) :
    IsEtaleChart K C0 C :=
  ⟨hC, hK, fun P hP => ⟨c, σ, C, P, hP, le_rfl, hσ.1, hC, Set.inter_eq_left.2 (idealSet_subset P), isEtaleOverAt_self hP,
    isEtaleOverAt_of_isEtaleOver hP hσ⟩⟩

omit K in
theorem inter_inter_eq_of_le {A A' : Subalgebra k E} (h1 : A ≤ A') (P : Set E) (P' : Set E) (P'' : Set E)
    (h2 : P'' ∩ (A' : Set E) = P') (h3 : P' ∩ (A : Set E) = P) : P'' ∩ (A : Set E) = P := by
  rw [← h3, ← h2, Set.inter_assoc, Set.inter_eq_right.2 (show (A : Set E) ⊆ A' from h1)]

omit K in

theorem exists_common_etale_neighbourhood {B B'' D : Subalgebra k E} {Q'' : Ideal B''} (hQ''p : Q''.IsPrime) (hB''n : IsNormalDomE B'')
    (het1 : IsEtaleOverAt B B'' (idealSet Q'')) (het2 : IsEtaleOverAt D B'' (idealSet Q'')) :
    ∃ C : Subalgebra k E, ∃ P : Ideal C, P.IsPrime ∧ B'' ≤ C ∧ IsNormalDomE C ∧ idealSet P ∩ (B'' : Set E) = idealSet Q'' ∧
      IsEtaleOver B C ∧ IsEtaleOver D C := by
  obtain ⟨-, h1, hh1, hh1Q, he1⟩ := het1
  obtain ⟨-, h2, hh2, hh2Q, he2⟩ := het2
  have h10 : h1 ≠ 0 := by rintro rfl; exact hh1Q (CentreLocus.zero_mem_idealSet Q'')
  have h20 : h2 ≠ 0 := by rintro rfl; exact hh2Q (CentreLocus.zero_mem_idealSet Q'')
  obtain ⟨Q1, hQ1p, hQ1⟩ := exists_prime_awayE_over B'' hh1 h10 hQ''p hh1Q
  have htr1 := prime_awayE_trace_eq hh1 hQ''p hh1Q hQ1
  have hh2' : h2 ∈ awayE B'' h1 := subalgebra_le_awayE B'' h1 hh2
  have hh2Q1 : h2 ∉ idealSet Q1 := by
    intro h
    have : h2 ∈ idealSet Q1 ∩ (B'' : Set E) := ⟨h, hh2⟩
    rw [htr1] at this
    exact hh2Q this
  obtain ⟨P, hPp, hP⟩ := exists_prime_awayE_over (awayE B'' h1) hh2' h20 hQ1p hh2Q1
  have htr2 := prime_awayE_trace_eq hh2' hQ1p hh2Q1 hP
  refine ⟨awayE (awayE B'' h1) h2, P, hPp, (subalgebra_le_awayE B'' h1).trans (subalgebra_le_awayE _ h2),
    isNormalDomE_awayE (isNormalDomE_awayE hB''n hh1 h10) hh2' h20,
    inter_inter_eq_of_le (subalgebra_le_awayE B'' h1) _ _ _ htr2 htr1,
    CentreLocus.isEtaleOver_trans he1 (isEtaleOver_awayE _ h2 hh2' h20), ?_⟩
  rw [CentreLocus.awayE_comm]
  exact CentreLocus.isEtaleOver_trans he2 (isEtaleOver_awayE _ h1 (subalgebra_le_awayE B'' h2 hh1) h10)

end Foliation.AllRanks.Global.Stages.CentreLocus
