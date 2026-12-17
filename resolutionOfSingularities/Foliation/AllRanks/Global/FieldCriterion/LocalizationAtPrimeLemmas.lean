import Foliation.AllRanks.Global.FieldCriterion.Statements
import Foliation.AllRanks.Global.FieldCriterion.EtaleSubalgebraLocalization
import Foliation.AllRanks.Global.InvariantIdeals.ReesValuationsOfStableIdeals

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

section LocE

open Desingularization.LogRegularModels Compat.Torification in
theorem inv_notMem_localizationAt {S : Subalgebra k E} {Q : Ideal S} (hQ : Q.IsPrime) {u : S} (hu : u ∈ Q)
    (hu0 : (u : E) ≠ 0) : (u : E)⁻¹ ∉ Desingularization.LogRegularModels.localizationAt S Q := by
  intro hinv
  obtain ⟨c, b, hb, hcb⟩ := (InvariantIdeals.mem_localizationAt_iff_div hQ).1 hinv
  apply hb
  have hb0 := InvariantIdeals.coe_ne_zero_of_not_mem hb
  have e : (b : E) = u * c := by
    field_simp at hcb
    linear_combination hcb
  have : b = u * c := Subtype.ext (by rw [e]; rfl)
  rw [this]
  exact Q.mul_mem_right c hu

theorem localizationAt_comap_le_localizationAt {A S : Subalgebra k E} (h : A ≤ S) (Q : Ideal S) :
    Desingularization.LogRegularModels.localizationAt A (Q.comap (Subalgebra.inclusion h)) ≤ Desingularization.LogRegularModels.localizationAt S Q := by
  apply Algebra.adjoin_le
  rintro z (hz | ⟨b, hb, rfl⟩)
  · exact InvariantIdeals.self_le_localizationAt S Q (h hz)
  · exact InvariantIdeals.inv_mem_localizationAt_of_not_mem (⟨b, h b.2⟩ : S) hb

end LocE

section Loc

variable {L : Type u} [Field L] [Algebra k L]

theorem div_mem_nonUnits_localizationAt {A : Subalgebra k L} {p : Ideal A} (hp : p.IsPrime) {a b : A} (ha : a ∈ p)
    (hb : b ∉ p) : (a : L) / b ∈ nonUnits (Desingularization.LogRegularModels.localizationAt A p) := by
  refine ⟨?_, ?_⟩
  · rw [div_eq_mul_inv]
    exact (Desingularization.LogRegularModels.localizationAt A p).mul_mem (InvariantIdeals.self_le_localizationAt A p a.2) (InvariantIdeals.inv_mem_localizationAt_of_not_mem b hb)
  · rintro ⟨-, h0, hinv⟩
    obtain ⟨c, d, hd, hcd⟩ := (InvariantIdeals.mem_localizationAt_iff_div hp).1 hinv
    have hb0 : (b : L) ≠ 0 := InvariantIdeals.coe_ne_zero_of_not_mem hb
    have hd0 : (d : L) ≠ 0 := InvariantIdeals.coe_ne_zero_of_not_mem hd
    have ha0 : (a : L) ≠ 0 := by
      intro h; apply h0; rw [h, zero_div]
    have e : (b : L) * d = a * c := by
      rw [inv_div, div_eq_div_iff ha0 hd0] at hcd
      linear_combination hcd
    have e' : b * d = a * c := Subtype.ext (by simpa using e)
    have hmem : b * d ∈ p := by rw [e']; exact p.mul_mem_right c ha
    rcases hp.mem_or_mem hmem with h | h
    · exact hb h
    · exact hd h

theorem exists_eq_div_of_mem_nonUnits_localizationAt {A : Subalgebra k L} {p : Ideal A} (hp : p.IsPrime) {x : L}
    (hx : x ∈ nonUnits (Desingularization.LogRegularModels.localizationAt A p)) : ∃ a b : A, a ∈ p ∧ b ∉ p ∧ x = (a : L) / b := by
  obtain ⟨hxR, hxU⟩ := hx
  obtain ⟨a, b, hb, rfl⟩ := (InvariantIdeals.mem_localizationAt_iff_div hp).1 hxR
  refine ⟨a, b, ?_, hb, rfl⟩
  by_contra ha
  apply hxU
  have ha0 : (a : L) ≠ 0 := InvariantIdeals.coe_ne_zero_of_not_mem ha
  have hb0 : (b : L) ≠ 0 := InvariantIdeals.coe_ne_zero_of_not_mem hb
  refine ⟨hxR, div_ne_zero ha0 hb0, ?_⟩
  rw [inv_div, div_eq_mul_inv]
  exact (Desingularization.LogRegularModels.localizationAt A p).mul_mem (InvariantIdeals.self_le_localizationAt A p b.2) (InvariantIdeals.inv_mem_localizationAt_of_not_mem a ha)

theorem dominates_localizationAt_comap' {A S : Subalgebra k L} (h : A ≤ S) {Q : Ideal S} (hQ : Q.IsPrime) :
    Dominates (Desingularization.LogRegularModels.localizationAt S Q) (Desingularization.LogRegularModels.localizationAt A (Q.comap (Subalgebra.inclusion h))) := by
  refine ⟨localizationAt_comap_le_localizationAt h Q, ?_⟩
  intro x hx
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_eq_div_of_mem_nonUnits_localizationAt (Ideal.IsPrime.comap (Subalgebra.inclusion h)) hx
  exact div_mem_nonUnits_localizationAt hQ (a := Subalgebra.inclusion h a) (b := Subalgebra.inclusion h b) ha hb

theorem isUnit_subring_mk_iff {S : Subring L} {f : L} (hf : f ∈ S) :
    IsUnit (⟨f, hf⟩ : S) ↔ (f ≠ 0 ∧ f⁻¹ ∈ S) := by
  constructor
  · rintro ⟨u, hu⟩
    have h1 : f * (((u⁻¹ : Sˣ) : S) : L) = 1 := by
      have h := congrArg (fun z : S => (z : L)) u.mul_inv
      have hu' : ((u : S) : L) = f := by rw [hu]
      simp only [Subring.coe_mul, Subring.coe_one, hu'] at h
      exact h
    refine ⟨?_, ?_⟩
    · intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
    · rw [← eq_inv_of_mul_eq_one_right h1]; exact (((u⁻¹ : Sˣ) : S)).2
  · rintro ⟨h0, hinv⟩
    exact isUnit_iff_exists_inv.2 ⟨⟨f⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ h0)⟩

theorem isLocalRing_localizationAt {A : Subalgebra k L} {p : Ideal A} (hp : p.IsPrime) :
    IsLocalRing (Desingularization.LogRegularModels.localizationAt A p).toSubring := by
  have key : ∀ z : (Desingularization.LogRegularModels.localizationAt A p).toSubring, ¬ IsUnit z →
      ∃ a b : A, a ∈ p ∧ b ∉ p ∧ (z : L) = a / b := by
    intro z hz
    have hN : (z : L) ∈ nonUnits (Desingularization.LogRegularModels.localizationAt A p) :=
      ⟨z.2, fun hU => hz ((isUnit_subring_mk_iff z.2).2 ⟨hU.2.1, hU.2.2⟩)⟩
    exact exists_eq_div_of_mem_nonUnits_localizationAt hp hN
  refine IsLocalRing.of_nonunits_add ?_
  intro z1 z2 h1 h2
  obtain ⟨a1, b1, ha1, hb1, hz1⟩ := key z1 h1
  obtain ⟨a2, b2, ha2, hb2, hz2⟩ := key z2 h2
  have hb12 : b1 * b2 ∉ p := fun h => (hp.mem_or_mem h).elim hb1 hb2
  have hz : ((z1 + z2 : (Desingularization.LogRegularModels.localizationAt A p).toSubring) : L) =
      ((a1 * b2 + b1 * a2 : A) : L) / ((b1 * b2 : A) : L) := by
    push_cast
    rw [hz1, hz2, div_add_div _ _ (InvariantIdeals.coe_ne_zero_of_not_mem hb1) (InvariantIdeals.coe_ne_zero_of_not_mem hb2)]
  have hN := div_mem_nonUnits_localizationAt hp (a := a1 * b2 + b1 * a2) (p.add_mem (p.mul_mem_right b2 ha1) (p.mul_mem_left b1 ha2)) hb12
  rw [← hz] at hN
  show ¬ IsUnit (z1 + z2)
  intro hU
  obtain ⟨h0, hi⟩ := (isUnit_subring_mk_iff (z1 + z2).2).1 hU
  exact hN.2 ⟨(z1 + z2).2, h0, hi⟩

end Loc

theorem awayE_awayE_eq_awayE_mul (D : Subalgebra k E) {a b : E} (haD : a ∈ D) (hbD : b ∈ D) (ha : a ≠ 0) (hb : b ≠ 0) :
    Stages.awayE D (a * b) = Stages.awayE (Stages.awayE D a) b := by
  apply le_antisymm
  · refine awayIn_le_of_le_of_inv_mem ((KummerCharts.le_awayIn D a).trans (KummerCharts.le_awayIn _ b)) ?_
    rw [mul_inv]
    exact Subalgebra.mul_mem _ (KummerCharts.le_awayIn _ b (KummerCharts.inv_mem_awayIn D a)) (KummerCharts.inv_mem_awayIn _ b)
  · have hD : D ≤ Stages.awayE D (a * b) := KummerCharts.le_awayIn D (a * b)
    have hab : (a * b)⁻¹ ∈ Stages.awayE D (a * b) := KummerCharts.inv_mem_awayIn D (a * b)
    have ha' : a⁻¹ ∈ Stages.awayE D (a * b) := by
      have : a⁻¹ = b * (a * b)⁻¹ := by field_simp
      rw [this]; exact Subalgebra.mul_mem _ (hD hbD) hab
    have hb' : b⁻¹ ∈ Stages.awayE D (a * b) := by
      have : b⁻¹ = a * (a * b)⁻¹ := by field_simp
      rw [this]; exact Subalgebra.mul_mem _ (hD haD) hab
    exact awayIn_le_of_le_of_inv_mem (awayIn_le_of_le_of_inv_mem hD ha') hb'

theorem exists_liesOver_localizationAt_of_toE_le (K : IntermediateField k E) {A : Subalgebra k K} {B : Subalgebra k E}
    (h : Statement.mapToExtension K A ≤ B) {Q : Ideal B} (hQ : Q.IsPrime) :
    ∃ p : Ideal A, p.IsPrime ∧ Stages.LiesOverPoint K B Q (Desingularization.LogRegularModels.localizationAt A p) := by
  let φ : A →+* B := ((Subalgebra.inclusion h).comp (K.val.subalgebraMap A)).toRingHom
  have hφ : ∀ a : A, ((φ a : B) : E) = ((a : K) : E) := fun _ => rfl
  refine ⟨Q.comap φ, Ideal.IsPrime.comap φ, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, b, hb, rfl⟩ := (InvariantIdeals.mem_localizationAt_iff_div (Ideal.IsPrime.comap φ)).1 hx
    show K.val ((a : K) / b) ∈ Desingularization.LogRegularModels.localizationAt B Q
    rw [map_div₀, div_eq_mul_inv]
    exact (Desingularization.LogRegularModels.localizationAt B Q).mul_mem (InvariantIdeals.self_le_localizationAt B Q (φ a).2) (InvariantIdeals.inv_mem_localizationAt_of_not_mem (φ b) hb)
  · rintro _ ⟨⟨x, hx, rfl⟩, hxU⟩
    have hxN : x ∈ nonUnits (Desingularization.LogRegularModels.localizationAt A (Q.comap φ)) := by
      refine ⟨hx, fun hU => hxU ⟨⟨x, hx, rfl⟩, (map_ne_zero K.val).2 hU.2.1, ⟨x⁻¹, hU.2.2, map_inv₀ K.val x⟩⟩⟩
    obtain ⟨a, b, ha, hb, rfl⟩ := exists_eq_div_of_mem_nonUnits_localizationAt (Ideal.IsPrime.comap φ) hxN
    show K.val ((a : K) / b) ∈ nonUnits (Desingularization.LogRegularModels.localizationAt B Q)
    rw [map_div₀]
    exact div_mem_nonUnits_localizationAt hQ (a := φ a) (b := φ b) ha hb

theorem mem_idealSet_iff_mem_nonUnits_of_liesOver' (K : IntermediateField k E) {B : Subalgebra k E} {Q : Ideal B} (hQ : Q.IsPrime)
    {R : Subalgebra k K} (hl : Stages.LiesOverPoint K B Q R) {b : K} (hbR : b ∈ R) (hbB : (b : E) ∈ B) :
    ((b : E) ∈ Stages.idealSet Q ↔ b ∈ nonUnits R) := by
  constructor
  · rintro ⟨y, hyQ, hyb⟩
    refine ⟨hbR, ?_⟩
    rintro ⟨-, hb0, hbinv⟩
    have h1 : ((b⁻¹ : K) : E) ∈ Statement.mapToExtension K R := ⟨b⁻¹, hbinv, rfl⟩
    have h2 : ((b⁻¹ : K) : E) ∈ Desingularization.LogRegularModels.localizationAt B Q := hl.1 h1
    have hy0 : (y : E) ≠ 0 := by
      rw [hyb]; exact (map_ne_zero K.val).2 hb0
    apply inv_notMem_localizationAt hQ hyQ hy0
    rw [hyb]
    have : ((b⁻¹ : K) : E) = ((b : K) : E)⁻¹ := map_inv₀ K.val b
    rw [← this]; exact h2
  · intro hbN
    have h1 : ((b : K) : E) ∈ nonUnits (Statement.mapToExtension K R) := by
      refine ⟨⟨b, hbR, rfl⟩, fun hU => hbN.2 ⟨hbR, fun h0 => hU.2.1 (by rw [h0]; rfl), ?_⟩⟩
      obtain ⟨z, hz, hzeq⟩ := hU.2.2
      have hz' : z = b⁻¹ := by
        apply (K.val : K →+* E).injective
        exact hzeq.trans (map_inv₀ K.val b).symm
      rw [← hz']; exact hz
    have h2 := hl.2 h1
    by_contra hnot
    apply h2.2
    have hnQ : (⟨(b : E), hbB⟩ : B) ∉ Q := fun hm => hnot ⟨_, hm, rfl⟩
    have hne := InvariantIdeals.coe_ne_zero_of_not_mem hnQ
    exact ⟨h2.1, hne, InvariantIdeals.inv_mem_localizationAt_of_not_mem _ hnQ⟩

variable (K : IntermediateField k E)

theorem coe_mem_nonUnits_toE {R : Subalgebra k K} {x : K} (hx : x ∈ nonUnits R) : ((x : K) : E) ∈ nonUnits (Statement.mapToExtension K R) := by
  refine ⟨⟨x, hx.1, rfl⟩, fun hU => hx.2 ⟨hx.1, fun h0 => hU.2.1 (by rw [h0]; rfl), ?_⟩⟩
  obtain ⟨z, hz, hzeq⟩ := hU.2.2
  have hz' : z = x⁻¹ := by
    apply (K.val : K →+* E).injective
    exact hzeq.trans (map_inv₀ K.val x).symm
  rw [← hz']; exact hz

theorem eq_of_liesOver_of_liesOver : ∀ (W : Model k K), IsNormalVariety W → ∀ R₁ ∈ W, ∀ R₂ ∈ W, ∀ (B : Subalgebra k E) (Q : Ideal B),
    Q.IsPrime → Stages.LiesOverPoint K B Q R₁ → Stages.LiesOverPoint K B Q R₂ → R₁ = R₂ := by
  intro W hW R₁ h1 R₂ h2 B Q hQ hl1 hl2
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
  have hdom : ∀ R : Subalgebra k K, Stages.LiesOverPoint K B Q R → Dominates O R := by
    intro R hl
    refine ⟨fun x hx => hmem _ (hl.1 ⟨x, hx, rfl⟩), ?_⟩
    intro x hxN
    have hE : ((x : K) : E) ∈ nonUnits (Desingularization.LogRegularModels.localizationAt B Q) := hl.2 (coe_mem_nonUnits_toE K hxN)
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

end Foliation.AllRanks.Global.FieldCriterion
