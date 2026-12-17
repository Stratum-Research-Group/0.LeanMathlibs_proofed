import Foliation.AllRanks.Global.FieldCriterion.TowerClaimInduction
import Foliation.AllRanks.Global.FieldCriterion.EtaleSubalgebraLocalization
import Foliation.AllRanks.Global.Stages.IntegrallyClosedSubalgebra
import Foliation.AllRanks.Global.InvariantIdeals.InvertibleIdealsInvariant
import Foliation.AllRanks.Global.FieldCriterion.DominationAndVarietyFacts

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

section Loc

variable {L : Type u} [Field L] [Algebra k L]

theorem quotient_mem_nonUnits_localizationAt {A : Subalgebra k L} {p : Ideal A} (hp : p.IsPrime) {a b : A} (ha : a ∈ p)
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

theorem exists_quotient_of_mem_nonUnits_localizationAt {A : Subalgebra k L} {p : Ideal A} (hp : p.IsPrime) {x : L}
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

theorem dominates_localizationAt_comap {A S : Subalgebra k L} (h : A ≤ S) {Q : Ideal S} (hQ : Q.IsPrime) :
    Dominates (Desingularization.LogRegularModels.localizationAt S Q) (Desingularization.LogRegularModels.localizationAt A (Q.comap (Subalgebra.inclusion h))) := by
  refine ⟨InvariantIdeals.localizationAt_comap_le_localizationAt h Q, ?_⟩
  intro x hx
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_quotient_of_mem_nonUnits_localizationAt (Ideal.IsPrime.comap (Subalgebra.inclusion h)) hx
  exact quotient_mem_nonUnits_localizationAt hQ (a := Subalgebra.inclusion h a) (b := Subalgebra.inclusion h b) ha hb

end Loc

theorem ideal_eq_comap_of_idealSet {B B₁ : Subalgebra k E} (h : B ≤ B₁) {Q : Ideal B} {Q₁ : Ideal B₁}
    (htr : Stages.idealSet Q₁ ∩ (B : Set E) = Stages.idealSet Q) : Q = Q₁.comap (Subalgebra.inclusion h) := by
  ext b
  constructor
  · intro hb
    have hm : (b : E) ∈ Stages.idealSet Q₁ ∩ (B : Set E) := by rw [htr]; exact ⟨b, hb, rfl⟩
    obtain ⟨y, hyQ, hyb⟩ := hm.1
    show Subalgebra.inclusion h b ∈ Q₁
    have hy : y = Subalgebra.inclusion h b := Subtype.ext hyb
    rw [← hy]; exact hyQ
  · intro hb
    have hm : (b : E) ∈ Stages.idealSet Q₁ ∩ (B : Set E) := ⟨⟨_, hb, rfl⟩, b.2⟩
    rw [htr] at hm
    obtain ⟨y, hyQ, hyb⟩ := hm
    have hy : y = b := Subtype.ext hyb
    rw [← hy]; exact hyQ

theorem liesOver_of_le_of_inter_eq (K : IntermediateField k E) {B B₁ : Subalgebra k E} (h : B ≤ B₁) {Q : Ideal B}
    {Q₁ : Ideal B₁} (hQ₁ : Q₁.IsPrime) (htr : Stages.idealSet Q₁ ∩ (B : Set E) = Stages.idealSet Q) {R : Subalgebra k K}
    (hl : Stages.LiesOverPoint K B Q R) : Stages.LiesOverPoint K B₁ Q₁ R := by
  have hQ := ideal_eq_comap_of_idealSet h htr
  subst hQ
  exact ⟨le_trans hl.1 (dominates_localizationAt_comap h hQ₁).1, hl.2.trans (dominates_localizationAt_comap h hQ₁).2⟩

theorem liesOver_of_toE_le (K : IntermediateField k E) {A : Subalgebra k K} {B : Subalgebra k E}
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
    obtain ⟨a, b, ha, hb, rfl⟩ := exists_quotient_of_mem_nonUnits_localizationAt (Ideal.IsPrime.comap φ) hxN
    show K.val ((a : K) / b) ∈ nonUnits (Desingularization.LogRegularModels.localizationAt B Q)
    rw [map_div₀]
    exact quotient_mem_nonUnits_localizationAt hQ (a := φ a) (b := φ b) ha hb

theorem mem_idealSet_iff_mem_nonUnits_of_liesOver (K : IntermediateField k E) {B : Subalgebra k E} {Q : Ideal B} (hQ : Q.IsPrime)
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
    apply InvariantIdeals.inv_not_mem_localizationAt hQ hyQ hy0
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

theorem awayE_mul (D : Subalgebra k E) {a b : E} (haD : a ∈ D) (hbD : b ∈ D) (ha : a ≠ 0) (hb : b ≠ 0) :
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

theorem isEtaleOverAt_trans {A C D : Subalgebra k E} {Q' : Ideal D} (hQ' : Q'.IsPrime) {P : Set E}
    (htr : Stages.idealSet Q' ∩ (C : Set E) = P) (h1 : Stages.IsEtaleOverAt A C P)
    (h2 : Stages.IsEtaleOverAt C D (Stages.idealSet Q')) : Stages.IsEtaleOverAt A D (Stages.idealSet Q') := by
  obtain ⟨hAC, g, hgC, hgP, e1⟩ := h1
  obtain ⟨hCD, g', hg'D, hg'P, e2⟩ := h2
  have hgQ : g ∉ Stages.idealSet Q' := fun h => hgP (htr ▸ ⟨h, hgC⟩)
  have hg0 : g ≠ 0 := by rintro rfl; exact hgQ (Stages.zero_mem_idealSet Q')
  have hg'0 : g' ≠ 0 := by rintro rfl; exact hg'P (Stages.zero_mem_idealSet Q')
  refine ⟨hAC.trans hCD, g' * g, D.mul_mem hg'D (hCD hgC), ?_, ?_⟩
  · rintro ⟨y, hy, hyE⟩
    have hy' : y = (⟨g', hg'D⟩ : D) * ⟨g, hCD hgC⟩ := Subtype.ext hyE
    rw [hy'] at hy
    rcases hQ'.mem_or_mem hy with h | h
    · exact hg'P ⟨_, h, rfl⟩
    · exact hgQ ⟨_, h, rfl⟩
  · rw [awayE_mul D hg'D (hCD hgC) hg'0 hg0]
    have e3 : InvariantIdeals.IsEtaleOver (InvariantIdeals.awayIn C g) (InvariantIdeals.awayIn (InvariantIdeals.awayIn D g') g) :=
      isEtaleOver_awayIn e2 hgC hg0
    exact Stages.isEtaleOver_trans e1 e3

variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem autImage_mem_frameKummerChart (ff : FrameData K F X π) (A : Subalgebra k K) (La : DivisorList k K) (h : Fin La.length → K)
    (σ : E ≃ₐ[K] E) {x : E} (hx : x ∈ frameKummerChart ff A La h) : σ x ∈ frameKummerChart ff A La h := by
  obtain ⟨hxI, hxF⟩ := hx
  refine ⟨?_, ?_⟩
  · have hxI' : IsIntegral (Statement.mapToExtension K A) x := hxI
    show IsIntegral (Statement.mapToExtension K A) (σ x)
    refine IsIntegral.map_of_comp_eq (RingHom.id (Statement.mapToExtension K A)) (σ.toAlgHom.toRingHom) ?_ hxI'
    ext ⟨_, ⟨a, ha, rfl⟩⟩
    show ((a : K) : E) = σ ((a : K) : E)
    exact (σ.commutes a).symm
  · have hxF' : x ∈ KummerCharts.kummerExtension K (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order := hxF
    show σ x ∈ KummerCharts.kummerExtension K (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order
    have hle : (KummerCharts.kummerExtension K (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order).map σ.toAlgHom ≤
        KummerCharts.kummerExtension K (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order := by
      unfold KummerCharts.kummerExtension
      rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
      rintro _ ⟨z, hz, rfl⟩
      rcases hz with ⟨i, hi⟩ | ⟨a, ha⟩
      · refine IntermediateField.subset_adjoin K _ (Or.inl ⟨i, ?_⟩)
        show (σ z) ^ ff.rootDegree = ((ff.equations i : K) : E)
        rw [← map_pow]
        have : z ^ ff.rootDegree = ((ff.equations i : K) : E) := hi
        rw [this]; exact σ.commutes (ff.equations i)
      · refine IntermediateField.subset_adjoin K _ (Or.inr ⟨a, ?_⟩)
        show (σ z) ^ La.order a = ((h a : K) : E)
        rw [← map_pow]
        have : z ^ La.order a = ((h a : K) : E) := ha
        rw [this]; exact σ.commutes (h a)
    exact hle ⟨x, hxF', rfl⟩

theorem le_autImage_frameKummerChart (ff : FrameData K F X π) (A : Subalgebra k K) (La : DivisorList k K) (h : Fin La.length → K)
    (σ : E ≃ₐ[K] E) : frameKummerChart ff A La h ≤ Stages.autImage K σ (frameKummerChart ff A La h) := by
  intro x hx
  refine ⟨σ.symm x, autImage_mem_frameKummerChart ff A La h σ.symm hx, ?_⟩
  show σ (σ.symm x) = x
  exact σ.apply_symm_apply x

theorem frameKummerField_le_sup (ff : FrameData K F X π) {La La₂ : DivisorList k K} (h : Fin La.length → K) (h₂ : Fin La₂.length → K)
    (ι : Fin La.length → Fin La₂.length) (he : ∀ a, La₂.order (ι a) = La.order a) (M : IntermediateField k E) (w : Fin La.length → E)
    (hw : ∀ a, w a ∈ M) (hw0 : ∀ a, w a ≠ 0) (hwh : ∀ a, w a ^ La.order a * ((h a : K) : E) = ((h₂ (ι a) : K) : E)) :
    frameKummerField ff La h ≤ M ⊔ frameKummerField ff La₂ h₂ := by
  have hK : (K : IntermediateField k E) ≤ frameKummerField ff La₂ h₂ := by
    rw [frameKummerField_eq_sup]; exact le_sup_left
  have hR : IntermediateField.adjoin k
      ({x : E | ∃ i, x ^ ff.rootDegree = ((ff.equations i : K) : E)} ∪ {x : E | ∃ a, x ^ (La₂.order a) = ((h₂ a : K) : E)}) ≤
      frameKummerField ff La₂ h₂ := by
    rw [frameKummerField_eq_sup]; exact le_sup_right
  rw [frameKummerField_eq_sup]
  refine sup_le (hK.trans le_sup_right) ?_
  rw [IntermediateField.adjoin_le_iff]
  rintro z (⟨i, hi⟩ | ⟨a, ha⟩)
  · exact le_sup_right (a := M) (hR (IntermediateField.subset_adjoin k _ (Or.inl ⟨i, hi⟩)))
  · have hzw : z * w a ∈ frameKummerField ff La₂ h₂ := by
      refine hR (IntermediateField.subset_adjoin k _ (Or.inr ⟨ι a, ?_⟩))
      rw [he, mul_pow, ha, mul_comm]; exact hwh a
    have hz : z = z * w a / w a := by field_simp [hw0 a]
    rw [hz]
    exact IntermediateField.div_mem _ (le_sup_right (a := M) hzw) (le_sup_left (b := frameKummerField ff La₂ h₂) (hw a))

end Foliation.AllRanks.Global.FieldCriterion
