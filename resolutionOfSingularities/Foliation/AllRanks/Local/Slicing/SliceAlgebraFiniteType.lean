import Foliation.AllRanks.Local.Slicing.SliceNormality
import Foliation.Compat.Algebra.NormalizationFinite

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing

section AHfg

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {D : UniformizationData k Ω E} (P : SliceChoices D) {EH : Type u} [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH)

theorem exists_div_sliceAffineImage_of_mem_sliceBaseRing {n ρ : ℕ} (hP : P.IsAdmissible n ρ) {x : EH} (hx : x ∈ P.sliceBaseRing jH) :
    ∃ a ∈ P.sliceAffineImage jH, ∃ b ∈ P.sliceAffineImage jH, b ≠ 0 ∧ x = a / b := by
  obtain ⟨o, ho, rfl⟩ := (mem_sliceBaseRing_iff P jH).1 hx
  obtain ⟨M1, hM1, hM1iff, hO1⟩ := hP.2.1.2.2.2.2.2.2.1
  have ho' : (o : E) ∈ localizationAt P.affineRing M1 := by rw [← hO1]; exact ho
  obtain ⟨a, b, hb, hab⟩ := (mem_localizationAt_iff P.affineRing M1 hM1 _).1 ho'
  have haO := mem_chartIntersectBase_of_mem_affineRing P hP a.2
  have hbO := mem_chartIntersectBase_of_mem_affineRing P hP b.2
  have hbU : IsUnitIn P.chart.R b := by
    by_contra h
    exact hb ((hM1iff b).2 ⟨hbO.1, h⟩)
  have hbiO : (b : E)⁻¹ ∈ chartIntersectBase P.chart := ⟨hbU.2.2, D.K.inv_mem hbO.2⟩
  have hjb1 : P.sliceMapExtendByZero jH (b : E) * P.sliceMapExtendByZero jH (b : E)⁻¹ = 1 := by
    rw [← sliceMapExtendByZero_mul P jH hbO.1 hbiO.1, mul_inv_cancel₀ hbU.2.1, sliceMapExtendByZero_apply_of_mem_R P jH P.chart.R.one_mem]
    exact map_one jH
  have hjb0 : P.sliceMapExtendByZero jH (b : E) ≠ 0 := left_ne_zero_of_mul_eq_one hjb1
  refine ⟨P.sliceMapExtendByZero jH a, (mem_sliceAffineImage_iff P jH).2 ⟨⟨a, haO.1⟩, a.2, (sliceMapExtendByZero_apply_of_mem_R P jH haO.1).symm⟩,
    P.sliceMapExtendByZero jH b, (mem_sliceAffineImage_iff P jH).2 ⟨⟨b, hbO.1⟩, b.2, (sliceMapExtendByZero_apply_of_mem_R P jH hbO.1).symm⟩, hjb0, ?_⟩
  rw [eq_div_iff hjb0, ← sliceMapExtendByZero_coe, ← sliceMapExtendByZero_mul P jH o.2 hbO.1, hab, div_mul_cancel₀ _ hbU.2.1]

theorem sliceAffineImage_eq_adjoin_image {n ρ : ℕ} (hP : P.IsAdmissible n ρ) {t : Finset E} (ht : Algebra.adjoin k (t : Set E) = P.affineRing) :
    P.sliceAffineImage jH = Algebra.adjoin k (P.sliceMapExtendByZero jH '' (t : Set E)) := by
  have hR : ∀ x ∈ P.affineRing, x ∈ P.chart.R := fun x hx => (mem_chartIntersectBase_of_mem_affineRing P hP hx).1
  have hgen : ∀ x ∈ Algebra.adjoin k (t : Set E), P.sliceMapExtendByZero jH x ∈ Algebra.adjoin k (P.sliceMapExtendByZero jH '' (t : Set E)) := by
    intro x hx
    have hxR : ∀ y ∈ Algebra.adjoin k (t : Set E), y ∈ P.chart.R := fun y hy => hR y (by rw [← ht]; exact hy)
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
    | algebraMap r =>
      rw [sliceMapExtendByZero_apply_of_mem_R P jH (P.chart.R.algebraMap_mem r)]
      have e : (⟨algebraMap k E r, P.chart.R.algebraMap_mem r⟩ : P.chart.R) = algebraMap k P.chart.R r := rfl
      rw [e, AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
    | add x y hx hy ihx ihy =>
      rw [sliceMapExtendByZero_add P jH (hxR x hx) (hxR y hy)]; exact add_mem ihx ihy
    | mul x y hx hy ihx ihy =>
      rw [sliceMapExtendByZero_mul P jH (hxR x hx) (hxR y hy)]; exact mul_mem ihx ihy
  apply le_antisymm
  · intro y hy
    obtain ⟨a, ha, rfl⟩ := (mem_sliceAffineImage_iff P jH).1 hy
    rw [← sliceMapExtendByZero_coe]
    exact hgen _ (by rw [ht]; exact ha)
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨x, hx, rfl⟩
    have hxA : x ∈ P.affineRing := by rw [← ht]; exact Algebra.subset_adjoin hx
    exact (mem_sliceAffineImage_iff P jH).2 ⟨⟨x, hR x hxA⟩, hxA, (sliceMapExtendByZero_apply_of_mem_R P jH (hR x hxA)).symm⟩

theorem fg_sliceAffineRing {n ρ : ℕ} (hP : P.IsAdmissible n ρ) : (P.sliceAffineRing jH).FG := by
  classical
  haveI := Desingularization.PerfectBaseField.of_perfectField k
  obtain ⟨t, ht⟩ := hP.2.1.2.2.2.2.1
  have hA1H := sliceAffineImage_eq_adjoin_image P jH hP ht
  have hA1K : ∀ y ∈ P.sliceAffineImage jH, y ∈ P.sliceField jH := fun y hy =>
    IntermediateField.subset_adjoin k _ (sliceAffineImage_le_sliceBaseRing P jH hP hy)
  let T' : Set (P.sliceField jH) := {y | (y : EH) ∈ P.sliceMapExtendByZero jH '' (t : Set E)}
  let A' : Subalgebra k (P.sliceField jH) := Algebra.adjoin k T'
  have hmapA' : A'.map (P.sliceField jH).val = P.sliceAffineImage jH := by
    rw [AlgHom.map_adjoin, hA1H]
    congr 1
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hz
    · intro hy
      exact ⟨⟨y, hA1K y (by rw [hA1H]; exact Algebra.subset_adjoin hy)⟩, hy, rfl⟩
  have hA'iff : ∀ a : P.sliceField jH, a ∈ A' ↔ (a : EH) ∈ P.sliceAffineImage jH := by
    intro a
    rw [← hmapA']
    constructor
    · intro h; exact ⟨a, h, rfl⟩
    · rintro ⟨b, hb, hba⟩
      have : b = a := Subtype.ext hba
      rw [← this]; exact hb
  have hFG : A'.FG := by
    rw [Subalgebra.fg_def]
    refine ⟨T', ?_, rfl⟩
    exact ((t.finite_toSet.image (P.sliceMapExtendByZero jH)).preimage (Set.injOn_of_injective Subtype.val_injective))
  have hFrac : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField A' := by
    intro x
    obtain ⟨p, hp, q, hq, hq0, hpq⟩ := mem_fractions_sliceBaseRing_of_mem_sliceField P jH x.2
    obtain ⟨a1, ha1, b1, hb1, hb10, rfl⟩ := exists_div_sliceAffineImage_of_mem_sliceBaseRing P jH hP hp
    obtain ⟨a2, ha2, b2, hb2, hb20, rfl⟩ := exists_div_sliceAffineImage_of_mem_sliceBaseRing P jH hP hq
    have ha20 : a2 ≠ 0 := by
      intro h; apply hq0; rw [h, zero_div]
    refine ⟨⟨a1 * b2, hA1K _ (mul_mem ha1 hb2)⟩, (hA'iff _).2 (mul_mem ha1 hb2),
      ⟨b1 * a2, hA1K _ (mul_mem hb1 ha2)⟩, (hA'iff _).2 (mul_mem hb1 ha2), ?_, ?_⟩
    · intro h
      have := congrArg Subtype.val h
      exact mul_ne_zero hb10 ha20 this
    · apply Subtype.ext
      show (x : EH) = (a1 * b2) / (b1 * a2)
      rw [hpq]
      field_simp
  obtain ⟨hchart, -⟩ := Desingularization.SemistableReduction.BirationalAlgebra.normalizationFinite k hFG hFrac
  have hnorm : ∀ x : P.sliceField jH, x ∈ Desingularization.LogRegularModels.normalization A' ↔ IsIntegral A' x := by
    intro x
    constructor
    · intro hx
      have hle : Desingularization.LogRegularModels.normalization A' ≤ (integralClosure A' (P.sliceField jH)).restrictScalars k :=
        Algebra.adjoin_le (fun y hy => hy)
      exact hle hx
    · intro hx
      exact Algebra.subset_adjoin hx
  have htr : ∀ x : P.sliceField jH, IsIntegral A' x ↔ IsIntegral (P.sliceAffineImage jH) (x : EH) := by
    intro x
    constructor
    · rintro ⟨p, hpm, hp⟩
      let e : A' →+* P.sliceAffineImage jH :=
        { toFun := fun a => ⟨((a : P.sliceField jH) : EH), (hA'iff a).1 a.2⟩
          map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
      refine ⟨p.map e, hpm.map e, ?_⟩
      rw [Polynomial.eval₂_map]
      have hcomp : (algebraMap (P.sliceAffineImage jH) EH).comp e = ((P.sliceField jH).val : P.sliceField jH →+* EH).comp (algebraMap A' _) :=
        RingHom.ext fun a => rfl
      rw [hcomp, show ((x : P.sliceField jH) : EH) = ((P.sliceField jH).val : P.sliceField jH →+* EH) x from rfl, ← Polynomial.hom_eval₂,
        hp, map_zero]
    · rintro ⟨p, hpm, hp⟩
      let e' : P.sliceAffineImage jH →+* A' :=
        { toFun := fun a => ⟨⟨a, hA1K a a.2⟩, (hA'iff _).2 a.2⟩
          map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
      refine ⟨p.map e', hpm.map e', ?_⟩
      apply Subtype.val_injective
      show ((P.sliceField jH).val : P.sliceField jH →+* EH) (Polynomial.eval₂ (algebraMap A' (P.sliceField jH)) x (p.map e')) =
        ((P.sliceField jH).val : P.sliceField jH →+* EH) 0
      rw [Polynomial.hom_eval₂, Polynomial.eval₂_map, map_zero]
      have hcomp : (((P.sliceField jH).val : P.sliceField jH →+* EH).comp (algebraMap A' (P.sliceField jH))).comp e' =
          algebraMap (P.sliceAffineImage jH) EH := RingHom.ext fun a => rfl
      rw [hcomp]
      exact hp
  have key : (Desingularization.LogRegularModels.normalization A').map (P.sliceField jH).val = P.sliceAffineRing jH := by
    ext y
    rw [Subalgebra.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(htr x).1 ((hnorm x).1 hx), x.2⟩
    · intro hy
      exact ⟨⟨y, hy.2⟩, (hnorm _).2 ((htr _).2 hy.1), rfl⟩
  rw [← key]
  exact hchart.1.map _

end AHfg

end Foliation.AllRanks.Local.Slicing
