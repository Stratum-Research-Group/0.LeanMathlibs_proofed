import Foliation.Statement.LocalUniformizationAfterFiniteGaloisExtensionRankOne

namespace Foliation.Curves.Local.Uniformization

open Statement.RankOne

section Basic

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

def IsSubringUnit (V : Subring F) (x : F) : Prop := x ≠ 0 ∧ x ∈ V ∧ x⁻¹ ∈ V

theorem IsSubringUnit.mul {V : Subring F} {x y : F} (hx : IsSubringUnit V x) (hy : IsSubringUnit V y) :
    IsSubringUnit V (x * y) :=
  ⟨mul_ne_zero hx.1 hy.1, V.mul_mem hx.2.1 hy.2.1, by rw [mul_inv]; exact V.mul_mem hx.2.2 hy.2.2⟩

theorem isSubringUnit_one (V : Subring F) : IsSubringUnit V 1 := ⟨one_ne_zero, V.one_mem, by simp [V.one_mem]⟩

theorem IsSubringUnit.inv {V : Subring F} {x : F} (hx : IsSubringUnit V x) : IsSubringUnit V x⁻¹ :=
  ⟨inv_ne_zero hx.1, hx.2.2, by rw [inv_inv]; exact hx.2.1⟩

def locAtUnits (A : Subalgebra k F) (V : Subring F) : Subalgebra k F where
  carrier := {z | ∃ a ∈ A, ∃ b ∈ A, IsSubringUnit V b ∧ z = a / b}
  mul_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hbV, rfl⟩ ⟨c, hc, d, hd, hdV, rfl⟩
    exact ⟨a * c, A.mul_mem ha hc, b * d, A.mul_mem hb hd, hbV.mul hdV, by rw [mul_div_mul_comm]⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hbV, rfl⟩ ⟨c, hc, d, hd, hdV, rfl⟩
    refine ⟨a * d + b * c, A.add_mem (A.mul_mem ha hd) (A.mul_mem hb hc), b * d, A.mul_mem hb hd,
      hbV.mul hdV, ?_⟩
    rw [div_add_div _ _ hbV.1 hdV.1]
  algebraMap_mem' := fun c =>
    ⟨algebraMap k F c, A.algebraMap_mem c, 1, A.one_mem, isSubringUnit_one V, by rw [div_one]⟩

theorem mem_locAtUnits {A : Subalgebra k F} {V : Subring F} {z : F} :
    z ∈ locAtUnits A V ↔ ∃ a ∈ A, ∃ b ∈ A, IsSubringUnit V b ∧ z = a / b := Iff.rfl

theorem le_locAtUnits (A : Subalgebra k F) (V : Subring F) : A ≤ locAtUnits A V := fun a ha =>
  ⟨a, ha, 1, A.one_mem, isSubringUnit_one V, by rw [div_one]⟩

theorem locAtUnits_le_locAtUnits {A B : Subalgebra k F} {V : Subring F} (h : A ≤ locAtUnits B V) :
    locAtUnits A V ≤ locAtUnits B V := by
  rintro _ ⟨a, ha, b, hb, hbV, rfl⟩
  obtain ⟨a1, ha1, a2, ha2, ha2V, rfl⟩ := h ha
  obtain ⟨b1, hb1, b2, hb2, hb2V, rfl⟩ := h hb
  have hb1V : IsSubringUnit V b1 := by
    have : b1 = b1 / b2 * b2 := by rw [div_mul_cancel₀ _ hb2V.1]
    rw [this]; exact hbV.mul hb2V
  refine ⟨a1 * b2, B.mul_mem ha1 hb2, a2 * b1, B.mul_mem ha2 hb1, ha2V.mul hb1V, ?_⟩
  rw [div_div_div_eq]

theorem mem_of_mem_locAtUnits {A : Subalgebra k F} {V : Subring F} (hA : ∀ a ∈ A, a ∈ V) {z : F}
    (hz : z ∈ locAtUnits A V) : z ∈ V := by
  obtain ⟨a, ha, b, -, hbV, rfl⟩ := hz
  rw [div_eq_mul_inv]; exact V.mul_mem (hA a ha) hbV.2.2

theorem mem_of_mem_adjoin_of_subset {V : Subring F} (hk : ∀ c : k, algebraMap k F c ∈ V) {s : Set F}
    (hs : s ⊆ V) {z : F} (hz : z ∈ Algebra.adjoin k s) : z ∈ V := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx => exact hs hx
  | algebraMap c => exact hk c
  | add x y _ _ hx hy => exact V.add_mem hx hy
  | mul x y _ _ hx hy => exact V.mul_mem hx hy

variable {m : ℕ}

def IsCentreChartIndex (y : Fin (m + 1) → F) (V : Subring F) (i : Fin (m + 1)) : Prop :=
  y i ≠ 0 ∧ ∀ j, y j / y i ∈ V

def DominatedBySubring (V : Subring F) (R : Set F) : Prop :=
  ∀ x ∈ R, x ∈ V ∧ (IsNonunitIn R x ↔ IsNonunitIn (V : Set F) x)

theorem not_isNonunitIn_iff_isSubringUnit {V : Subring F} {x : F} (hx : x ∈ V) :
    ¬ IsNonunitIn (V : Set F) x ↔ IsSubringUnit V x := by
  unfold IsNonunitIn IsSubringUnit
  constructor
  · intro h; push Not at h; exact ⟨h.1, hx, h.2⟩
  · rintro ⟨h0, -, h1⟩ (h | h)
    · exact h0 h
    · exact h h1

theorem mem_of_mem_affinePiece_of_isCentreChartIndex {y : Fin (m + 1) → F} {V : Subring F} {i : Fin (m + 1)}
    (hk : ∀ c : k, algebraMap k F c ∈ V) (hi : IsCentreChartIndex y V i) {z : F}
    (hz : z ∈ affinePiece k y i) : z ∈ V :=
  mem_of_mem_adjoin_of_subset hk (by rintro _ ⟨j, rfl⟩; exact hi.2 j) hz

theorem isSubringUnit_ratio {y : Fin (m + 1) → F} {V : Subring F} {i j : Fin (m + 1)}
    (hi : IsCentreChartIndex y V i) (hj : IsCentreChartIndex y V j) : IsSubringUnit V (y i / y j) :=
  ⟨div_ne_zero hi.1 hj.1, hj.2 i, by rw [inv_div]; exact hi.2 j⟩

theorem affinePiece_le_locAtUnits {y : Fin (m + 1) → F} {V : Subring F} {i j : Fin (m + 1)}
    (hi : IsCentreChartIndex y V i) (hj : IsCentreChartIndex y V j) :
    affinePiece k y i ≤ locAtUnits (affinePiece k y j) V := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨l, rfl⟩
  refine ⟨y l / y j, Algebra.subset_adjoin ⟨l, rfl⟩, y i / y j, Algebra.subset_adjoin ⟨i, rfl⟩,
    isSubringUnit_ratio hi hj, ?_⟩
  rw [div_div_div_cancel_right₀ hj.1]

theorem locAtUnits_affinePiece_eq {y : Fin (m + 1) → F} {V : Subring F} {i j : Fin (m + 1)}
    (hi : IsCentreChartIndex y V i) (hj : IsCentreChartIndex y V j) :
    locAtUnits (affinePiece k y i) V = locAtUnits (affinePiece k y j) V :=
  le_antisymm (locAtUnits_le_locAtUnits (affinePiece_le_locAtUnits hi hj))
    (locAtUnits_le_locAtUnits (affinePiece_le_locAtUnits hj hi))

theorem locAtUnits_dominatedBySubring {A : Subalgebra k F} {V : Subring F} (hA : ∀ a ∈ A, a ∈ V) :
    DominatedBySubring V (locAtUnits A V : Set F) := by
  rintro _ ⟨a, ha, b, hb, hbV, rfl⟩
  have hzV : a / b ∈ V := by rw [div_eq_mul_inv]; exact V.mul_mem (hA a ha) hbV.2.2
  refine ⟨hzV, ?_, ?_⟩
  · intro hR
    by_contra hV
    rw [not_isNonunitIn_iff_isSubringUnit hzV] at hV
    have haV : IsSubringUnit V a := by
      have : a = a / b * b := by rw [div_mul_cancel₀ _ hbV.1]
      rw [this]; exact hV.mul hbV
    rcases hR with h | h
    · exact hV.1 h
    · exact h ⟨b, hb, a, ha, haV, by rw [inv_div]⟩
  · intro hV
    rcases hV with h | h
    · exact Or.inl h
    · exact Or.inr fun h' => h (mem_of_mem_locAtUnits hA h')

theorem exists_eq_locAtUnits_of_dominatedBySubring {y : Fin (m + 1) → F} {V : Subring F} {R : Subalgebra k F}
    (hR : IsLocalRingOfModel k y R) (hD : DominatedBySubring V (R : Set F)) :
    ∃ j, IsCentreChartIndex y V j ∧ R = locAtUnits (affinePiece k y j) V := by
  obtain ⟨j, hj0, P, hP, hRP⟩ := hR
  have hAR : ∀ a : affinePiece k y j, (a : F) ∈ (R : Set F) := fun a => by
    rw [hRP]; exact ⟨a, 1, fun h => hP.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩
  have hmin : IsCentreChartIndex y V j :=
    ⟨hj0, fun l => (hD _ (hAR ⟨_, Algebra.subset_adjoin ⟨l, rfl⟩⟩)).1⟩
  refine ⟨j, hmin, ?_⟩
  have hne : ∀ c : affinePiece k y j, c ∉ P → (c : F) ≠ 0 := by
    intro c hc h
    apply hc
    have : c = 0 := Subtype.ext h
    rw [this]; exact P.zero_mem

  have key : ∀ b : affinePiece k y j, b ∉ P ↔ IsSubringUnit V (b : F) := by
    intro b
    have hbV := (hD _ (hAR b)).1
    constructor
    · intro hb
      rw [← not_isNonunitIn_iff_isSubringUnit hbV, ← (hD _ (hAR b)).2]
      rintro (h | h)
      · exact hne b hb h
      · apply h; rw [hRP]
        exact ⟨1, b, hb, by simp⟩
    · intro hbU hbP
      have hnon : IsNonunitIn (R : Set F) (b : F) := by
        right
        rw [hRP]
        rintro ⟨a', c, hc, hac⟩
        apply hc
        have hc0 := hne c hc
        have : c = a' * b := by
          apply Subtype.ext
          simp only [Subalgebra.coe_mul]
          rw [eq_div_iff hc0] at hac
          have hb0 := hbU.1
          field_simp at hac
          linear_combination hac
        rw [this]; exact P.mul_mem_left a' hbP
      rw [(hD _ (hAR b)).2] at hnon
      exact (not_isNonunitIn_iff_isSubringUnit hbV).2 hbU hnon
  apply le_antisymm
  · intro z hz
    rw [← SetLike.mem_coe, hRP] at hz
    obtain ⟨a, b, hb, rfl⟩ := hz
    exact ⟨a, a.2, b, b.2, (key b).1 hb, rfl⟩
  · rintro _ ⟨a, ha, b, hb, hbV, rfl⟩
    rw [← SetLike.mem_coe, hRP]
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, (key ⟨b, hb⟩).2 hbV, rfl⟩

theorem dominatedBySubring_localRingOfModel_unique {y : Fin (m + 1) → F} {V : Subring F} {R R' : Subalgebra k F}
    (hR : IsLocalRingOfModel k y R) (hR' : IsLocalRingOfModel k y R')
    (hD : DominatedBySubring V (R : Set F)) (hD' : DominatedBySubring V (R' : Set F)) : R = R' := by
  obtain ⟨j, hj, rfl⟩ := exists_eq_locAtUnits_of_dominatedBySubring hR hD
  obtain ⟨j', hj', rfl⟩ := exists_eq_locAtUnits_of_dominatedBySubring hR' hD'
  exact locAtUnits_affinePiece_eq hj hj'

end Basic

end Foliation.Curves.Local.Uniformization

namespace Foliation.Curves.Local.Uniformization

open Statement.RankOne

section Val

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {m : ℕ}

theorem isUnit_subtype_iff_isSubringUnit {V : Subring F} {x : F} (hx : x ∈ V) :
    IsUnit (⟨x, hx⟩ : V) ↔ IsSubringUnit V x := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := h.exists_right_inv
    have h1 : x * (w : F) = 1 := congrArg Subtype.val hw
    have hx0 : x ≠ 0 := left_ne_zero_of_mul_eq_one h1
    have : (w : F) = x⁻¹ := eq_inv_of_mul_eq_one_right h1
    exact ⟨hx0, hx, this ▸ w.2⟩
  · rintro ⟨hx0, -, hxi⟩
    exact isUnit_iff_exists_inv.2 ⟨⟨x⁻¹, hxi⟩, Subtype.ext (by simp [hx0])⟩

theorem exists_isCentreChartIndex (V : ValuationSubring F) (y : Fin (m + 1) → F) (h : ∃ i, y i ≠ 0) :
    ∃ i, IsCentreChartIndex y V.toSubring i := by
  obtain ⟨i0, hi0⟩ := h
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => V.valuation (y i))
    ⟨i0, Finset.mem_univ _⟩
  have hpos : 0 < V.valuation (y i0) := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hi0
  have hyi : y i ≠ 0 := by
    intro h0
    have := hi i0 (Finset.mem_univ _)
    rw [h0, map_zero] at this
    exact absurd this (not_le.2 hpos)
  refine ⟨i, hyi, fun j => ?_⟩
  show y j / y i ∈ V
  rw [← V.valuation_le_one_iff, map_div₀]
  have hvi : V.valuation (y i) ≠ 0 := (Valuation.ne_zero_iff _).2 hyi
  rw [div_le_one₀ (zero_lt_iff.2 hvi)]
  exact hi j (Finset.mem_univ _)

theorem locAtUnits_isLocalRingOfModel (V : ValuationSubring F) (hk : ∀ c : k, algebraMap k F c ∈ V)
    {y : Fin (m + 1) → F} {i : Fin (m + 1)} (hi : IsCentreChartIndex y V.toSubring i) :
    IsLocalRingOfModel k y (locAtUnits (affinePiece k y i) V.toSubring) := by
  have hA : ∀ a ∈ affinePiece k y i, a ∈ V.toSubring := fun a ha => mem_of_mem_affinePiece_of_isCentreChartIndex hk hi ha
  let f : affinePiece k y i →+* V :=
    ((affinePiece k y i).val.toRingHom).codRestrict V.toSubring (fun a => hA a a.2)
  let P : Ideal (affinePiece k y i) := Ideal.comap f (IsLocalRing.maximalIdeal V)
  have key : ∀ b : affinePiece k y i, b ∉ P ↔ IsSubringUnit V.toSubring (b : F) := by
    intro b
    show ¬ (f b ∈ IsLocalRing.maximalIdeal V) ↔ _
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
    exact isUnit_subtype_iff_isSubringUnit (V := V.toSubring) (hA b b.2)
  refine ⟨i, hi.1, P, Ideal.comap_isPrime _ _, ?_⟩
  ext z
  constructor
  · rintro ⟨a, ha, b, hb, hbV, rfl⟩
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, (key ⟨b, hb⟩).2 hbV, rfl⟩
  · rintro ⟨a, b, hb, rfl⟩
    exact ⟨a, a.2, b, b.2, (key b).1 hb, rfl⟩

theorem isLocalRing_of_isLocalRingOfModel {y : Fin (m + 1) → F} {R : Subalgebra k F}
    (hR : IsLocalRingOfModel k y R) : IsLocalRing R.toSubring := by
  obtain ⟨j, -, P, hP, hRP⟩ := hR
  have hne : ∀ c : affinePiece k y j, c ∉ P → (c : F) ≠ 0 := by
    intro c hc h
    apply hc
    have : c = 0 := Subtype.ext h
    rw [this]; exact P.zero_mem

  have unit_iff : ∀ (z : R.toSubring) (a b : affinePiece k y j), b ∉ P → (z : F) = a / b →
      (IsUnit z ↔ a ∉ P) := by
    intro z a b hb hz
    rw [show z = ⟨(z : F), z.2⟩ from rfl, isUnit_subtype_iff_isSubringUnit]
    constructor
    · rintro ⟨hz0, -, hzi⟩ haP
      have : (z : F)⁻¹ ∈ (R : Set F) := hzi
      rw [hRP] at this
      obtain ⟨a', c, hc, hac⟩ := this
      have ha0 : (a : F) ≠ 0 := by
        intro h; apply hz0; rw [hz, h, zero_div]
      have hbc : b * c = a' * a := by
        apply Subtype.ext
        simp only [Subalgebra.coe_mul]
        rw [hz, inv_div] at hac
        have hb0 := hne b hb
        have hc0 := hne c hc
        field_simp at hac
        linear_combination hac
      have : b * c ∈ P := by rw [hbc]; exact P.mul_mem_left a' haP
      rcases hP.mem_or_mem this with h | h
      · exact hb h
      · exact hc h
    · intro ha
      have ha0 := hne a ha
      have hb0 := hne b hb
      refine ⟨by rw [hz]; exact div_ne_zero ha0 hb0, z.2, ?_⟩
      show (z : F)⁻¹ ∈ (R : Set F)
      rw [hRP, hz, inv_div]
      exact ⟨b, a, ha, rfl⟩
  have rep : ∀ z : R.toSubring, ∃ a b : affinePiece k y j, b ∉ P ∧ (z : F) = a / b := by
    intro z
    have : (z : F) ∈ (R : Set F) := z.2
    rw [hRP] at this
    exact this
  refine IsLocalRing.of_nonunits_add ?_
  intro z1 z2 h1 h2
  obtain ⟨a1, b1, hb1, hz1⟩ := rep z1
  obtain ⟨a2, b2, hb2, hz2⟩ := rep z2
  have ha1 : a1 ∈ P := by
    by_contra h; exact h1 ((unit_iff z1 a1 b1 hb1 hz1).2 h)
  have ha2 : a2 ∈ P := by
    by_contra h; exact h2 ((unit_iff z2 a2 b2 hb2 hz2).2 h)
  have hb12 : b1 * b2 ∉ P := fun h => (hP.mem_or_mem h).elim hb1 hb2
  have hz : ((z1 + z2 : R.toSubring) : F) = ((a1 * b2 + b1 * a2 : affinePiece k y j) : F) /
      ((b1 * b2 : affinePiece k y j) : F) := by
    simp only [Subring.coe_add, Subalgebra.coe_add, Subalgebra.coe_mul, hz1, hz2]
    rw [div_add_div _ _ (hne b1 hb1) (hne b2 hb2)]
  rw [mem_nonunits_iff, unit_iff _ _ _ hb12 hz, not_not]
  exact P.add_mem (P.mul_mem_right _ ha1) (P.mul_mem_left _ ha2)

theorem exists_valuationSubring_dominatedBySubring {y : Fin (m + 1) → F} {R : Subalgebra k F}
    (hR : IsLocalRingOfModel k y R) :
    ∃ V : ValuationSubring F, (∀ c : k, algebraMap k F c ∈ V) ∧ DominatedBySubring V.toSubring (R : Set F) := by
  have := isLocalRing_of_isLocalRingOfModel hR
  obtain ⟨V, hle, hloc⟩ := (LocalSubring.mk R.toSubring).exists_le_valuationSubring
  refine ⟨V, fun c => hle (R.algebraMap_mem c), fun x hx => ⟨hle hx, ?_⟩⟩
  have hxV : x ∈ V.toSubring := hle hx
  have e1 : ¬ IsNonunitIn (R : Set F) x ↔ IsSubringUnit R.toSubring x := by
    unfold IsNonunitIn IsSubringUnit
    constructor
    · intro h; push Not at h; exact ⟨h.1, hx, h.2⟩
    · rintro ⟨h0, -, h1⟩ (h | h)
      · exact h0 h
      · exact h h1
  rw [← not_iff_not, e1, not_isNonunitIn_iff_isSubringUnit hxV, ← isUnit_subtype_iff_isSubringUnit (V := R.toSubring) hx,
    ← isUnit_subtype_iff_isSubringUnit (V := V.toSubring) hxV]
  constructor
  · intro h; exact h.map (Subring.inclusion hle)
  · intro h
    exact (isUnit_map_iff (Subring.inclusion hle) (⟨x, hx⟩ : R.toSubring)).1 h

theorem exists_image_isLocalRingOfModel (σ : F ≃ₐ[k] F) {y : Fin (m + 1) → F}
    (hσ : ∀ j, ∃ j', σ (y j) = y j') (hσ' : ∀ j', ∃ j, σ (y j) = y j')
    {R : Subalgebra k F} (hR : IsLocalRingOfModel k y R) :
    ∃ R' : Subalgebra k F, IsLocalRingOfModel k y R' ∧ (R' : Set F) = σ '' (R : Set F) := by
  obtain ⟨V, hk, hD⟩ := exists_valuationSubring_dominatedBySubring hR
  obtain ⟨j, hj, rfl⟩ := exists_eq_locAtUnits_of_dominatedBySubring hR hD
  obtain ⟨j', hj'⟩ := hσ j
  let V' : ValuationSubring F := V.comap (σ.symm : F ≃ₐ[k] F).toRingHom
  have memV' : ∀ z, z ∈ V'.toSubring ↔ σ.symm z ∈ V := fun z => Iff.rfl
  have hk' : ∀ c : k, algebraMap k F c ∈ V' := fun c => by
    show σ.symm (algebraMap k F c) ∈ V
    rw [AlgEquiv.commutes]; exact hk c
  have hmin : IsCentreChartIndex y V'.toSubring j' := by
    refine ⟨by rw [← hj']; exact (map_ne_zero σ).2 hj.1, fun l => ?_⟩
    obtain ⟨l0, hl0⟩ := hσ' l
    rw [memV', ← hl0, ← hj', ← map_div₀, AlgEquiv.symm_apply_apply]
    exact hj.2 l0
  refine ⟨_, locAtUnits_isLocalRingOfModel V' hk' hmin, ?_⟩
  have hmap : ∀ a, a ∈ affinePiece k y j' ↔ σ.symm a ∈ affinePiece k y j := by
    have e : affinePiece k y j' = (affinePiece k y j).map (σ : F →ₐ[k] F) := by
      unfold affinePiece
      rw [← Algebra.adjoin_image]
      congr 1
      ext z
      constructor
      · rintro ⟨l, rfl⟩
        obtain ⟨l0, hl0⟩ := hσ' l
        exact ⟨y l0 / y j, ⟨l0, rfl⟩, by simp [map_div₀, hl0, hj']⟩
      · rintro ⟨_, ⟨l0, rfl⟩, rfl⟩
        obtain ⟨l, hl⟩ := hσ l0
        exact ⟨l, by simp [map_div₀, hl, hj']⟩
    intro a
    rw [e, Subalgebra.mem_map]
    constructor
    · rintro ⟨b, hb, rfl⟩; simpa using hb
    · intro h; exact ⟨_, h, by simp⟩
  have hunit : ∀ b, IsSubringUnit V'.toSubring b ↔ IsSubringUnit V.toSubring (σ.symm b) := by
    intro b
    unfold IsSubringUnit
    rw [memV', memV', map_inv₀]
    simp
  ext z
  constructor
  · rintro ⟨a, ha, b, hb, hbV, rfl⟩
    refine ⟨σ.symm a / σ.symm b, ⟨_, (hmap a).1 ha, _, (hmap b).1 hb, (hunit b).1 hbV, rfl⟩, ?_⟩
    simp [map_div₀]
  · rintro ⟨_, ⟨a, ha, b, hb, hbV, rfl⟩, rfl⟩
    refine ⟨σ a, (hmap _).2 (by simpa using ha), σ b, (hmap _).2 (by simpa using hb),
      (hunit _).2 (by simpa using hbV), ?_⟩
    simp [map_div₀]

theorem isFractionRing_of_forall_eq_div {R : Subalgebra k F}
    (h : ∀ x : F, ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ x = a / b) : IsFractionRing R F := by
  refine (isLocalization_iff (M := nonZeroDivisors R) (S := F)).2 ⟨fun y => ?_, fun z => ?_, fun {x y} hxy => ?_⟩
  · refine IsUnit.mk0 _ ?_
    intro h0
    apply nonZeroDivisors.ne_zero y.2
    exact Subtype.ext h0
  · obtain ⟨a, ha, b, hb, hb0, rfl⟩ := h z
    have hbn : (⟨b, hb⟩ : R) ∈ nonZeroDivisors R :=
      mem_nonZeroDivisors_of_ne_zero (fun h => hb0 (congrArg Subtype.val h))
    refine ⟨(⟨a, ha⟩, ⟨⟨b, hb⟩, hbn⟩), ?_⟩
    show a / b * b = a
    rw [div_mul_cancel₀ _ hb0]
  · exact ⟨1, by rw [Subtype.ext hxy]⟩

theorem isIntegral_mul_of_coeff {A : Subalgebra k F} {p : Polynomial F} (hp : p.Monic)
    {x b : F} (hx : Polynomial.aeval x p = 0)
    (hc : ∀ i < p.natDegree, b ^ (p.natDegree - i) * p.coeff i ∈ A) : IsIntegral A (b * x) := by
  set q := p.scaleRoots b
  have hq : q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, Polynomial.natDegree_scaleRoots,
      Polynomial.coeff_scaleRoots, Nat.sub_self, pow_zero, mul_one]
    exact hp
  have hqx : Polynomial.aeval (b * x) q = 0 := by
    have := Polynomial.scaleRoots_aeval_eq_zero (r := b) hx
    simpa using this
  have hlift : q ∈ Polynomial.lifts (algebraMap A F) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [Polynomial.coeff_scaleRoots]
    rcases lt_trichotomy i p.natDegree with h | h | h
    · obtain ⟨c, hcA⟩ := (⟨_, hc i h⟩ : ∃ c : F, c ∈ A)
      refine ⟨⟨_, hc i h⟩, ?_⟩
      simp [mul_comm]
    · subst h
      rw [Nat.sub_self, pow_zero, mul_one, ← Polynomial.leadingCoeff, hp.leadingCoeff]
      exact ⟨1, map_one _⟩
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h, zero_mul]
      exact ⟨0, map_zero _⟩
  obtain ⟨q', hq'map, -, hq'monic⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift hq
  refine ⟨q', hq'monic, ?_⟩
  rw [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap F, hq'map]
  exact hqx

theorem exists_common_denom_locAtUnits {A : Subalgebra k F} {V : Subring F} (s : Finset F)
    (hs : ∀ z ∈ s, z ∈ locAtUnits A V) : ∃ b ∈ A, IsSubringUnit V b ∧ ∀ z ∈ s, b * z ∈ A := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, A.one_mem, isSubringUnit_one V, by simp⟩
  | insert z s hzs ih =>
    obtain ⟨b, hb, hbV, hbs⟩ := ih (fun w hw => hs w (Finset.mem_insert_of_mem hw))
    obtain ⟨a, ha, c, hc, hcV, hz⟩ := hs z (Finset.mem_insert_self z s)
    refine ⟨b * c, A.mul_mem hb hc, hbV.mul hcV, fun w hw => ?_⟩
    rcases Finset.mem_insert.1 hw with rfl | hw
    · rw [hz, mul_assoc, mul_div_cancel₀ _ hcV.1]; exact A.mul_mem hb ha
    · rw [mul_comm b c, mul_assoc]; exact A.mul_mem hc (hbs w hw)

theorem isIntegrallyClosed_locAtUnits {A : Subalgebra k F} (V : Subring F)
    (hA : ∀ x : F, IsIntegral A x → x ∈ A)
    (hfrac : ∀ x : F, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) :
    IsIntegrallyClosed (locAtUnits A V) := by
  have hfracR : ∀ x : F, ∃ a ∈ locAtUnits A V, ∃ b ∈ locAtUnits A V, b ≠ 0 ∧ x = a / b := fun x => by
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac x
    exact ⟨a, le_locAtUnits A V ha, b, le_locAtUnits A V hb, hb0, rfl⟩
  have := isFractionRing_of_forall_eq_div hfracR
  rw [isIntegrallyClosed_iff F]
  intro x hx
  obtain ⟨p, hpm, hpx⟩ := hx
  let pF : Polynomial F := p.map (algebraMap (locAtUnits A V) F)
  have hpF : pF.Monic := hpm.map _
  have hpFx : Polynomial.aeval x pF = 0 := by
    rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_def]; exact hpx
  classical
  obtain ⟨b, hb, hbV, hbs⟩ := exists_common_denom_locAtUnits (A := A) (V := V)
    ((Finset.range pF.natDegree).image pF.coeff) (by
      intro z hz
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
      simp only [pF, Polynomial.coeff_map]
      exact (p.coeff i).2)
  have hint : IsIntegral A (b * x) := by
    refine isIntegral_mul_of_coeff hpF hpFx (fun i hi => ?_)
    have h1 : b * pF.coeff i ∈ A := hbs _ (Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, rfl⟩)
    have : b ^ (pF.natDegree - i) * pF.coeff i =
        b ^ (pF.natDegree - i - 1) * (b * pF.coeff i) := by
      rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel (Nat.sub_pos_of_lt hi)]
    rw [this]
    exact A.mul_mem (A.pow_mem hb _) h1
  have hbx := hA _ hint
  refine ⟨⟨x, b * x, hbx, b, hb, hbV, ?_⟩, rfl⟩
  rw [mul_div_cancel_left₀ _ hbV.1]

end Val

end Foliation.Curves.Local.Uniformization
