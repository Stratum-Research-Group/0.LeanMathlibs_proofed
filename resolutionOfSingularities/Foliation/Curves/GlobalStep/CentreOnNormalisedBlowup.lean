import Foliation.Curves.GlobalStep.HeightOneValuationExtension

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Compat.Algebra Statement.CompleteModels
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem valuation_nonneg_of_isIntegral (ν : AddValuation K (WithTop ℤ)) (R : Subalgebra k K) (hR : ∀ x ∈ R, 0 ≤ ν x) {x : K}
    (hx : IsIntegral R x) : 0 ≤ ν x := by
  let v : Valuation K (Multiplicative (WithTop ℤ)ᵒᵈ) := ν
  have key : ∀ y : K, y ∈ v.integer ↔ 0 ≤ ν y := by
    intro y
    show v y ≤ 1 ↔ _
    rfl
  have hsub : ∀ y : R, (y : K) ∈ v.integer := fun y => (key y).2 (hR y y.2)
  let f : R →+* v.integer := (Subalgebra.val R).toRingHom.codRestrict v.integer hsub
  obtain ⟨p, hpm, hp⟩ := hx
  have hI : IsIntegral v.integer x := by
    refine ⟨p.map f, hpm.map f, ?_⟩
    rw [Polynomial.eval₂_map]
    have hc : (algebraMap v.integer K).comp f = algebraMap R K := by ext; rfl
    rw [hc]; exact hp
  exact (key x).1 ((Valuation.integer.integers v).mem_of_integral hI)

def valuationSubalgebra' (Q : AddValuation K (WithTop ℤ)) (hk : ∀ c : k, c ≠ 0 → Q (algebraMap k K c) = 0) : Subalgebra k K where
  carrier := {x | 0 ≤ Q x}
  mul_mem' := fun {a b} ha hb => by
    show 0 ≤ Q (a * b); rw [AddValuation.map_mul]; exact add_nonneg ha hb
  add_mem' := fun {a b} ha hb => le_trans (le_min ha hb) (AddValuation.map_add Q a b)
  algebraMap_mem' := fun c => by
    by_cases h : c = 0
    · show 0 ≤ Q (algebraMap k K c); simp [h]
    · show 0 ≤ Q (algebraMap k K c); rw [hk c h]

def posValueIdeal (B : Subalgebra k K) (Q : AddValuation K (WithTop ℤ)) (hB : ∀ x ∈ B, 0 ≤ Q x) : Ideal B where
  carrier := {b | 0 < Q (b : K)}
  add_mem' := fun {a b} ha hb => lt_of_lt_of_le (lt_min ha hb) (AddValuation.map_add Q _ _)
  zero_mem' := by show 0 < Q ((0 : B) : K); simp
  smul_mem' := fun c {b} hb => by
    show 0 < Q ((c : K) * (b : K))
    rw [AddValuation.map_mul]; exact lt_of_lt_of_le hb (le_add_of_nonneg_left (hB c c.2))

theorem posValueIdeal_isPrime (B : Subalgebra k K) (Q : AddValuation K (WithTop ℤ)) (hB : ∀ x ∈ B, 0 ≤ Q x) :
    (posValueIdeal B Q hB).IsPrime := by
  refine ⟨?_, ?_⟩
  · rw [Ne, Ideal.eq_top_iff_one]
    show ¬ (0 < Q ((1 : B) : K)); simp
  · intro a b hab
    change 0 < Q ((a : K) * (b : K)) at hab
    rw [AddValuation.map_mul] at hab
    by_contra hc
    push Not at hc
    have ha : Q (a : K) ≤ 0 := not_lt.1 (fun h => hc.1 h)
    have hb : Q (b : K) ≤ 0 := not_lt.1 (fun h => hc.2 h)
    have : Q (a : K) + Q (b : K) ≤ 0 := by simpa using add_le_add ha hb
    exact absurd (lt_of_lt_of_le hab this) (lt_irrefl _)

theorem valuation_nonpos_of_inv_nonneg {Q : AddValuation K (WithTop ℤ)} {x : K} (hx : 0 ≤ Q x⁻¹) (hx0 : x ≠ 0) : Q x ≤ 0 := by
  obtain ⟨a, ha⟩ := exists_int_val_eq_of_ne_zero Q hx0
  have : Q x⁻¹ = ((-a : ℤ) : WithTop ℤ) := by
    rw [AddValuation.map_inv, ha]; rfl
  rw [this] at hx; rw [ha]
  have : (0 : ℤ) ≤ -a := by exact_mod_cast hx
  exact_mod_cast (by omega : a ≤ 0)

theorem exists_centre_on_nbl (V : Model k K) (J : IdealSheaf k K) {R₁ : Subalgebra k K} (hR₁ : R₁ ∈ V) {r : ℕ} (f : Fin r → K)
    (hJ : J R₁ = spanIn R₁ (Set.range f)) (hne : ∃ i, f i ≠ 0) (Q : AddValuation K (WithTop ℤ))
    (hk : ∀ c : k, c ≠ 0 → Q (algebraMap k K c) = 0) (hQ : ValuationDominates Q (R₁ : Set K)) :
    ∃ c' ∈ normalizedBlowup V J, Dominates c' R₁ ∧ ValuationDominates Q (c' : Set K) ∧
      ∃ i, f i ≠ 0 ∧ (∀ i', Q (f i) ≤ Q (f i')) ∧ ∀ i', f i' / f i ∈ c' := by
  classical
  obtain ⟨i₁, hi₁⟩ := hne
  haveI : Nonempty (Fin r) := ⟨i₁⟩
  obtain ⟨i, -, hi⟩ := Finset.univ.exists_min_image (fun i => Q (f i)) Finset.univ_nonempty
  have hmin : ∀ i', Q (f i) ≤ Q (f i') := fun i' => hi i' (Finset.mem_univ _)
  have hj0 : f i ≠ 0 := by
    intro h
    have := hmin i₁
    rw [h, AddValuation.map_zero, top_le_iff, AddValuation.top_iff] at this
    exact hi₁ this
  set j := f i with hjdef
  obtain ⟨qj, hqj⟩ := exists_int_val_eq_of_ne_zero Q hj0
  have hR₁Q : ∀ x ∈ R₁, 0 ≤ Q x := fun x hx => (hQ x hx).1

  have hJj : ∀ x ∈ J R₁, Q j ≤ Q x := by
    intro x hx
    rw [hJ] at hx
    unfold spanIn at hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨i', rfl⟩ := hx; exact hmin i'
    | zero => simp
    | add x y _ _ hx hy => exact le_trans (le_min hx hy) (AddValuation.map_add Q _ _)
    | smul a x _ hx =>
      show Q j ≤ Q ((a : K) * x)
      rw [AddValuation.map_mul]; exact le_trans hx (le_add_of_nonneg_left (hR₁Q a a.2))
  have hdivpos : ∀ x ∈ J R₁, 0 ≤ Q (x / j) := by
    intro x hx
    have h := hJj x hx
    rw [hqj] at h
    by_cases hx0 : x = 0
    · simp [hx0]
    obtain ⟨a, ha⟩ := exists_int_val_eq_of_ne_zero Q hx0
    rw [ha] at h
    have e : Q (x / j) = ((a - qj : ℤ) : WithTop ℤ) := by
      rw [div_eq_mul_inv, AddValuation.map_mul, AddValuation.map_inv, ha, hqj]; rfl
    have : qj ≤ a := by exact_mod_cast h
    rw [e]; exact_mod_cast (by omega : (0 : ℤ) ≤ a - qj)
  set B0 := Algebra.adjoin k ((R₁ : Set K) ∪ (fun x => x / j) '' J R₁) with hB0def
  have hB0 : ∀ x ∈ B0, 0 ≤ Q x := by
    have : B0 ≤ valuationSubalgebra' Q hk := by
      rw [hB0def, Algebra.adjoin_le_iff]
      rintro x (hx | ⟨y, hy, rfl⟩)
      · exact hR₁Q x hx
      · exact hdivpos y hy
    exact fun x hx => this hx
  set B := normalization B0 with hBdef
  have hB : ∀ x ∈ B, 0 ≤ Q x := by
    have : B ≤ valuationSubalgebra' Q hk := by
      rw [hBdef, normalization, Algebra.adjoin_le_iff]
      intro x hx
      exact valuation_nonneg_of_isIntegral Q B0 hB0 hx
    exact fun x hx => this hx
  have hB0B : B0 ≤ B := fun x hx => Algebra.subset_adjoin (isIntegral_algebraMap (R := B0) (x := ⟨x, hx⟩))
  set P := posValueIdeal B Q hB with hPdef
  have hP : P.IsPrime := posValueIdeal_isPrime B Q hB
  set c' := localizationAt B P with hc'def
  have hBc' : B ≤ c' := le_localizationAt B P
  have hR₁c' : R₁ ≤ c' := fun x hx => hBc' (hB0B (Algebra.subset_adjoin (Or.inl hx)))

  have hmem : ∀ x ∈ c', ∃ a b : B, b ∉ P ∧ x = (a : K) / (b : K) := fun x hx => (mem_localizationAt_iff_exists_div hP x).1 hx
  have hbP : ∀ b : B, b ∉ P → Q (b : K) = 0 := by
    intro b hb
    exact le_antisymm (not_lt.1 hb) (hB b b.2)
  have hQc' : ∀ x ∈ c', 0 ≤ Q x := by
    intro x hx
    obtain ⟨a, b, hb, rfl⟩ := hmem x hx
    rw [AddValuation.map_div, hbP b hb, sub_zero]; exact hB a a.2
  have hunit : ∀ x ∈ c', x ≠ 0 → x⁻¹ ∈ c' → Q x = 0 := by
    intro x hx hx0 hxi
    exact le_antisymm (valuation_nonpos_of_inv_nonneg (hQc' _ hxi) hx0) (hQc' x hx)
  have hdom : Dominates c' R₁ := by
    refine ⟨hR₁c', fun x hx => ?_⟩
    have hpos : 0 < Q x := ((hQ x hx.1).2).2 ((isNonunitIn_iff_mem_nonUnits hx.1).2 hx)
    refine ⟨hR₁c' hx.1, fun hu => ?_⟩
    rw [hunit x hu.1 hu.2.1 hu.2.2] at hpos
    exact lt_irrefl _ hpos
  have hval : ValuationDominates Q (c' : Set K) := by
    intro x hx
    refine ⟨hQc' x hx, ?_⟩
    rw [isNonunitIn_iff_mem_nonUnits hx]
    constructor
    · intro hpos
      refine ⟨hx, fun hu => ?_⟩
      rw [hunit x hu.1 hu.2.1 hu.2.2] at hpos
      exact lt_irrefl _ hpos
    · intro hnu
      by_contra hle
      have hQx : Q x = 0 := le_antisymm (not_lt.1 hle) (hQc' x hx)
      obtain ⟨a, b, hb, rfl⟩ := hmem _ hx
      have hQa : Q (a : K) = 0 := by
        rw [AddValuation.map_div, hbP b hb, sub_zero] at hQx; exact hQx
      have ha : a ∉ P := by
        intro h; change 0 < Q (a : K) at h; rw [hQa] at h; exact lt_irrefl _ h
      have ha0 : (a : K) ≠ 0 := by
        intro h; rw [h, AddValuation.map_zero] at hQa; exact WithTop.top_ne_zero hQa
      have hb0 : (b : K) ≠ 0 := by
        intro h; apply hb; rw [show b = 0 from Subtype.ext h]; exact P.zero_mem
      apply hnu.2
      refine ⟨hx, div_ne_zero ha0 hb0, ?_⟩
      rw [inv_div]
      exact (mem_localizationAt_iff_exists_div hP _).2 ⟨b, a, ha, rfl⟩
  refine ⟨c', ⟨R₁, hR₁, j, ?_, hj0, B, rfl, ⟨P, hP, rfl⟩, hdom⟩, hdom, hval, i, hj0, hmin, ?_⟩
  · rw [hJ]; exact Submodule.subset_span ⟨i, rfl⟩
  · intro i'
    have hfi : f i' ∈ J R₁ := by rw [hJ]; exact Submodule.subset_span ⟨i', rfl⟩
    exact hBc' (hB0B (Algebra.subset_adjoin (Or.inr ⟨f i', hfi, rfl⟩)))

theorem valuationDominates_localizationAt_posValueIdeal (B : Subalgebra k K) (Q : AddValuation K (WithTop ℤ)) (hB : ∀ x ∈ B, 0 ≤ Q x) :
    ValuationDominates Q ((localizationAt B (posValueIdeal B Q hB) : Subalgebra k K) : Set K) := by
  set P := posValueIdeal B Q hB with hPdef
  have hP : P.IsPrime := posValueIdeal_isPrime B Q hB
  set c' := localizationAt B P with hc'def
  have hmem : ∀ x ∈ c', ∃ a b : B, b ∉ P ∧ x = (a : K) / (b : K) := fun x hx => (mem_localizationAt_iff_exists_div hP x).1 hx
  have hbP : ∀ b : B, b ∉ P → Q (b : K) = 0 := by
    intro b hb
    exact le_antisymm (not_lt.1 hb) (hB b b.2)
  have hQc' : ∀ x ∈ c', 0 ≤ Q x := by
    intro x hx
    obtain ⟨a, b, hb, rfl⟩ := hmem x hx
    rw [AddValuation.map_div, hbP b hb, sub_zero]; exact hB a a.2
  have hunit : ∀ x ∈ c', x ≠ 0 → x⁻¹ ∈ c' → Q x = 0 := by
    intro x hx hx0 hxi
    exact le_antisymm (valuation_nonpos_of_inv_nonneg (hQc' _ hxi) hx0) (hQc' x hx)
  intro x hx
  refine ⟨hQc' x hx, ?_⟩
  rw [isNonunitIn_iff_mem_nonUnits hx]
  constructor
  · intro hpos
    refine ⟨hx, fun hu => ?_⟩
    rw [hunit x hu.1 hu.2.1 hu.2.2] at hpos
    exact lt_irrefl _ hpos
  · intro hnu
    by_contra hle
    have hQx : Q x = 0 := le_antisymm (not_lt.1 hle) (hQc' x hx)
    obtain ⟨a, b, hb, rfl⟩ := hmem _ hx
    have hQa : Q (a : K) = 0 := by
      rw [AddValuation.map_div, hbP b hb, sub_zero] at hQx; exact hQx
    have ha : a ∉ P := by
      intro h; change 0 < Q (a : K) at h; rw [hQa] at h; exact lt_irrefl _ h
    have ha0 : (a : K) ≠ 0 := by
      intro h; rw [h, AddValuation.map_zero] at hQa; exact WithTop.top_ne_zero hQa
    have hb0 : (b : K) ≠ 0 := by
      intro h; apply hb; rw [show b = 0 from Subtype.ext h]; exact P.zero_mem
    apply hnu.2
    refine ⟨hx, div_ne_zero ha0 hb0, ?_⟩
    rw [inv_div]
    exact (mem_localizationAt_iff_exists_div hP _).2 ⟨b, a, ha, rfl⟩

end

end Foliation.Curves.GlobalStep
