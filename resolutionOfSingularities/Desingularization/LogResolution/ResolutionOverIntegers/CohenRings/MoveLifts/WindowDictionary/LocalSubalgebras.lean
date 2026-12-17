import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Submodule
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

def IsLocalSubalgebra (R : Subalgebra k K) : Prop := ∀ x ∈ R, IsUnitIn R x ∨ IsUnitIn R (1 - x)

theorem coe_ne_zero_of_notMem {A : Subalgebra k K} {p : Ideal A} {b : A} (hb : b ∉ p) : (b : K) ≠ 0 :=
  fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact zero_mem _)

theorem le_localizationAt (A : Subalgebra k K) (p : Ideal A) : A ≤ localizationAt A p :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem mem_localizationAt_iff {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) {x : K} :
    x ∈ localizationAt A p ↔ ∃ a b : A, b ∉ p ∧ x = a / b := by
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
        push_cast; rw [div_add_div _ _ (coe_ne_zero_of_notMem hs) (coe_ne_zero_of_notMem ht)]⟩
    | mul x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a
      obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by push_cast; rw [div_mul_div_comm]⟩
  · rintro ⟨a, b, hb, rfl⟩
    rw [div_eq_mul_inv]
    exact mul_mem (le_localizationAt A p a.2) (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩))

theorem isUnitIn_localizationAt {A : Subalgebra k K} {p : Ideal A} {b : A} (hb : b ∉ p) : IsUnitIn (localizationAt A p) (b : K) :=
  ⟨le_localizationAt _ p b.2, coe_ne_zero_of_notMem hb, Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)⟩

theorem isUnitIn_localizationAt_div {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) {a b : A} (ha : a ∉ p) (hb : b ∉ p) :
    IsUnitIn (localizationAt A p) ((a : K) / b) :=
  ⟨(mem_localizationAt_iff hp).2 ⟨a, b, hb, rfl⟩, div_ne_zero (coe_ne_zero_of_notMem ha) (coe_ne_zero_of_notMem hb),
    (mem_localizationAt_iff hp).2 ⟨b, a, ha, by rw [inv_div]⟩⟩

theorem isLocalSubalgebra_localizationAt {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) : IsLocalSubalgebra (localizationAt A p) := by
  intro x hx
  obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff hp).1 hx
  by_cases ha : a ∈ p
  · right
    have hba : b - a ∉ p := fun h => hb (by simpa using p.add_mem h ha)
    have := isUnitIn_localizationAt_div hp hba hb
    rwa [show (((b - a : A) : K) / b) = 1 - (a : K) / b by
      push_cast; rw [sub_div, div_self (coe_ne_zero_of_notMem hb)]] at this
  · exact Or.inl (isUnitIn_localizationAt_div hp ha hb)

theorem isUnitIn_iff_isUnit {R : Subalgebra k K} (x : R) : IsUnitIn R (x : K) ↔ IsUnit x := by
  constructor
  · intro h
    exact IsUnit.of_mul_eq_one ⟨_, h.2.2⟩ (Subtype.ext (mul_inv_cancel₀ h.2.1))
  · rintro ⟨u, rfl⟩
    have e : ((u : R) : K) * ((u⁻¹ : Rˣ) : R) = 1 := by
      rw [← Subalgebra.coe_mul, Units.mul_inv]; rfl
    have hne : ((u : R) : K) ≠ 0 := left_ne_zero_of_mul_eq_one e
    refine ⟨(u : R).2, hne, ?_⟩
    rw [← eq_inv_of_mul_eq_one_right e]; exact ((u⁻¹ : Rˣ) : R).2

theorem isLocalRing_of_isLocalSubalgebra {R : Subalgebra k K} (h : IsLocalSubalgebra R) : IsLocalRing R :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => by
    rcases h a a.2 with h | h
    · exact Or.inl ((isUnitIn_iff_isUnit a).1 h)
    · exact Or.inr ((isUnitIn_iff_isUnit (1 - a)).1 (by push_cast; exact h))

theorem spanIn_nonUnitsIn_eq {R : Subalgebra k K} (hR : IsLocalSubalgebra R) : spanIn R (nonUnitsIn R) = nonUnitsIn R := by
  have := isLocalRing_of_isLocalSubalgebra hR
  apply Set.Subset.antisymm _ (subset_span (R := R))
  intro x hx
  change x ∈ span R (nonUnitsIn R) at hx
  induction hx using span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨zero_mem _, fun h => h.2.1 rfl⟩
  | add x y _ _ a b =>
    refine ⟨add_mem a.1 b.1, fun h => ?_⟩
    have h' := (isUnitIn_iff_isUnit (⟨x, a.1⟩ + ⟨y, b.1⟩ : R)).1 h
    rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add h' with h'' | h''
    · exact a.2 ((isUnitIn_iff_isUnit _).2 h'')
    · exact b.2 ((isUnitIn_iff_isUnit _).2 h'')
  | smul r x _ a =>
    refine ⟨mul_mem r.2 a.1, fun h => a.2 ?_⟩
    have h' := (isUnitIn_iff_isUnit (r * ⟨x, a.1⟩ : R)).1 h
    exact (isUnitIn_iff_isUnit _).2 (isUnit_of_mul_isUnit_right h')

theorem inv_mem_of_isUnit {S : Subring K} {a : S} (h : IsUnit a) : (a : K)⁻¹ ∈ S := by
  obtain ⟨u, rfl⟩ := h
  have e : ((u : S) : K) * ((u⁻¹ : Sˣ) : S) = 1 := by
    exact_mod_cast congrArg Subtype.val u.mul_inv
  rw [inv_eq_of_mul_eq_one_right e]; exact ((u⁻¹ : Sˣ) : S).2

theorem exists_valuation_dominates {R : Subalgebra k K} (hR : IsLocalSubalgebra R) :
    ∃ O : Subalgebra k K, (∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) ∧ Dominates O R := by
  have := isLocalRing_of_isLocalSubalgebra hR
  let L : LocalSubring K := ⟨R.toSubring⟩
  obtain ⟨B, hle, hlB⟩ := L.exists_le_valuationSubring
  let O : Subalgebra k K := { B.toSubring with algebraMap_mem' := fun r => hle (R.algebraMap_mem r) }
  refine ⟨O, fun x => B.mem_or_inv_mem x, ⟨fun x hx => hle hx, ?_⟩⟩
  rintro x ⟨hxR, hxu⟩
  refine ⟨hle hxR, fun hu => hxu ?_⟩
  have hunit : IsUnit (Subring.inclusion hle ⟨x, hxR⟩) :=
    IsUnit.of_mul_eq_one (⟨x⁻¹, hu.2.2⟩ : B.toSubring) (Subtype.ext (mul_inv_cancel₀ hu.2.1))
  exact ⟨hxR, hu.2.1, inv_mem_of_isUnit (hlB.map_nonunit _ hunit)⟩

theorem mem_localizationAt_of_isIntegral {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime)
    (hA : ∀ x : K, IsIntegral A x → x ∈ A)
    (x : K) (hx : IsIntegral (localizationAt A p) x) : x ∈ localizationAt A p := by
  let _ : Algebra A (localizationAt A p) := (Subalgebra.inclusion (le_localizationAt A p)).toRingHom.toAlgebra
  have : IsScalarTower A (localizationAt A p) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsLocalization p.primeCompl (localizationAt A p) := by
    refine ⟨⟨fun y => ?_, fun z => ?_, fun {a b} h => ⟨1, ?_⟩⟩⟩
    · have u := isUnitIn_localizationAt y.2
      exact IsUnit.of_mul_eq_one ⟨_, u.2.2⟩ (Subtype.ext (mul_inv_cancel₀ u.2.1))
    · obtain ⟨a, b, hb, e⟩ := (mem_localizationAt_iff hp).1 z.2
      refine ⟨(a, ⟨b, hb⟩), Subtype.ext ?_⟩
      show (z : K) * b = a
      rw [e, div_mul_cancel₀ _ (coe_ne_zero_of_notMem hb)]
    · rw [show a = b from Subtype.ext (congrArg Subtype.val h :)]
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization p.primeCompl x hx
  refine (mem_localizationAt_iff hp).2 ⟨⟨_, hA _ hm⟩, m, m.2, ?_⟩
  show x = ((m : A) : K) * x / _
  rw [mul_div_cancel_left₀ _ (coe_ne_zero_of_notMem m.2)]

theorem spanIn_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : spanIn R S ⊆ R := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact h hy
  | zero => exact R.zero_mem
  | add _ _ _ _ h1 h2 => exact R.add_mem h1 h2
  | smul a y _ h1 =>
    simp only [Subalgebra.smul_def, smul_eq_mul]; exact R.mul_mem a.2 h1

theorem isOpenSubspace_self_of_isNormalVariety {W : PointSpace k K} (hW : IsNormalVariety W) : IsOpenSubspace W W := by
  refine ⟨subset_rfl, fun R hR => ?_⟩
  obtain ⟨⟨s, -, -, hc, e⟩, -⟩ := hW
  have hR' := hR
  rw [e] at hR'
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR'
  exact ⟨A, hc A hA, hRA, fun x hx => by rw [e]; exact Set.mem_iUnion₂.2 ⟨A, hA, hx⟩⟩

theorem isOpenSubspace_self_of_isOpenSubspace {V W : PointSpace k K} (h : IsOpenSubspace V W) : IsOpenSubspace V V := ⟨subset_rfl, h.2⟩

theorem exists_finite_spanIn_eq {W : PointSpace k K} (hW : IsOpenSubspace W W) {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J) {R} (hR : R ∈ W) :
    ∃ T : Set K, T.Finite ∧ T ⊆ R ∧ (∃ f ∈ T, f ≠ 0) ∧ J R = spanIn R T := by
  obtain ⟨A, a, b, c⟩ := hW.2 R hR
  obtain ⟨T, t1, t2, t3, t4⟩ := hJ A a c
  refine ⟨T, t1, t2.trans ?_, t3, t4 R b⟩
  obtain ⟨p, -, rfl⟩ := b
  exact le_localizationAt A p

theorem apply_subset_of_isCoherentIdeal {W : PointSpace k K} (hW : IsOpenSubspace W W) {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J) {R} (hR : R ∈ W) :
    J R ⊆ R := by
  obtain ⟨T, -, a, -, e⟩ := exists_finite_spanIn_eq hW hJ hR
  rw [e]; exact spanIn_subset a

theorem spanIn_eq_self_of_isCoherentIdeal {W : PointSpace k K} (hW : IsOpenSubspace W W) {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J) {R} (hR : R ∈ W) :
    spanIn R (J R) = J R := by
  obtain ⟨T, -, a, -, e⟩ := exists_finite_spanIn_eq hW hJ hR
  rw [e]; unfold spanIn; rw [span_span]

theorem one_mem_of_one_mem_radicalIn {R : Subalgebra k K} {I : Set K} (hs : spanIn R I = I) (h : (1 : K) ∈ radicalIn R I) :
    (1 : K) ∈ I := by
  obtain ⟨-, n, hn⟩ := h
  rw [one_pow, hs] at hn; exact hn

theorem one_mem_of_isUnitIn_mem {R : Subalgebra k K} {I : Set K} (hs : spanIn R I = I) {f : K} (hf : f ∈ I)
    (u : IsUnitIn R f) : (1 : K) ∈ I := by
  rw [← hs]
  have := smul_mem (span R I) (⟨f⁻¹, u.2.2⟩ : R) (subset_span hf)
  have e : ((⟨f⁻¹, u.2.2⟩ : R) • f : K) = 1 := by
    show f⁻¹ * f = 1
    exact inv_mul_cancel₀ u.2.1
  rw [e] at this; exact this

theorem dominates_trans {R R' R'' : Subalgebra k K} (h1 : Dominates R'' R') (h2 : Dominates R' R) :
    Dominates R'' R := ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase
