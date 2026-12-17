import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrumAxioms
import Desingularization.SemistableReduction.Patching.NormalizedBlowupIntegrallyClosed
namespace Desingularization.SemistableReduction.BirationalAlgebra.Localizations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_coe_iff_isUnit {R : Subalgebra k K} (x : R) : Desingularization.LogRegularModels.IsUnitIn R (x : K) ↔ IsUnit x := by
  constructor
  · intro h
    exact IsUnit.of_mul_eq_one ⟨_, h.2.2⟩ (Subtype.ext (mul_inv_cancel₀ h.2.1))
  · rintro ⟨u, rfl⟩
    have e : ((u : R) : K) * ((u⁻¹ : Rˣ) : R) = 1 := by
      rw [← Subalgebra.coe_mul, Units.mul_inv]; rfl
    have hne : ((u : R) : K) ≠ 0 := left_ne_zero_of_mul_eq_one e
    refine ⟨(u : R).2, hne, ?_⟩
    rw [← eq_inv_of_mul_eq_one_right e]; exact ((u⁻¹ : Rˣ) : R).2

theorem IsUnitIn.mono {R S : Subalgebra k K} (hRS : R ≤ S) {x : K} (h : Desingularization.LogRegularModels.IsUnitIn R x) : Desingularization.LogRegularModels.IsUnitIn S x :=
  ⟨hRS h.1, h.2.1, hRS h.2.2⟩
theorem IsUnitIn.mul {R : Subalgebra k K} {x y : K} (hx : Desingularization.LogRegularModels.IsUnitIn R x) (hy : Desingularization.LogRegularModels.IsUnitIn R y) : Desingularization.LogRegularModels.IsUnitIn R (x * y) :=
  ⟨mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact mul_mem hx.2.2 hy.2.2⟩
theorem IsUnitIn.inv {R : Subalgebra k K} {x : K} (h : Desingularization.LogRegularModels.IsUnitIn R x) : Desingularization.LogRegularModels.IsUnitIn R x⁻¹ :=
  ⟨h.2.2, inv_ne_zero h.2.1, by rw [inv_inv]; exact h.1⟩
@[simp] theorem isUnitIn_one (R : Subalgebra k K) : Desingularization.LogRegularModels.IsUnitIn R 1 :=
  ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩
theorem isUnitIn_top_of_ne_zero {x : K} (h : x ≠ 0) : Desingularization.LogRegularModels.IsUnitIn (⊤ : Subalgebra k K) x := ⟨trivial, h, trivial⟩
theorem IsUnitIn.of_mul_left {R : Subalgebra k K} {x y : K} (hxy : Desingularization.LogRegularModels.IsUnitIn R (x * y)) (hx : x ∈ R) (hy : y ∈ R) :
    Desingularization.LogRegularModels.IsUnitIn R x := by
  have hy0 : y ≠ 0 := right_ne_zero_of_mul hxy.2.1
  have : x⁻¹ = y * (x * y)⁻¹ := by
    field_simp [right_ne_zero_of_mul hxy.2.1, left_ne_zero_of_mul hxy.2.1]
  exact ⟨hx, left_ne_zero_of_mul hxy.2.1, by rw [this]; exact mul_mem hy hxy.2.2⟩

theorem dominates_refl (R : Subalgebra k K) : Desingularization.LogRegularModels.Dominates R R := ⟨le_rfl, fun _ h => h⟩
theorem dominates_trans {R R' R'' : Subalgebra k K} (h1 : Desingularization.LogRegularModels.Dominates R'' R') (h2 : Desingularization.LogRegularModels.Dominates R' R) :
    Desingularization.LogRegularModels.Dominates R'' R := ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem isLocalSubalgebra_iff_isLocalRing {R : Subalgebra k K} : IsLocalSubalgebra R ↔ IsLocalRing R := by
  constructor
  · intro h
    refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
    rcases h a a.2 with h | h
    · exact Or.inl ((isUnitIn_coe_iff_isUnit a).1 h)
    · exact Or.inr ((isUnitIn_coe_iff_isUnit (1 - a)).1 (by simpa using h))
  · intro h x hx
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (⟨x, hx⟩ : R) with h | h
    · exact Or.inl ((isUnitIn_coe_iff_isUnit _).2 h)
    · exact Or.inr (by simpa using (isUnitIn_coe_iff_isUnit _).2 h)

theorem isUnitIn_coe_iff {R : Subalgebra k K} (x : R) : Desingularization.LogRegularModels.IsUnitIn R (x : K) ↔ IsUnit x := isUnitIn_coe_iff_isUnit x

theorem spanIn_nonUnits_eq {R : Subalgebra k K} (hR : IsLocalSubalgebra R) : Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.nonUnits R) = Desingularization.LogRegularModels.nonUnits R := by
  have := isLocalSubalgebra_iff_isLocalRing.1 hR
  apply Set.Subset.antisymm _ (subset_span (R := R))
  intro x hx
  change x ∈ span R (Desingularization.LogRegularModels.nonUnits R) at hx
  induction hx using span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨zero_mem _, fun h => h.2.1 rfl⟩
  | add x y _ _ a b =>
    refine ⟨add_mem a.1 b.1, fun h => ?_⟩
    have h' := (isUnitIn_coe_iff_isUnit (⟨x, a.1⟩ + ⟨y, b.1⟩ : R)).1 h
    rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add h' with h'' | h''
    · exact a.2 ((isUnitIn_coe_iff_isUnit _).2 h'')
    · exact b.2 ((isUnitIn_coe_iff_isUnit _).2 h'')
  | smul r x _ a =>
    refine ⟨mul_mem r.2 a.1, fun h => a.2 ?_⟩
    have h' := (isUnitIn_coe_iff_isUnit (r * ⟨x, a.1⟩ : R)).1 h
    exact (isUnitIn_coe_iff_isUnit _).2 (isUnit_of_mul_isUnit_right h')

theorem mem_iff_not_isUnitIn_localizationAt {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) (a : A) :
    a ∈ p ↔ ¬ Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A p) (a : K) := by
  constructor
  · intro ha hu
    obtain ⟨c, d, hd, e⟩ := (mem_localizationAt_iff hp).1 hu.2.2
    apply hd
    have hd0 := coe_ne_zero_of_not_mem hd
    have : (d : K) = a * c := by
      rw [eq_div_iff hd0] at e
      rw [← e, ← mul_assoc, mul_inv_cancel₀ hu.2.1, one_mul]
    rw [show d = a * c from Subtype.ext (by rw [this]; rfl)]
    exact p.mul_mem_right _ ha
  · intro h; by_contra ha; exact h (isUnitIn_localizationAt ha)

theorem isUnitIn_div_localizationAt {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) {a b : A} (ha : a ∉ p) (hb : b ∉ p) :
    Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A p) ((a : K) / b) :=
  ⟨(mem_localizationAt_iff hp).2 ⟨a, b, hb, rfl⟩, div_ne_zero (coe_ne_zero_of_not_mem ha) (coe_ne_zero_of_not_mem hb),
    (mem_localizationAt_iff hp).2 ⟨b, a, ha, by rw [inv_div]⟩⟩

theorem isLocalSubalgebra_localizationAt {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) : IsLocalSubalgebra (Desingularization.LogRegularModels.localizationAt A p) := by
  intro x hx
  obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff hp).1 hx
  by_cases ha : a ∈ p
  · right
    have hba : b - a ∉ p := fun h => hb (by simpa using p.add_mem h ha)
    have := isUnitIn_div_localizationAt hp hba hb
    rwa [show (((b - a : A) : K) / b) = 1 - (a : K) / b by
      push_cast; rw [sub_div, div_self (coe_ne_zero_of_not_mem hb)]] at this
  · exact Or.inl (isUnitIn_div_localizationAt hp ha hb)

theorem isLocalizationOf_localizationAt {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) : IsLocalizationOf A (Desingularization.LogRegularModels.localizationAt A p) :=
  ⟨le_localizationAt A p, fun x hx => by
    obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff hp).1 hx
    exact ⟨a, a.2, b, b.2, isUnitIn_localizationAt hb, rfl⟩⟩

noncomputable def comapMaximalIdeal {A R : Subalgebra k K} (h : A ≤ R) (hR : IsLocalSubalgebra R) : Ideal A :=
  letI := isLocalSubalgebra_iff_isLocalRing.1 hR
  Ideal.comap (Subalgebra.inclusion h) (IsLocalRing.maximalIdeal R)

theorem mem_comapMaximalIdeal_iff {A R : Subalgebra k K} (h : A ≤ R) (hR : IsLocalSubalgebra R) (a : A) :
    a ∈ comapMaximalIdeal h hR ↔ ¬ Desingularization.LogRegularModels.IsUnitIn R (a : K) := by
  have := isLocalSubalgebra_iff_isLocalRing.1 hR
  show Subalgebra.inclusion h a ∈ IsLocalRing.maximalIdeal R ↔ _
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← isUnitIn_coe_iff_isUnit]
  rfl

theorem isPrime_comapMaximalIdeal {A R : Subalgebra k K} (h : A ≤ R) (hR : IsLocalSubalgebra R) : (comapMaximalIdeal h hR).IsPrime := by
  have := isLocalSubalgebra_iff_isLocalRing.1 hR
  show (Ideal.comap (Subalgebra.inclusion h) (IsLocalRing.maximalIdeal R)).IsPrime
  infer_instance

theorem eq_localizationAt_comapMaximalIdeal {A R : Subalgebra k K} (hR : IsLocalSubalgebra R) (hA : IsLocalizationOf A R) :
    R = Desingularization.LogRegularModels.localizationAt A (comapMaximalIdeal hA.1 hR) := by
  ext x
  rw [mem_localizationAt_iff (isPrime_comapMaximalIdeal hA.1 hR)]
  constructor
  · intro hx
    obtain ⟨a, ha, b, hb, hu, rfl⟩ := hA.2 x hx
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, fun h' => (mem_comapMaximalIdeal_iff hA.1 hR _).1 h' hu, rfl⟩
  · rintro ⟨a, b, hb, rfl⟩
    have hu : Desingularization.LogRegularModels.IsUnitIn R (b : K) := by by_contra h'; exact hb ((mem_comapMaximalIdeal_iff hA.1 hR _).2 h')
    rw [div_eq_mul_inv]; exact mul_mem (hA.1 a.2) hu.2.2

theorem mem_spec_iff {A R : Subalgebra k K} : R ∈ Desingularization.LogRegularModels.spec A ↔ IsLocalSubalgebra R ∧ IsLocalizationOf A R := by
  constructor
  · rintro ⟨p, hp, rfl⟩; exact ⟨isLocalSubalgebra_localizationAt hp, isLocalizationOf_localizationAt hp⟩
  · rintro ⟨hR, hA⟩; exact ⟨_, isPrime_comapMaximalIdeal hA.1 hR, eq_localizationAt_comapMaximalIdeal hR hA⟩

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ Desingularization.LogRegularModels.spec A) : A ≤ R := (mem_spec_iff.1 h).2.1

theorem isLocalizationAtPrime_localizationAt {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) (h : A ≤ Desingularization.LogRegularModels.localizationAt A p) :
    @IsLocalization.AtPrime A _ (Desingularization.LogRegularModels.localizationAt A p) _ (Subalgebra.inclusion h).toRingHom.toAlgebra p hp := by
  let _ : Algebra A (Desingularization.LogRegularModels.localizationAt A p) := (Subalgebra.inclusion h).toRingHom.toAlgebra
  refine ⟨⟨fun y => ?_, fun z => ?_, fun {a b} e => ⟨1, ?_⟩⟩⟩
  · have u := isUnitIn_localizationAt y.2
    exact IsUnit.of_mul_eq_one ⟨_, u.2.2⟩ (Subtype.ext (mul_inv_cancel₀ u.2.1))
  · obtain ⟨a, b, hb, e⟩ := (mem_localizationAt_iff hp).1 z.2
    refine ⟨(a, ⟨b, hb⟩), Subtype.ext ?_⟩
    show (z : K) * b = a
    rw [e, div_mul_cancel₀ _ (coe_ne_zero_of_not_mem hb)]
  · rw [show a = b from Subtype.ext (congrArg Subtype.val e :)]

theorem exists_isLocalizationAtPrime_of_mem_spec {A R : Subalgebra k K} (h : A ≤ R) (hR : R ∈ Desingularization.LogRegularModels.spec A) :
    ∃ (p : Ideal A) (_ : p.IsPrime), (∀ a : A, a ∈ p ↔ ¬ Desingularization.LogRegularModels.IsUnitIn R a) ∧ R = Desingularization.LogRegularModels.localizationAt A p ∧
      @IsLocalization.AtPrime A _ R _ (Subalgebra.inclusion h).toRingHom.toAlgebra p _ := by
  obtain ⟨p, hp, rfl⟩ := hR
  exact ⟨p, hp, mem_iff_not_isUnitIn_localizationAt hp, rfl, isLocalizationAtPrime_localizationAt hp h⟩

theorem eq_of_mem_spec_of_isUnitIn_iff {A R R' : Subalgebra k K} (hR : R ∈ Desingularization.LogRegularModels.spec A) (hR' : R' ∈ Desingularization.LogRegularModels.spec A)
    (h : ∀ a : A, Desingularization.LogRegularModels.IsUnitIn R (a : K) ↔ Desingularization.LogRegularModels.IsUnitIn R' (a : K)) : R = R' := by
  obtain ⟨p, hp, rfl⟩ := hR
  obtain ⟨q, hq, rfl⟩ := hR'
  have : p = q := Ideal.ext fun a => by rw [mem_iff_not_isUnitIn_localizationAt hp, mem_iff_not_isUnitIn_localizationAt hq, h]
  subst this; rfl

theorem existsUnique_mem_spec_dominates {A S : Subalgebra k K} (hS : IsLocalSubalgebra S) (hAS : A ≤ S) :
    ∃! R, R ∈ Desingularization.LogRegularModels.spec A ∧ Desingularization.LogRegularModels.Dominates S R := by
  have hp := isPrime_comapMaximalIdeal hAS hS
  have key : ∀ a : A, Desingularization.LogRegularModels.IsUnitIn S (a : K) ↔ Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A (comapMaximalIdeal hAS hS)) (a : K) := fun a => by
    rw [← not_iff_not, ← mem_comapMaximalIdeal_iff hAS hS, mem_iff_not_isUnitIn_localizationAt hp]
  refine ⟨Desingularization.LogRegularModels.localizationAt A (comapMaximalIdeal hAS hS), ⟨⟨_, hp, rfl⟩, ?_, ?_⟩, ?_⟩
  · rw [Desingularization.LogRegularModels.localizationAt, Algebra.adjoin_le_iff]
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact hAS hx
    · exact ((key b).2 (isUnitIn_localizationAt hb)).2.2
  · rintro x ⟨hx, hnu⟩
    obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff hp).1 hx
    have hbS : Desingularization.LogRegularModels.IsUnitIn S (b : K) := (key b).2 (isUnitIn_localizationAt hb)
    have hxS : (a : K) / b ∈ S := by rw [div_eq_mul_inv]; exact mul_mem (hAS a.2) hbS.2.2
    refine ⟨hxS, fun hu => hnu ?_⟩
    have haS : Desingularization.LogRegularModels.IsUnitIn S (a : K) := by
      have := IsUnitIn.mul hu hbS; rwa [div_mul_cancel₀ _ (coe_ne_zero_of_not_mem hb)] at this
    have ha : a ∉ comapMaximalIdeal hAS hS := fun h => (mem_comapMaximalIdeal_iff hAS hS a).1 h haS
    exact isUnitIn_div_localizationAt hp ha hb
  · rintro R' ⟨hR', hd⟩
    refine eq_of_mem_spec_of_isUnitIn_iff hR' ⟨_, hp, rfl⟩ fun a => ?_
    rw [← key]
    have ha : (a : K) ∈ R' := le_of_mem_spec hR' a.2
    exact ⟨fun h => IsUnitIn.mono hd.1 h, fun h => by by_contra h'; exact (hd.2 ⟨ha, h'⟩).2 h⟩

theorem mem_spec_self {R : Subalgebra k K} (hR : IsLocalSubalgebra R) : R ∈ Desingularization.LogRegularModels.spec R :=
  mem_spec_iff.2 ⟨hR, le_rfl, fun x hx => ⟨x, hx, 1, one_mem _, isUnitIn_one R, by rw [div_one]⟩⟩

theorem mem_spec_trans {A R R' : Subalgebra k K} (h1 : R ∈ Desingularization.LogRegularModels.spec A) (h2 : R' ∈ Desingularization.LogRegularModels.spec R) : R' ∈ Desingularization.LogRegularModels.spec A := by
  obtain ⟨-, hAR, hA⟩ := mem_spec_iff.1 h1
  obtain ⟨hR', hRR', hR⟩ := mem_spec_iff.1 h2
  refine mem_spec_iff.2 ⟨hR', hAR.trans hRR', fun x hx => ?_⟩
  obtain ⟨c, hc, d, hd, hdu, rfl⟩ := hR x hx
  obtain ⟨a1, ha1, b1, hb1, hu1, rfl⟩ := hA c hc
  obtain ⟨a2, ha2, b2, hb2, hu2, rfl⟩ := hA d hd
  refine ⟨a1 * b2, mul_mem ha1 hb2, b1 * a2, mul_mem hb1 ha2, ?_, div_div_div_eq _ _ _ _⟩
  refine IsUnitIn.mul (IsUnitIn.mono hRR' hu1) ?_
  have := IsUnitIn.mul hdu (IsUnitIn.mono hRR' hu2)
  rwa [div_mul_cancel₀ _ hu2.2.1] at this

theorem mem_spec_of_le_of_le {A B R : Subalgebra k K} (hR : R ∈ Desingularization.LogRegularModels.spec A) (hAB : A ≤ B) (hBR : B ≤ R) : R ∈ Desingularization.LogRegularModels.spec B := by
  obtain ⟨hL, -, hA⟩ := mem_spec_iff.1 hR
  refine mem_spec_iff.2 ⟨hL, hBR, fun x hx => ?_⟩
  obtain ⟨a, ha, b, hb, hu, rfl⟩ := hA x hx
  exact ⟨a, hAB ha, b, hAB hb, hu, rfl⟩

theorem top_mem_spec {A : Subalgebra k K} (hA : SpansFractionField A) : (⊤ : Subalgebra k K) ∈ Desingularization.LogRegularModels.spec A := by
  refine mem_spec_iff.2 ⟨fun x _ => ?_, le_top, fun x _ => ?_⟩
  · by_cases h : x = 0
    · right; rw [h, sub_zero]; exact isUnitIn_one _
    · exact Or.inl (isUnitIn_top_of_ne_zero h)
  · obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA x
    exact ⟨a, ha, b, hb, isUnitIn_top_of_ne_zero hb0, rfl⟩

theorem mul_mem_span {A : Subalgebra k K} {S : Set K} {a y : K} (ha : a ∈ A) (hy : y ∈ span A S) :
    a * y ∈ span A S := Submodule.smul_mem _ (⟨a, ha⟩ : A) hy

theorem mem_span_of_le {A R : Subalgebra k K} (h : A ≤ R) {S : Set K} {y : K} (hy : y ∈ span A S) :
    y ∈ span R S := by
  induction hy using span_induction with
  | mem x hx => exact subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ a b => exact add_mem a b
  | smul r x _ a => exact mul_mem_span (h r.2) a

theorem mem_span_iff_exists_isUnitIn_mul {A R : Subalgebra k K} {S : Set K} {x : K} (hA : IsLocalizationOf A R) :
    x ∈ span R S ↔ ∃ b ∈ A, Desingularization.LogRegularModels.IsUnitIn R b ∧ b * x ∈ span A S := by
  constructor
  · intro hx
    induction hx using span_induction with
    | mem x hx => exact ⟨1, one_mem _, isUnitIn_one R, by rw [one_mul]; exact subset_span hx⟩
    | zero => exact ⟨1, one_mem _, isUnitIn_one R, by rw [mul_zero]; exact zero_mem _⟩
    | add x y _ _ a b =>
      obtain ⟨b1, hb1, u1, m1⟩ := a
      obtain ⟨b2, hb2, u2, m2⟩ := b
      refine ⟨b1 * b2, mul_mem hb1 hb2, IsUnitIn.mul u1 u2, ?_⟩
      rw [show b1 * b2 * (x + y) = b2 * (b1 * x) + b1 * (b2 * y) by ring]
      exact add_mem (mul_mem_span hb2 m1) (mul_mem_span hb1 m2)
    | smul r x _ a =>
      obtain ⟨b, hb, u, m⟩ := a
      obtain ⟨a', ha', c, hc, uc, e⟩ := hA.2 r r.2
      refine ⟨c * b, mul_mem hc hb, IsUnitIn.mul uc u, ?_⟩
      have hc0 := uc.2.1
      rw [show r • x = (r : K) * x from rfl, e,
        show c * b * (a' / c * x) = a' * (b * x) by field_simp]
      exact mul_mem_span ha' m
  · rintro ⟨b, hb, u, m⟩
    have := mul_mem_span u.2.2 (mem_span_of_le hA.1 m)
    rwa [← mul_assoc, inv_mul_cancel₀ u.2.1, one_mul] at this

theorem mem_spanIn_iff_exists_isUnitIn_mul {A R : Subalgebra k K} {S : Set K} {x : K} (hA : IsLocalizationOf A R) :
    (x ∈ Desingularization.LogRegularModels.spanIn R S ↔ ∃ b ∈ A, Desingularization.LogRegularModels.IsUnitIn R b ∧ b * x ∈ Desingularization.LogRegularModels.spanIn A S) := mem_span_iff_exists_isUnitIn_mul hA

theorem mem_spanIn_iff_forall_mem_spec {A : Subalgebra k K} {S : Set K} {x : K} :
    x ∈ Desingularization.LogRegularModels.spanIn A S ↔ ∀ R ∈ Desingularization.LogRegularModels.spec A, x ∈ Desingularization.LogRegularModels.spanIn R S := by
  constructor
  · intro hx R hR; exact mem_span_of_le (le_of_mem_spec hR) hx
  · intro h
    let I : Ideal A :=
      { carrier := {a | (a : K) * x ∈ span A S}
        add_mem' := fun {a b} ha hb => by
          simp only [Set.mem_ofPred_eq, Subalgebra.coe_add, add_mul]; exact add_mem ha hb
        zero_mem' := by simp
        smul_mem' := fun c {a} ha => by
          simp only [smul_eq_mul, Set.mem_ofPred_eq, Subalgebra.coe_mul, mul_assoc]
          exact mul_mem_span c.2 ha }
    by_cases hI : I = ⊤
    · have h1 : (1 : A) ∈ I := hI ▸ Submodule.mem_top
      change ((1 : A) : K) * x ∈ span A S at h1
      rwa [OneMemClass.coe_one, one_mul] at h1
    · obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hI
      have hR : Desingularization.LogRegularModels.localizationAt A M ∈ Desingularization.LogRegularModels.spec A := ⟨M, hM.isPrime, rfl⟩
      obtain ⟨b, hb, u, m⟩ := (mem_span_iff_exists_isUnitIn_mul (isLocalizationOf_localizationAt hM.isPrime)).1 (h _ hR)
      exact absurd u <| (mem_iff_not_isUnitIn_localizationAt hM.isPrime ⟨b, hb⟩).1 (hIM (show (⟨b, hb⟩ : A) ∈ I from m))

theorem mem_iff_forall_mem_spec {A : Subalgebra k K} {x : K} : x ∈ A ↔ ∀ R ∈ Desingularization.LogRegularModels.spec A, x ∈ R := by
  have := mem_spanIn_iff_forall_mem_spec (A := A) (S := {1}) (x := x)
  simp only [spanIn_singleton_one, SetLike.mem_coe] at this
  exact this

theorem isFractionRing_of_spansFractionField {A : Subalgebra k K} (h : SpansFractionField A) : IsFractionRing A K :=
  IsFractionRing.of_field (R := A) (K := K) fun z => by
    obtain ⟨a, ha, b, hb, -, rfl⟩ := h z
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩

theorem isIntegrallyClosed_of_isNormal {A : Subalgebra k K} (hF : IsFractionRing A K) (hN : IsNormal A) :
    IsIntegrallyClosed A :=
  (isIntegrallyClosed_iff K).2 fun {x} hx => ⟨⟨x, hN x hx⟩, rfl⟩

theorem isNoetherian_isNormal_finiteType_of_isChart {A : Subalgebra k K} (h : Desingularization.LogRegularModels.IsAffineChart A) :
    IsNoetherianRing A ∧ IsFractionRing A K ∧ IsIntegrallyClosed A ∧ Algebra.FiniteType k A := by
  obtain ⟨hfg, hfr, hn⟩ := h
  have ft : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hfg
  exact ⟨Algebra.FiniteType.isNoetherianRing k A, isFractionRing_of_spansFractionField hfr, isIntegrallyClosed_of_isNormal (isFractionRing_of_spansFractionField hfr) hn, ft⟩

theorem isLocal_isNormal_essFiniteType_of_isPoint {R : Subalgebra k K} (h : IsPoint R) : IsLocalSubalgebra R ∧ IsNormal R ∧ SpansFractionField R ∧
    IsNoetherianRing R ∧ IsFractionRing R K ∧ IsIntegrallyClosed R ∧ Algebra.EssFiniteType k R := by
  obtain ⟨A, hA, p, hp, rfl⟩ := h
  obtain ⟨hN, -, -, hT⟩ := isNoetherian_isNormal_finiteType_of_isChart hA
  have hfrac : SpansFractionField (Desingularization.LogRegularModels.localizationAt A p) := fun x => by
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA.2.1 x
    exact ⟨a, le_localizationAt A p ha, b, le_localizationAt A p hb, hb0, rfl⟩
  have hnorm : IsNormal (Desingularization.LogRegularModels.localizationAt A p) := mem_localizationAt_of_isIntegral hp hA.2.2
  let _ : Algebra A (Desingularization.LogRegularModels.localizationAt A p) := (Subalgebra.inclusion (le_localizationAt A p)).toRingHom.toAlgebra
  have hL : IsLocalization p.primeCompl (Desingularization.LogRegularModels.localizationAt A p) := isLocalizationAtPrime_localizationAt hp (le_localizationAt A p)
  have : IsScalarTower k A (Desingularization.LogRegularModels.localizationAt A p) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.EssFiniteType A (Desingularization.LogRegularModels.localizationAt A p) :=
    Algebra.EssFiniteType.of_isLocalization _ p.primeCompl
  exact ⟨isLocalSubalgebra_localizationAt hp, hnorm, hfrac, IsLocalization.isNoetherianRing p.primeCompl _ hN,
    isFractionRing_of_spansFractionField hfrac, isIntegrallyClosed_of_isNormal (isFractionRing_of_spansFractionField hfrac) hnorm, Algebra.EssFiniteType.comp k A _⟩

end Desingularization.SemistableReduction.BirationalAlgebra.Localizations
