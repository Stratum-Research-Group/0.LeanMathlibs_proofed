import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SpecLocalizationAxioms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.TrivialSeminorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isUnitIn_coe_iff_isUnit {R : Subalgebra vk.integer K} (x : R) : IsUnitIn R (x : K) ↔ IsUnit x := by
  constructor
  · intro h
    exact IsUnit.of_mul_eq_one ⟨_, h.2.2⟩ (Subtype.ext (mul_inv_cancel₀ h.2.1))
  · rintro ⟨u, rfl⟩
    have e : ((u : R) : K) * ((u⁻¹ : Rˣ) : R) = 1 := by
      rw [← Subalgebra.coe_mul, Units.mul_inv]; rfl
    have hne : ((u : R) : K) ≠ 0 := left_ne_zero_of_mul_eq_one e
    refine ⟨(u : R).2, hne, ?_⟩
    rw [← eq_inv_of_mul_eq_one_right e]; exact ((u⁻¹ : Rˣ) : R).2

theorem IsUnitIn.mono {R S : Subalgebra vk.integer K} (hRS : R ≤ S) {x : K} (h : IsUnitIn R x) : IsUnitIn S x :=
  ⟨hRS h.1, h.2.1, hRS h.2.2⟩

theorem IsUnitIn.mul {R : Subalgebra vk.integer K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  ⟨mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact mul_mem hx.2.2 hy.2.2⟩

theorem IsUnitIn.inv {R : Subalgebra vk.integer K} {x : K} (h : IsUnitIn R x) : IsUnitIn R x⁻¹ :=
  ⟨h.2.2, inv_ne_zero h.2.1, by rw [inv_inv]; exact h.1⟩

@[simp] theorem isUnitIn_one (R : Subalgebra vk.integer K) : IsUnitIn R 1 :=
  ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩

theorem isUnitIn_top_of_ne_zero {x : K} (h : x ≠ 0) : IsUnitIn (⊤ : Subalgebra vk.integer K) x := ⟨trivial, h, trivial⟩

theorem IsUnitIn.of_mul_left {R : Subalgebra vk.integer K} {x y : K} (hxy : IsUnitIn R (x * y)) (hx : x ∈ R) (hy : y ∈ R) :
    IsUnitIn R x := by
  have : x⁻¹ = y * (x * y)⁻¹ := by
    field_simp [right_ne_zero_of_mul hxy.2.1, left_ne_zero_of_mul hxy.2.1]
  exact ⟨hx, left_ne_zero_of_mul hxy.2.1, by rw [this]; exact mul_mem hy hxy.2.2⟩

theorem dominates_refl (R : Subalgebra vk.integer K) : Dominates R R := ⟨le_rfl, fun _ h => h⟩

theorem dominates_trans {R R' R'' : Subalgebra vk.integer K} (h1 : Dominates R'' R') (h2 : Dominates R' R) :
    Dominates R'' R := ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem isLocalSubalgebra_iff_isLocalRing {R : Subalgebra vk.integer K} : IsLocalSubalgebra R ↔ IsLocalRing R := by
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

theorem isUnitIn_coe_iff {R : Subalgebra vk.integer K} (x : R) : IsUnitIn R (x : K) ↔ IsUnit x := isUnitIn_coe_iff_isUnit x

theorem span_nonunitsIn {R : Subalgebra vk.integer K} (hR : IsLocalSubalgebra R) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (nonunitsIn R) = nonunitsIn R := by
  have := isLocalSubalgebra_iff_isLocalRing.1 hR
  apply Set.Subset.antisymm _ (subset_span (R := R))
  intro x hx
  change x ∈ Submodule.span R (nonunitsIn R) at hx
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

theorem mem_iff_not_isUnitIn_localizationAt {A : Subalgebra vk.integer K} {p : Ideal A} (hp : p.IsPrime) (a : A) :
    a ∈ p ↔ ¬ IsUnitIn (localizationAt A p) (a : K) := by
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

theorem isUnitIn_localizationAt_div {A : Subalgebra vk.integer K} {p : Ideal A} (hp : p.IsPrime) {a b : A} (ha : a ∉ p) (hb : b ∉ p) :
    IsUnitIn (localizationAt A p) ((a : K) / b) :=
  ⟨(mem_localizationAt_iff hp).2 ⟨a, b, hb, rfl⟩, div_ne_zero (coe_ne_zero_of_not_mem ha) (coe_ne_zero_of_not_mem hb),
    (mem_localizationAt_iff hp).2 ⟨b, a, ha, by rw [inv_div]⟩⟩

theorem isLocalSubalgebra_localizationAt {A : Subalgebra vk.integer K} {p : Ideal A} (hp : p.IsPrime) : IsLocalSubalgebra (localizationAt A p) := by
  intro x hx
  obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff hp).1 hx
  by_cases ha : a ∈ p
  · right
    have hba : b - a ∉ p := fun h => hb (by simpa using p.add_mem h ha)
    have := isUnitIn_localizationAt_div hp hba hb
    rwa [show (((b - a : A) : K) / b) = 1 - (a : K) / b by
      push_cast; rw [sub_div, div_self (coe_ne_zero_of_not_mem hb)]] at this
  · exact Or.inl (isUnitIn_localizationAt_div hp ha hb)

theorem isLocalizationOf_localizationAt {A : Subalgebra vk.integer K} {p : Ideal A} (hp : p.IsPrime) : IsLocalizationOf A (localizationAt A p) :=
  ⟨le_localizationAt A p, fun x hx => by
    obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff hp).1 hx
    exact ⟨a, a.2, b, b.2, isUnitIn_localizationAt hb, rfl⟩⟩

noncomputable def comapMaximalIdeal {A R : Subalgebra vk.integer K} (h : A ≤ R) (hR : IsLocalSubalgebra R) : Ideal A :=
  letI := isLocalSubalgebra_iff_isLocalRing.1 hR
  Ideal.comap (Subalgebra.inclusion h) (IsLocalRing.maximalIdeal R)

theorem mem_comapMaximalIdeal_iff {A R : Subalgebra vk.integer K} (h : A ≤ R) (hR : IsLocalSubalgebra R) (a : A) :
    a ∈ comapMaximalIdeal h hR ↔ ¬ IsUnitIn R (a : K) := by
  have := isLocalSubalgebra_iff_isLocalRing.1 hR
  show Subalgebra.inclusion h a ∈ IsLocalRing.maximalIdeal R ↔ _
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← isUnitIn_coe_iff_isUnit]
  rfl

theorem comapMaximalIdeal_isPrime {A R : Subalgebra vk.integer K} (h : A ≤ R) (hR : IsLocalSubalgebra R) : (comapMaximalIdeal h hR).IsPrime := by
  have := isLocalSubalgebra_iff_isLocalRing.1 hR
  show (Ideal.comap (Subalgebra.inclusion h) (IsLocalRing.maximalIdeal R)).IsPrime
  infer_instance

theorem eq_localizationAt_comapMaximalIdeal {A R : Subalgebra vk.integer K} (hR : IsLocalSubalgebra R) (hA : IsLocalizationOf A R) :
    R = localizationAt A (comapMaximalIdeal hA.1 hR) := by
  ext x
  rw [mem_localizationAt_iff (comapMaximalIdeal_isPrime hA.1 hR)]
  constructor
  · intro hx
    obtain ⟨a, ha, b, hb, hu, rfl⟩ := hA.2 x hx
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, fun h' => (mem_comapMaximalIdeal_iff hA.1 hR _).1 h' hu, rfl⟩
  · rintro ⟨a, b, hb, rfl⟩
    have hu : IsUnitIn R (b : K) := by by_contra h'; exact hb ((mem_comapMaximalIdeal_iff hA.1 hR _).2 h')
    rw [div_eq_mul_inv]; exact mul_mem (hA.1 a.2) hu.2.2

theorem mem_spec_iff {A R : Subalgebra vk.integer K} : R ∈ spec A ↔ IsLocalSubalgebra R ∧ IsLocalizationOf A R := by
  constructor
  · rintro ⟨p, hp, rfl⟩; exact ⟨isLocalSubalgebra_localizationAt hp, isLocalizationOf_localizationAt hp⟩
  · rintro ⟨hR, hA⟩; exact ⟨_, comapMaximalIdeal_isPrime hA.1 hR, eq_localizationAt_comapMaximalIdeal hR hA⟩

theorem le_of_mem_spec {A R : Subalgebra vk.integer K} (h : R ∈ spec A) : A ≤ R := (mem_spec_iff.1 h).2.1

theorem isLocalizationAtPrime_localizationAt {A : Subalgebra vk.integer K} {p : Ideal A} (hp : p.IsPrime) (h : A ≤ localizationAt A p) :
    @IsLocalization.AtPrime A _ (localizationAt A p) _ (Subalgebra.inclusion h).toRingHom.toAlgebra p hp := by
  let _ : Algebra A (localizationAt A p) := (Subalgebra.inclusion h).toRingHom.toAlgebra
  refine ⟨⟨fun y => ?_, fun z => ?_, fun {a b} e => ⟨1, ?_⟩⟩⟩
  · have u := isUnitIn_localizationAt y.2
    exact IsUnit.of_mul_eq_one ⟨_, u.2.2⟩ (Subtype.ext (mul_inv_cancel₀ u.2.1))
  · obtain ⟨a, b, hb, e⟩ := (mem_localizationAt_iff hp).1 z.2
    refine ⟨(a, ⟨b, hb⟩), Subtype.ext ?_⟩
    show (z : K) * b = a
    rw [e, div_mul_cancel₀ _ (coe_ne_zero_of_not_mem hb)]
  · rw [show a = b from Subtype.ext (congrArg Subtype.val e :)]

theorem exists_isLocalizationAtPrime_of_mem_spec {A R : Subalgebra vk.integer K} (h : A ≤ R) (hR : R ∈ spec A) :
    ∃ (p : Ideal A) (_ : p.IsPrime), (∀ a : A, a ∈ p ↔ ¬ IsUnitIn R a) ∧ R = localizationAt A p ∧
      @IsLocalization.AtPrime A _ R _ (Subalgebra.inclusion h).toRingHom.toAlgebra p _ := by
  obtain ⟨p, hp, rfl⟩ := hR
  exact ⟨p, hp, mem_iff_not_isUnitIn_localizationAt hp, rfl, isLocalizationAtPrime_localizationAt hp h⟩

theorem eq_of_mem_spec_of_isUnitIn_iff {A R R' : Subalgebra vk.integer K} (hR : R ∈ spec A) (hR' : R' ∈ spec A)
    (h : ∀ a : A, IsUnitIn R (a : K) ↔ IsUnitIn R' (a : K)) : R = R' := by
  obtain ⟨p, hp, rfl⟩ := hR
  obtain ⟨q, hq, rfl⟩ := hR'
  have : p = q := Ideal.ext fun a => by rw [mem_iff_not_isUnitIn_localizationAt hp, mem_iff_not_isUnitIn_localizationAt hq, h]
  subst this; rfl

theorem existsUnique_mem_spec_dominates {A S : Subalgebra vk.integer K} (hS : IsLocalSubalgebra S) (hAS : A ≤ S) :
    ∃! R, R ∈ spec A ∧ Dominates S R := by
  have hp := comapMaximalIdeal_isPrime hAS hS
  have key : ∀ a : A, IsUnitIn S (a : K) ↔ IsUnitIn (localizationAt A (comapMaximalIdeal hAS hS)) (a : K) := fun a => by
    rw [← not_iff_not, ← mem_comapMaximalIdeal_iff hAS hS, mem_iff_not_isUnitIn_localizationAt hp]
  refine ⟨localizationAt A (comapMaximalIdeal hAS hS), ⟨⟨_, hp, rfl⟩, ?_, ?_⟩, ?_⟩
  · rw [localizationAt, Algebra.adjoin_le_iff]
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact hAS hx
    · exact ((key b).2 (isUnitIn_localizationAt hb)).2.2
  · rintro x ⟨hx, hnu⟩
    obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff hp).1 hx
    have hbS : IsUnitIn S (b : K) := (key b).2 (isUnitIn_localizationAt hb)
    have hxS : (a : K) / b ∈ S := by rw [div_eq_mul_inv]; exact mul_mem (hAS a.2) hbS.2.2
    refine ⟨hxS, fun hu => hnu ?_⟩
    have haS : IsUnitIn S (a : K) := by
      have := IsUnitIn.mul hu hbS; rwa [div_mul_cancel₀ _ (coe_ne_zero_of_not_mem hb)] at this
    have ha : a ∉ comapMaximalIdeal hAS hS := fun h => (mem_comapMaximalIdeal_iff hAS hS a).1 h haS
    exact isUnitIn_localizationAt_div hp ha hb
  · rintro R' ⟨hR', hd⟩
    refine eq_of_mem_spec_of_isUnitIn_iff hR' ⟨_, hp, rfl⟩ fun a => ?_
    rw [← key]
    have ha : (a : K) ∈ R' := le_of_mem_spec hR' a.2
    exact ⟨fun h => IsUnitIn.mono hd.1 h, fun h => by by_contra h'; exact (hd.2 ⟨ha, h'⟩).2 h⟩

theorem mem_spec_self {R : Subalgebra vk.integer K} (hR : IsLocalSubalgebra R) : R ∈ spec R :=
  mem_spec_iff.2 ⟨hR, le_rfl, fun x hx => ⟨x, hx, 1, one_mem _, isUnitIn_one R, by rw [div_one]⟩⟩

theorem mem_spec_trans {A R R' : Subalgebra vk.integer K} (h1 : R ∈ spec A) (h2 : R' ∈ spec R) : R' ∈ spec A := by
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

theorem mem_spec_of_le_of_le {A B R : Subalgebra vk.integer K} (hR : R ∈ spec A) (hAB : A ≤ B) (hBR : B ≤ R) : R ∈ spec B := by
  obtain ⟨hL, -, hA⟩ := mem_spec_iff.1 hR
  refine mem_spec_iff.2 ⟨hL, hBR, fun x hx => ?_⟩
  obtain ⟨a, ha, b, hb, hu, rfl⟩ := hA x hx
  exact ⟨a, hAB ha, b, hAB hb, hu, rfl⟩

theorem top_mem_spec {A : Subalgebra vk.integer K} (hA : IsFractionSubalgebra A) : (⊤ : Subalgebra vk.integer K) ∈ spec A := by
  refine mem_spec_iff.2 ⟨fun x _ => ?_, le_top, fun x _ => ?_⟩
  · by_cases h : x = 0
    · right; rw [h, sub_zero]; exact isUnitIn_one _
    · exact Or.inl (isUnitIn_top_of_ne_zero h)
  · obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA x
    exact ⟨a, ha, b, hb, isUnitIn_top_of_ne_zero hb0, rfl⟩

theorem mul_mem_span {A : Subalgebra vk.integer K} {S : Set K} {a y : K} (ha : a ∈ A) (hy : y ∈ Submodule.span A S) :
    a * y ∈ Submodule.span A S := Submodule.smul_mem _ (⟨a, ha⟩ : A) hy

theorem mem_span_of_le {A R : Subalgebra vk.integer K} (h : A ≤ R) {S : Set K} {y : K} (hy : y ∈ Submodule.span A S) :
    y ∈ Submodule.span R S := by
  induction hy using span_induction with
  | mem x hx => exact subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ a b => exact add_mem a b
  | smul r x _ a => exact mul_mem_span (h r.2) a

theorem mem_submoduleSpan_iff_of_isLocalizationOf {A R : Subalgebra vk.integer K} {S : Set K} {x : K} (hA : IsLocalizationOf A R) :
    x ∈ Submodule.span R S ↔ ∃ b ∈ A, IsUnitIn R b ∧ b * x ∈ Submodule.span A S := by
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

theorem mem_span_iff_of_isLocalizationOf {A R : Subalgebra vk.integer K} {S : Set K} {x : K} (hA : IsLocalizationOf A R) :
    (x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R S ↔ ∃ b ∈ A, IsUnitIn R b ∧ b * x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A S) := mem_submoduleSpan_iff_of_isLocalizationOf hA

theorem mem_span_iff_forall_mem_spec {A : Subalgebra vk.integer K} {S : Set K} {x : K} :
    x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A S ↔ ∀ R ∈ spec A, x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R S := by
  constructor
  · intro hx R hR; exact mem_span_of_le (le_of_mem_spec hR) hx
  · intro h
    let I : Ideal A :=
      { carrier := {a | (a : K) * x ∈ Submodule.span A S}
        add_mem' := fun {a b} ha hb => by
          simp only [Set.mem_ofPred_eq, Subalgebra.coe_add, add_mul]; exact add_mem ha hb
        zero_mem' := by simp
        smul_mem' := fun c {a} ha => by
          simp only [smul_eq_mul, Set.mem_ofPred_eq, Subalgebra.coe_mul, mul_assoc]; exact mul_mem_span c.2 ha }
    by_cases hI : I = ⊤
    · have h1 : (1 : A) ∈ I := hI ▸ Submodule.mem_top
      change ((1 : A) : K) * x ∈ Submodule.span A S at h1
      rwa [OneMemClass.coe_one, one_mul] at h1
    · obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hI
      have hR : localizationAt A M ∈ spec A := ⟨M, hM.isPrime, rfl⟩
      obtain ⟨b, hb, u, m⟩ := (mem_submoduleSpan_iff_of_isLocalizationOf (isLocalizationOf_localizationAt hM.isPrime)).1 (h _ hR)
      exact absurd u <| (mem_iff_not_isUnitIn_localizationAt hM.isPrime ⟨b, hb⟩).1 (hIM (show (⟨b, hb⟩ : A) ∈ I from m))

theorem mem_iff_forall_mem_spec {A : Subalgebra vk.integer K} {x : K} : x ∈ A ↔ ∀ R ∈ spec A, x ∈ R := by
  have := mem_span_iff_forall_mem_spec (A := A) (S := {1}) (x := x)
  simp only [span_one, SetLike.mem_coe] at this
  exact this

theorem isFractionRing_of_isFractionSubalgebra {A : Subalgebra vk.integer K} (h : IsFractionSubalgebra A) : IsFractionRing A K :=
  IsFractionRing.of_field (R := A) (K := K) fun z => by
    obtain ⟨a, ha, b, hb, -, rfl⟩ := h z
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩

theorem isIntegrallyClosed_of_isNormal {A : Subalgebra vk.integer K} (hF : IsFractionRing A K) (hN : IsNormal A) :
    IsIntegrallyClosed A :=
  (isIntegrallyClosed_iff K).2 fun {x} hx => ⟨⟨x, hN x hx⟩, rfl⟩

def IsCoherent (R : Subalgebra vk.integer K) : Prop :=
  ∀ I J : Ideal R, I.FG → J.FG → (I ⊓ J).FG ∧ (I.colon J).FG

def IsCoherentAtChartsAndPoints (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] : Prop :=
  ∀ {K' : Type u} [Field K'] [Algebra k K'] {A : Subalgebra vk.integer K'}, (GlobalPrincipalization.IsAffineChart A ∨ IsPoint A) → IsCoherent A

theorem coherent_and_normal_and_finiteType_of_isAffineChart (hC : IsCoherentAtChartsAndPoints vk) {A : Subalgebra vk.integer K} (h : IsAffineChart A) :
    (∀ I J : Ideal A, I.FG → J.FG → (I ⊓ J).FG ∧ (I.colon J).FG) ∧ IsFractionRing A K ∧ IsIntegrallyClosed A ∧
      Algebra.FiniteType vk.integer A := by
  have hcoh := hC (Or.inl h)
  obtain ⟨hfg, hfr, hn⟩ := h
  have ft : Algebra.FiniteType vk.integer A := (Subalgebra.fg_iff_finiteType A).1 hfg
  exact ⟨hcoh, isFractionRing_of_isFractionSubalgebra hfr, isIntegrallyClosed_of_isNormal (isFractionRing_of_isFractionSubalgebra hfr) hn, ft⟩

theorem local_normal_coherent_essFiniteType_of_isPoint (hC : IsCoherentAtChartsAndPoints vk) {R : Subalgebra vk.integer K} (h : IsPoint R) : IsLocalSubalgebra R ∧ IsNormal R ∧ IsFractionSubalgebra R ∧
    (∀ I J : Ideal R, I.FG → J.FG → (I ⊓ J).FG ∧ (I.colon J).FG) ∧ IsFractionRing R K ∧ IsIntegrallyClosed R ∧
      Algebra.EssFiniteType vk.integer R := by
  have hcoh := hC (Or.inr h)
  obtain ⟨A, hA, p, hp, rfl⟩ := h
  obtain ⟨-, -, -, hT⟩ := coherent_and_normal_and_finiteType_of_isAffineChart hC hA
  have hfrac : IsFractionSubalgebra (localizationAt A p) := fun x => by
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA.2.1 x
    exact ⟨a, le_localizationAt A p ha, b, le_localizationAt A p hb, hb0, rfl⟩
  have hnorm : IsNormal (localizationAt A p) := mem_localizationAt_of_isIntegral hp hA.2.2
  let _ : Algebra A (localizationAt A p) := (Subalgebra.inclusion (le_localizationAt A p)).toRingHom.toAlgebra
  have hL : IsLocalization p.primeCompl (localizationAt A p) := isLocalizationAtPrime_localizationAt hp (le_localizationAt A p)
  have : IsScalarTower vk.integer A (localizationAt A p) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.EssFiniteType A (localizationAt A p) := Algebra.EssFiniteType.of_isLocalization _ p.primeCompl
  exact ⟨isLocalSubalgebra_localizationAt hp, hnorm, hfrac, hcoh, isFractionRing_of_isFractionSubalgebra hfrac,
    isIntegrallyClosed_of_isNormal (isFractionRing_of_isFractionSubalgebra hfrac) hnorm, Algebra.EssFiniteType.comp vk.integer A _⟩

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras
