import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogSettingStrata
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_inv {R : Subalgebra k K} {a : K} (ha : IsUnitIn R a) : IsUnitIn R a⁻¹ :=
  ⟨ha.2.2, inv_ne_zero ha.2.1, by rw [inv_inv]; exact ha.1⟩

theorem isUnitIn_div {R : Subalgebra k K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a / b) := by
  rw [div_eq_mul_inv]; exact isUnitIn_mul ha (isUnitIn_inv hb)

theorem isUnitIn_one (R : Subalgebra k K) : IsUnitIn R 1 := ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩

theorem isUnitIn_pow {R : Subalgebra k K} {a : K} (ha : IsUnitIn R a) (n : ℕ) : IsUnitIn R (a ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isUnitIn_one R
  | succ n ih => rw [pow_succ]; exact isUnitIn_mul ih ha

theorem isUnitIn_zpow {R : Subalgebra k K} {a : K} (ha : IsUnitIn R a) (n : ℤ) : IsUnitIn R (a ^ n) := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact isUnitIn_pow ha n
  | negSucc n => rw [zpow_negSucc]; exact isUnitIn_inv (isUnitIn_pow ha _)

theorem isUnitIn_left_of_isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : a ∈ R) (hb : b ∈ R) (h : IsUnitIn R (a * b)) : IsUnitIn R a := by
  refine ⟨ha, fun h0 => h.2.1 (by rw [h0, zero_mul]), ?_⟩
  have : a⁻¹ = b * (a * b)⁻¹ := by
    have hb0 : b ≠ 0 := fun h0 => h.2.1 (by rw [h0, mul_zero])
    have ha0 : a ≠ 0 := fun h0 => h.2.1 (by rw [h0, zero_mul])
    field_simp
  rw [this]; exact mul_mem hb h.2.2

theorem isUnitIn_right_of_isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : a ∈ R) (hb : b ∈ R) (h : IsUnitIn R (a * b)) : IsUnitIn R b :=
  isUnitIn_left_of_isUnitIn_mul hb ha (by rw [mul_comm]; exact h)

theorem isUnitIn_of_isUnitIn_mul_of_isUnitIn {R : Subalgebra k K} {u x : K} (hu : IsUnitIn R u) (h : IsUnitIn R (u * x)) : IsUnitIn R x := by
  have hu0 := hu.2.1
  have : x = u⁻¹ * (u * x) := by field_simp
  rw [this]; exact isUnitIn_mul (isUnitIn_inv hu) h

theorem isUnitIn_mono {R S : Subalgebra k K} (h : R ≤ S) {x : K} (hx : IsUnitIn R x) : IsUnitIn S x :=
  ⟨h hx.1, hx.2.1, h hx.2.2⟩

theorem eq_zero_of_isUnitIn_zpow {R : Subalgebra k K} {g : K} (hg : g ∈ R) (hgu : ¬ IsUnitIn R g) {n : ℤ} (h : IsUnitIn R (g ^ n)) :
    n = 0 := by
  by_contra hn
  apply hgu
  have key : ∀ m : ℕ, IsUnitIn R (g ^ (m + 1)) → IsUnitIn R g := fun m hm =>
    isUnitIn_left_of_isUnitIn_mul hg (pow_mem hg m) (by rw [← pow_succ']; exact hm)
  rcases n with n | n
  · rcases n with _ | n
    · exact absurd rfl hn
    · rw [Int.ofNat_eq_natCast, zpow_natCast] at h; exact key n h
  · rw [zpow_negSucc] at h; exact key n (by simpa using isUnitIn_inv h)

def IsMonomialGenerator (π : IdealSheaf k K) (ξ : Subalgebra k K) (g : K) : Prop :=
  g ∈ boundaryMonoid π ξ ∧ ¬ IsUnitIn ξ g ∧ ∀ m ∈ boundaryMonoid π ξ, ∃ n : ℕ, IsUnitIn ξ (m / g ^ n)

theorem exists_isMonomialGenerator {π : IdealSheaf k K} {ξ : Subalgebra k K} (h : IsBoundaryComponent π ξ) : ∃ g, IsMonomialGenerator π ξ g := by
  obtain ⟨_, g, hg, h1, h2⟩ := h; exact ⟨g, hg, h1, h2⟩

theorem ne_zero_of_mem_boundaryMonoid {π : IdealSheaf k K} {ξ : Subalgebra k K} {m : K} (h : m ∈ boundaryMonoid π ξ) : m ≠ 0 := h.2.1

theorem ne_zero_of_isMonomialGenerator {π : IdealSheaf k K} {ξ : Subalgebra k K} {g : K} (hg : IsMonomialGenerator π ξ g) : g ≠ 0 := hg.1.2.1

theorem isUnitIn_div_of_isMonomialGenerator {π : IdealSheaf k K} {ξ : Subalgebra k K} {g g' : K} (hg : IsMonomialGenerator π ξ g) (hg' : IsMonomialGenerator π ξ g') :
    IsUnitIn ξ (g' / g) := by
  obtain ⟨a, ha⟩ := hg.2.2 g' hg'.1
  obtain ⟨b, hb⟩ := hg'.2.2 g hg.1
  have h0 := ne_zero_of_isMonomialGenerator hg; have h0' := ne_zero_of_isMonomialGenerator hg'
  have hu : IsUnitIn ξ (g ^ ((1 : ℤ) - ((a * b : ℕ) : ℤ))) := by
    have : g ^ ((1 : ℤ) - ((a * b : ℕ) : ℤ)) = (g / g' ^ b) * (g' / g ^ a) ^ b := by
      rw [zpow_sub₀ h0, zpow_one, zpow_natCast, div_pow, ← pow_mul, mul_comm a b]
      field_simp
    rw [this]; exact isUnitIn_mul hb (isUnitIn_pow ha b)
  have := eq_zero_of_isUnitIn_zpow hg.1.1 hg.2.1 hu
  have hab : a * b = 1 := by omega
  have ha1 : a = 1 := Nat.eq_one_of_mul_eq_one_right hab
  rw [ha1, pow_one] at ha; exact ha

theorem eq_of_isUnitIn_div_zpow {π : IdealSheaf k K} {ξ : Subalgebra k K} {g g' x : K} {n n' : ℤ} (hg : IsMonomialGenerator π ξ g)
    (hg' : IsMonomialGenerator π ξ g') (h : IsUnitIn ξ (x / g ^ n)) (h' : IsUnitIn ξ (x / g' ^ n')) : n = n' := by
  have h0 := ne_zero_of_isMonomialGenerator hg; have h0' := ne_zero_of_isMonomialGenerator hg'
  have hx : x ≠ 0 := fun hx => h.2.1 (by rw [hx, zero_div])
  have h1 : IsUnitIn ξ (x / g ^ n') := by
    have : x / g ^ n' = (x / g' ^ n') * (g' / g) ^ n' := by
      rw [div_zpow]; field_simp
    rw [this]; exact isUnitIn_mul h' (isUnitIn_zpow (isUnitIn_div_of_isMonomialGenerator hg hg') n')
  have h2 : IsUnitIn ξ (g ^ (n' - n)) := by
    have : g ^ (n' - n) = (x / g ^ n) / (x / g ^ n') := by
      rw [zpow_sub₀ h0]; field_simp
    rw [this]; exact isUnitIn_div h h1
  have := eq_zero_of_isUnitIn_zpow hg.1.1 hg.2.1 h2
  omega

theorem ord_eq_of_isUnitIn_div_zpow {π : IdealSheaf k K} {ξ : Subalgebra k K} {g x : K} {n : ℤ} (hg : IsMonomialGenerator π ξ g)
    (h : IsUnitIn ξ (x / g ^ n)) : ord π ξ x = n := by
  have hex : ∃ n : ℤ, ∃ g ∈ boundaryMonoid π ξ, ¬ IsUnitIn ξ g ∧ (∀ m ∈ boundaryMonoid π ξ, ∃ n : ℕ, IsUnitIn ξ (m / g ^ n)) ∧
      IsUnitIn ξ (x / g ^ n) := ⟨n, g, hg.1, hg.2.1, hg.2.2, h⟩
  unfold ord
  rw [dif_pos hex]
  obtain ⟨g', hg'1, hg'2, hg'3, hx⟩ := hex.choose_spec
  exact (eq_of_isUnitIn_div_zpow hg ⟨hg'1, hg'2, hg'3⟩ h hx).symm

theorem ord_mul_of_isUnitIn {π : IdealSheaf k K} {ξ : Subalgebra k K} {u : K} (hu : IsUnitIn ξ u) (x : K) :
    ord π ξ (u * x) = ord π ξ x := by
  by_cases hex : ∃ n : ℤ, ∃ g ∈ boundaryMonoid π ξ, ¬ IsUnitIn ξ g ∧ (∀ m ∈ boundaryMonoid π ξ, ∃ n : ℕ, IsUnitIn ξ (m / g ^ n)) ∧
      IsUnitIn ξ (x / g ^ n)
  · obtain ⟨n, g, h1, h2, h3, hx⟩ := hex
    have hg : IsMonomialGenerator π ξ g := ⟨h1, h2, h3⟩
    rw [ord_eq_of_isUnitIn_div_zpow hg hx, ord_eq_of_isUnitIn_div_zpow (n := n) hg (by rw [mul_div_assoc]; exact isUnitIn_mul hu hx)]
  · have hex' : ¬ ∃ n : ℤ, ∃ g ∈ boundaryMonoid π ξ, ¬ IsUnitIn ξ g ∧ (∀ m ∈ boundaryMonoid π ξ, ∃ n : ℕ, IsUnitIn ξ (m / g ^ n)) ∧
        IsUnitIn ξ (u * x / g ^ n) := by
      rintro ⟨n, g, h1, h2, h3, hx⟩
      exact hex ⟨n, g, h1, h2, h3, isUnitIn_of_isUnitIn_mul_of_isUnitIn hu (by rw [← mul_div_assoc]; exact hx)⟩
    unfold ord; rw [dif_neg hex, dif_neg hex']

theorem exists_ord_eq_of_mem_boundaryMonoid {π : IdealSheaf k K} {ξ : Subalgebra k K} {g m : K} (hg : IsMonomialGenerator π ξ g) (hm : m ∈ boundaryMonoid π ξ) :
    ∃ n : ℕ, IsUnitIn ξ (m / g ^ n) ∧ ord π ξ m = n := by
  obtain ⟨n, hn⟩ := hg.2.2 m hm
  exact ⟨n, hn, ord_eq_of_isUnitIn_div_zpow (n := (n : ℤ)) hg (by rw [zpow_natCast]; exact hn)⟩

theorem ord_mul_div_on_boundaryMonoid (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (π : IdealSheaf k K) (ξ : Subalgebra k K) (_hp : IsChartPoint ξ)
    (hc : IsBoundaryComponent π ξ) :
    (∀ m ∈ boundaryMonoid π ξ, ∀ m' ∈ boundaryMonoid π ξ, ord π ξ (m * m') = ord π ξ m + ord π ξ m' ∧
      ord π ξ (m / m') = ord π ξ m - ord π ξ m' ∧ 0 ≤ ord π ξ m ∧ (ord π ξ m = 0 ↔ IsUnitIn ξ m)) ∧
    ∀ u, IsUnitIn ξ u → ∀ x, ord π ξ (u * x) = ord π ξ x := by
  refine ⟨fun m hm m' hm' => ?_, fun u hu x => ord_mul_of_isUnitIn hu x⟩
  obtain ⟨g, hg⟩ := exists_isMonomialGenerator hc
  have h0 := ne_zero_of_isMonomialGenerator hg
  obtain ⟨n, hn, hon⟩ := exists_ord_eq_of_mem_boundaryMonoid hg hm
  obtain ⟨n', hn', hon'⟩ := exists_ord_eq_of_mem_boundaryMonoid hg hm'
  rw [hon, hon']
  refine ⟨ord_eq_of_isUnitIn_div_zpow hg (n := (n : ℤ) + n') ?_, ord_eq_of_isUnitIn_div_zpow hg (n := (n : ℤ) - n') ?_, by omega, ?_⟩
  · have : m * m' / g ^ ((n : ℤ) + n') = (m / g ^ n) * (m' / g ^ n') := by
      rw [zpow_add₀ h0, zpow_natCast, zpow_natCast]; field_simp
    rw [this]; exact isUnitIn_mul hn hn'
  · have hm0 := ne_zero_of_mem_boundaryMonoid hm'
    have : m / m' / g ^ ((n : ℤ) - n') = (m / g ^ n) / (m' / g ^ n') := by
      rw [zpow_sub₀ h0, zpow_natCast, zpow_natCast]; field_simp
    rw [this]; exact isUnitIn_div hn hn'
  · constructor
    · intro h; have : n = 0 := by exact_mod_cast h
      rw [this, pow_zero, div_one] at hn; exact hn
    · intro h; have := ord_eq_of_isUnitIn_div_zpow (n := 0) hg (by rw [zpow_zero, div_one]; exact h)
      rw [hon] at this; exact_mod_cast this

theorem mem_spanIn_iff_mem_span {R : Subalgebra k K} {T : Set K} {x : K} : x ∈ spanIn R T ↔ x ∈ Submodule.span R T := Iff.rfl

theorem spanIn_subset_of_le {R S : Subalgebra k K} (h : R ≤ S) (T : Set K) : spanIn R T ⊆ spanIn S T := by
  intro x hx
  rw [mem_spanIn_iff_mem_span] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    have : r • x = (⟨r, h r.2⟩ : S) • x := rfl
    rw [this]; exact Submodule.smul_mem _ _ hx

theorem subset_spanIn (R : Subalgebra k K) (T : Set K) : T ⊆ spanIn R T := fun _ h => Submodule.subset_span h

theorem mem_spanIn_singleton {R : Subalgebra k K} {m x : K} : x ∈ spanIn R {m} ↔ ∃ r ∈ R, x = r * m := by
  rw [mem_spanIn_iff_mem_span, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩; exact ⟨r, r.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, rfl⟩

noncomputable def radicalSpanComap (R : Subalgebra k K) (T : Set K) : Ideal R :=
  Ideal.radical (Submodule.comap (Algebra.linearMap R K) (Submodule.span R T))

theorem mem_radicalIn_iff {R : Subalgebra k K} {T : Set K} {f : K} :
    f ∈ radicalIn R T ↔ ∃ x : R, x ∈ radicalSpanComap R T ∧ (x : K) = f := by
  constructor
  · rintro ⟨hf, n, hn⟩
    exact ⟨⟨f, hf⟩, ⟨n, by rw [mem_spanIn_iff_mem_span] at hn; simpa [Submodule.mem_comap] using hn⟩, rfl⟩
  · rintro ⟨x, ⟨n, hn⟩, rfl⟩
    exact ⟨x.2, n, by rw [mem_spanIn_iff_mem_span]; simpa [Submodule.mem_comap] using hn⟩

theorem spanIn_subset_radicalIn {R : Subalgebra k K} {S T : Set K} (h : S ⊆ radicalIn R T) : spanIn R S ⊆ radicalIn R T := by
  have hN : S ⊆ (Submodule.map (Algebra.linearMap R K) (radicalSpanComap R T) : Set K) := by
    intro f hf
    obtain ⟨x, hx, rfl⟩ := mem_radicalIn_iff.1 (h hf)
    exact ⟨x, hx, rfl⟩
  intro f hf
  have := Submodule.span_le.2 hN hf
  obtain ⟨x, hx, rfl⟩ := this
  exact mem_radicalIn_iff.2 ⟨x, hx, rfl⟩

theorem radicalIn_le_of_le {R S : Subalgebra k K} (h : R ≤ S) (T : Set K) : radicalIn R T ⊆ radicalIn S T := by
  rintro f ⟨hf, n, hn⟩; exact ⟨h hf, n, spanIn_subset_of_le h T hn⟩

theorem radicalIn_mono {R : Subalgebra k K} {T T' : Set K} (h : T ⊆ T') : radicalIn R T ⊆ radicalIn R T' := by
  rintro f ⟨hf, n, hn⟩; exact ⟨hf, n, Submodule.span_mono h hn⟩

theorem subset_radicalIn {R : Subalgebra k K} {T : Set K} (hT : T ⊆ R) : T ⊆ radicalIn R T :=
  fun f hf => ⟨hT hf, 1, by rw [pow_one]; exact subset_spanIn R T hf⟩

theorem isUnitIn_of_mem_radicalIn {R : Subalgebra k K} {m f : K} (hm : m ∈ R) (hf : f ∈ radicalIn R {m}) (hu : IsUnitIn R f) : IsUnitIn R m := by
  obtain ⟨_, n, hn⟩ := hf
  obtain ⟨r, hr, hr'⟩ := mem_spanIn_singleton.1 hn
  exact isUnitIn_right_of_isUnitIn_mul hr hm (by rw [← hr']; exact isUnitIn_pow hu n)

theorem radicalIn_singleton_subset_nonUnitsIn {R : Subalgebra k K} {m : K} (hm : m ∈ nonUnitsIn R) : radicalIn R {m} ⊆ nonUnitsIn R :=
  fun f hf => ⟨hf.1, fun hu => hm.2 (isUnitIn_of_mem_radicalIn hm.1 hf hu)⟩

theorem isUnitIn_of_isUnitIn_pow {R : Subalgebra k K} {x : K} (hx : x ∈ R) {n : ℕ} (hn : 0 < n) (h : IsUnitIn R (x ^ n)) : IsUnitIn R x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact isUnitIn_left_of_isUnitIn_mul hx (pow_mem hx m) (by rw [← pow_succ']; exact h)

theorem isUnitIn_coe_iff (R : Subalgebra k K) (x : R) : IsUnitIn R (x : K) ↔ IsUnit x := by
  constructor
  · rintro ⟨_, h0, hi⟩
    have e1 : x * ⟨_, hi⟩ = 1 := Subtype.ext (by simp only [MulMemClass.coe_mul, OneMemClass.coe_one]; exact mul_inv_cancel₀ h0)
    exact ⟨⟨x, ⟨_, hi⟩, e1, by rw [mul_comm]; exact e1⟩, rfl⟩
  · rintro ⟨u, rfl⟩
    have h1 : ((u : R) : K) * ((u⁻¹ : Rˣ) : R) = 1 := by
      rw [← MulMemClass.coe_mul, Units.mul_inv, OneMemClass.coe_one]
    have h0 : ((u : R) : K) ≠ 0 := fun h => by rw [h, zero_mul] at h1; exact zero_ne_one h1
    refine ⟨(u : R).2, h0, ?_⟩
    rw [inv_eq_of_mul_eq_one_right h1]; exact ((u⁻¹ : Rˣ) : R).2

theorem dominates_refl (R : Subalgebra k K) : Dominates R R := ⟨le_rfl, fun _ h => h⟩

theorem mem_nonUnitsIn_of_isMonomialGenerator {π : IdealSheaf k K} {ξ : Subalgebra k K} {g : K} (hg : IsMonomialGenerator π ξ g) : g ∈ nonUnitsIn ξ := ⟨hg.1.1, hg.2.1⟩

theorem subset_nonUnitsIn_of_isBoundaryComponent {π : IdealSheaf k K} {ξ : Subalgebra k K} (hc : IsBoundaryComponent π ξ) : π ξ ⊆ nonUnitsIn ξ := by
  obtain ⟨g, hg⟩ := exists_isMonomialGenerator hc
  exact fun f hf => radicalIn_singleton_subset_nonUnitsIn (mem_nonUnitsIn_of_isMonomialGenerator hg) (hg.1.2.2 hf)

theorem not_isUnitIn_of_le_of_not_isUnitIn {π : IdealSheaf k K} {ξ ξ' : Subalgebra k K} {g m : K} (hg : IsMonomialGenerator π ξ g) (hm : m ∈ boundaryMonoid π ξ)
    (hmu : ¬ IsUnitIn ξ m) (hle : ξ ≤ ξ') (hg' : ¬ IsUnitIn ξ' g) : ¬ IsUnitIn ξ' m := by
  intro hu
  obtain ⟨n, hn⟩ := hg.2.2 m hm
  have hn0 : n ≠ 0 := by rintro rfl; rw [pow_zero, div_one] at hn; exact hmu hn
  have h0 := ne_zero_of_isMonomialGenerator hg
  apply hg'
  refine isUnitIn_of_isUnitIn_pow (hle hg.1.1) (Nat.pos_of_ne_zero hn0) ?_
  have : g ^ n = m / (m / g ^ n) := by
    have hm0 := ne_zero_of_mem_boundaryMonoid hm
    field_simp
  rw [this]; exact isUnitIn_div hu (isUnitIn_mono hle hn)

theorem eq_of_mem_spec_of_not_isUnitIn (hB : ChartAxioms k) {π : IdealSheaf k K} {ξ ξ' : Subalgebra k K} {g : K} (hloc : IsLocalSubalgebra ξ)
    (hc : IsBoundaryComponent π ξ) (hg : IsMonomialGenerator π ξ g) (h' : ξ' ∈ spec ξ) (hg' : ¬ IsUnitIn ξ' g) : ξ' = ξ := by
  obtain ⟨hloc', hle, _⟩ := hB.spec_iff.1 h'
  have hT : nonUnitsIn ξ ∩ boundaryMonoid π ξ ⊆ nonUnitsIn ξ' := fun m hm => ⟨hle hm.2.1, not_isUnitIn_of_le_of_not_isUnitIn hg hm.2 hm.1.2 hle hg'⟩
  have hdom : Dominates ξ' ξ := by
    refine ⟨hle, fun x hx => ⟨hle hx.1, fun hu => ?_⟩⟩
    obtain ⟨_, n, hn⟩ := hc.1.2 hx
    have h1 : x ^ n ∈ nonUnitsIn ξ' := by
      rw [← hB.nonU_add hloc']
      exact Submodule.span_mono hT (spanIn_subset_of_le hle _ hn)
    exact h1.2 (isUnitIn_pow hu n)
  exact (hB.centre hloc' hle).unique ⟨h', dominates_refl ξ'⟩ ⟨hB.self hloc, hdom⟩

theorem isDiscreteValuationRing_of_isBoundaryComponent (hB : ChartAxioms k) (hK : KrullDomainProperty k) {π : IdealSheaf k K} {ξ : Subalgebra k K} (hp : IsChartPoint ξ) (hc : IsBoundaryComponent π ξ) :
    IsDiscreteValuationRing ξ := by
  obtain ⟨g, hg⟩ := exists_isMonomialGenerator hc
  have hloc := (hB.pt hp).1
  exact (hK.minimal hp hg.1.1 (ne_zero_of_isMonomialGenerator hg) (hB.self hloc) hg.2.1).2
    (fun ξ' h1 h2 => eq_of_mem_spec_of_not_isUnitIn hB hloc hc hg h1 h2)

theorem exists_uniformizer {ξ : Subalgebra k K} [IsDiscreteValuationRing ξ] :
    ∃ w : K, w ∈ ξ ∧ w ≠ 0 ∧ ¬ IsUnitIn ξ w ∧ ∀ x ∈ ξ, x ≠ 0 → ∃ n : ℕ, IsUnitIn ξ (x / w ^ n) := by
  obtain ⟨w, hw⟩ := IsDiscreteValuationRing.exists_irreducible ξ
  have hw0 : (w : K) ≠ 0 := fun h => hw.ne_zero (Subtype.ext h)
  refine ⟨w, w.2, hw0, fun h => hw.not_isUnit ((isUnitIn_coe_iff ξ w).1 h), fun x hx hx0 => ?_⟩
  have hx0' : (⟨x, hx⟩ : ξ) ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0' hw
  refine ⟨n, ?_⟩
  have : x / (w : K) ^ n = ((u : ξ) : K) := by
    have h2 : x = ((u : ξ) : K) * (w : K) ^ n := by
      have := congrArg Subtype.val hu; simpa using this
    rw [h2]; field_simp
  rw [this]; exact (isUnitIn_coe_iff ξ _).2 u.isUnit

theorem isBoundaryComponent_of_isDiscreteValuationRing {π : IdealSheaf k K} {ξ : Subalgebra k K} [IsDiscreteValuationRing ξ] (hgood : IsLogRegular π ξ)
    (hπ : π ξ ⊆ nonUnitsIn ξ) : IsBoundaryComponent π ξ := by
  obtain ⟨w, hw, hw0, hwu, hall⟩ := exists_uniformizer (ξ := ξ)
  have hnr : nonUnitsIn ξ ⊆ radicalIn ξ {w} := by
    intro x hx
    by_cases hx0 : x = 0
    · exact ⟨hx.1, 1, by rw [hx0, pow_one]; exact Submodule.zero_mem _⟩
    obtain ⟨n, hn⟩ := hall x hx.1 hx0
    have hn0 : n ≠ 0 := by rintro rfl; rw [pow_zero, div_one] at hn; exact hx.2 hn
    refine ⟨hx.1, 1, mem_spanIn_singleton.2 ⟨x / w ^ n * w ^ (n - 1), mul_mem hn.1 (pow_mem hw _), ?_⟩⟩
    rw [pow_one, mul_assoc, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0)]
    field_simp
  have hwm : w ∈ boundaryMonoid π ξ := ⟨hw, hw0, hπ.trans hnr⟩
  refine ⟨⟨hgood, hnr.trans (radicalIn_mono ?_)⟩, w, hwm, hwu, fun m hm => hall m hm.1 hm.2.1⟩
  rintro _ rfl; exact ⟨⟨hw, hwu⟩, hwm⟩

theorem mem_boundaryMonoid_of_le (hI : IdealSheafProperties k) {V : PointSpace k K} {π : IdealSheaf k K} (hV : IsNormalVariety V) (hπ : IsCoherentIdeal V π)
    {R ξ : Subalgebra k K} (hR : R ∈ V) (hξ : ξ ∈ V) (hle : R ≤ ξ) {m : K} (hm : m ∈ boundaryMonoid π R) : m ∈ boundaryMonoid π ξ := by
  refine ⟨hle hm.1, hm.2.1, ?_⟩
  rw [hI.gen hV hπ hR hξ hle]
  exact spanIn_subset_radicalIn ((hm.2.2).trans (radicalIn_le_of_le hle _))

theorem isOpenSubspace_self (hVr : VarietyProperties k) {V : PointSpace k K} (hV : IsNormalVariety V) : IsOpenSubspace V V :=
  ⟨subset_rfl, fun _ hR => hVr.pt hV hR⟩

theorem isCoherentIdeal_pullback (hI : IdealSheafProperties k) (hVr : VarietyProperties k) {X V : PointSpace k K} {π₀ : IdealSheaf k K} (h : IsGoodLogSetting X π₀ V) :
    IsCoherentIdeal V (pullback X π₀) :=
  (hI.pull_idl h.1 (isOpenSubspace_self hVr h.2.2.1) h.2.2.2.1 h.2.1).1

theorem isChartPoint_of_mem (hVr : VarietyProperties k) {V : PointSpace k K} (hV : IsNormalVariety V) {R : Subalgebra k K} (hR : R ∈ V) : IsChartPoint R := by
  obtain ⟨A, hA, hRA, _⟩ := hVr.pt hV hR; exact ⟨A, hA, hRA⟩

theorem nonneg_of_isUnitIn_div_zpow {π : IdealSheaf k K} {ξ : Subalgebra k K} {g x : K} {j : ℤ} (hg : IsMonomialGenerator π ξ g) (hx : x ∈ ξ)
    (h : IsUnitIn ξ (x / g ^ j)) : 0 ≤ j := by
  by_contra hj
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, j = -((i : ℤ) + 1) := ⟨(-j - 1).toNat, by omega⟩
  have h0 := ne_zero_of_isMonomialGenerator hg
  apply hg.2.1
  refine isUnitIn_of_isUnitIn_pow hg.1.1 (Nat.succ_pos i) (isUnitIn_left_of_isUnitIn_mul (pow_mem hg.1.1 _) hx ?_)
  have : g ^ (i + 1) * x = x / g ^ (-((i : ℤ) + 1)) := by
    rw [zpow_neg, div_inv_eq_mul, mul_comm]; norm_cast
  rw [this]; exact h

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart
