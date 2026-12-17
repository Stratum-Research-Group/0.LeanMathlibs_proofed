import Desingularization.SemistableReduction.LogChartAlgebra.LocalToricStructure
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.CommutativeAlgebraAndCones.RationalCones
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnit_mul {R : Subalgebra k K} {a b : K} (ha : Desingularization.LogRegularModels.IsUnitIn R a) (hb : Desingularization.LogRegularModels.IsUnitIn R b) : Desingularization.LogRegularModels.IsUnitIn R (a * b) :=
  ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact mul_mem ha.2.2 hb.2.2⟩

theorem isUnit_inv {R : Subalgebra k K} {a : K} (ha : Desingularization.LogRegularModels.IsUnitIn R a) : Desingularization.LogRegularModels.IsUnitIn R a⁻¹ :=
  ⟨ha.2.2, inv_ne_zero ha.2.1, by rw [inv_inv]; exact ha.1⟩

theorem isUnit_div {R : Subalgebra k K} {a b : K} (ha : Desingularization.LogRegularModels.IsUnitIn R a) (hb : Desingularization.LogRegularModels.IsUnitIn R b) : Desingularization.LogRegularModels.IsUnitIn R (a / b) := by
  rw [div_eq_mul_inv]; exact isUnit_mul ha (isUnit_inv hb)

theorem isUnit_one (R : Subalgebra k K) : Desingularization.LogRegularModels.IsUnitIn R 1 := ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩

theorem isUnit_pow {R : Subalgebra k K} {a : K} (ha : Desingularization.LogRegularModels.IsUnitIn R a) (n : ℕ) : Desingularization.LogRegularModels.IsUnitIn R (a ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isUnit_one R
  | succ n ih => rw [pow_succ]; exact isUnit_mul ih ha

theorem isUnit_zpow {R : Subalgebra k K} {a : K} (ha : Desingularization.LogRegularModels.IsUnitIn R a) (n : ℤ) : Desingularization.LogRegularModels.IsUnitIn R (a ^ n) := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact isUnit_pow ha n
  | negSucc n => rw [zpow_negSucc]; exact isUnit_inv (isUnit_pow ha _)

theorem isUnit_left_of_isUnit_mul {R : Subalgebra k K} {a b : K} (ha : a ∈ R) (hb : b ∈ R) (h : Desingularization.LogRegularModels.IsUnitIn R (a * b)) : Desingularization.LogRegularModels.IsUnitIn R a := by
  refine ⟨ha, fun h0 => h.2.1 (by rw [h0, zero_mul]), ?_⟩
  have : a⁻¹ = b * (a * b)⁻¹ := by
    have hb0 : b ≠ 0 := fun h0 => h.2.1 (by rw [h0, mul_zero])
    have ha0 : a ≠ 0 := fun h0 => h.2.1 (by rw [h0, zero_mul])
    field_simp
  rw [this]; exact mul_mem hb h.2.2

theorem isUnit_right_of_isUnit_mul {R : Subalgebra k K} {a b : K} (ha : a ∈ R) (hb : b ∈ R) (h : Desingularization.LogRegularModels.IsUnitIn R (a * b)) : Desingularization.LogRegularModels.IsUnitIn R b :=
  isUnit_left_of_isUnit_mul hb ha (by rw [mul_comm]; exact h)

theorem isUnit_of_isUnit_mul_of_isUnit {R : Subalgebra k K} {u x : K} (hu : Desingularization.LogRegularModels.IsUnitIn R u) (h : Desingularization.LogRegularModels.IsUnitIn R (u * x)) : Desingularization.LogRegularModels.IsUnitIn R x := by
  have hu0 := hu.2.1
  have : x = u⁻¹ * (u * x) := by field_simp
  rw [this]; exact isUnit_mul (isUnit_inv hu) h

theorem isUnit_of_le {R S : Subalgebra k K} (h : R ≤ S) {x : K} (hx : Desingularization.LogRegularModels.IsUnitIn R x) : Desingularization.LogRegularModels.IsUnitIn S x :=
  ⟨h hx.1, hx.2.1, h hx.2.2⟩

theorem eq_zero_of_isUnit_zpow_of_not_isUnit {R : Subalgebra k K} {g : K} (hg : g ∈ R) (hgu : ¬ Desingularization.LogRegularModels.IsUnitIn R g) {n : ℤ} (h : Desingularization.LogRegularModels.IsUnitIn R (g ^ n)) :
    n = 0 := by
  by_contra hn
  apply hgu
  have key : ∀ m : ℕ, Desingularization.LogRegularModels.IsUnitIn R (g ^ (m + 1)) → Desingularization.LogRegularModels.IsUnitIn R g := fun m hm =>
    isUnit_left_of_isUnit_mul hg (pow_mem hg m) (by rw [← pow_succ']; exact hm)
  rcases n with n | n
  · rcases n with _ | n
    · exact absurd rfl hn
    · rw [Int.ofNat_eq_natCast, zpow_natCast] at h; exact key n h
  · rw [zpow_negSucc] at h; exact key n (by simpa using isUnit_inv h)

def IsMonomialGenerator (π : Desingularization.LogRegularModels.IdealSheaf k K) (ξ : Subalgebra k K) (g : K) : Prop :=
  g ∈ Desingularization.LogRegularModels.monomials π ξ ∧ ¬ Desingularization.LogRegularModels.IsUnitIn ξ g ∧ ∀ m ∈ Desingularization.LogRegularModels.monomials π ξ, ∃ n : ℕ, Desingularization.LogRegularModels.IsUnitIn ξ (m / g ^ n)

theorem exists_isMonomialGenerator_of_isBoundaryComponent {π : Desingularization.LogRegularModels.IdealSheaf k K} {ξ : Subalgebra k K} (h : IsBoundaryComponent π ξ) : ∃ g, IsMonomialGenerator π ξ g := by
  obtain ⟨_, g, hg, h1, h2⟩ := h; exact ⟨g, hg, h1, h2⟩

theorem ne_zero_of_mem_monomials {π : Desingularization.LogRegularModels.IdealSheaf k K} {ξ : Subalgebra k K} {m : K} (h : m ∈ Desingularization.LogRegularModels.monomials π ξ) : m ≠ 0 := h.2.1

theorem isMonomialGenerator_ne_zero {π : Desingularization.LogRegularModels.IdealSheaf k K} {ξ : Subalgebra k K} {g : K} (hg : IsMonomialGenerator π ξ g) : g ≠ 0 := hg.1.2.1

theorem isUnit_div_of_isMonomialGenerator {π : Desingularization.LogRegularModels.IdealSheaf k K} {ξ : Subalgebra k K} {g g' : K} (hg : IsMonomialGenerator π ξ g) (hg' : IsMonomialGenerator π ξ g') :
    Desingularization.LogRegularModels.IsUnitIn ξ (g' / g) := by
  obtain ⟨a, ha⟩ := hg.2.2 g' hg'.1
  obtain ⟨b, hb⟩ := hg'.2.2 g hg.1
  have h0 := isMonomialGenerator_ne_zero hg; have h0' := isMonomialGenerator_ne_zero hg'
  have hu : Desingularization.LogRegularModels.IsUnitIn ξ (g ^ ((1 : ℤ) - ((a * b : ℕ) : ℤ))) := by
    have : g ^ ((1 : ℤ) - ((a * b : ℕ) : ℤ)) = (g / g' ^ b) * (g' / g ^ a) ^ b := by
      rw [zpow_sub₀ h0, zpow_one, zpow_natCast, div_pow, ← pow_mul, mul_comm a b]
      field_simp
    rw [this]; exact isUnit_mul hb (isUnit_pow ha b)
  have := eq_zero_of_isUnit_zpow_of_not_isUnit hg.1.1 hg.2.1 hu
  have hab : a * b = 1 := by omega
  have ha1 : a = 1 := Nat.eq_one_of_mul_eq_one_right hab
  rw [ha1, pow_one] at ha; exact ha

theorem exponent_eq_of_isMonomialGenerator {π : Desingularization.LogRegularModels.IdealSheaf k K} {ξ : Subalgebra k K} {g g' x : K} {n n' : ℤ} (hg : IsMonomialGenerator π ξ g)
    (hg' : IsMonomialGenerator π ξ g') (h : Desingularization.LogRegularModels.IsUnitIn ξ (x / g ^ n)) (h' : Desingularization.LogRegularModels.IsUnitIn ξ (x / g' ^ n')) : n = n' := by
  have h0 := isMonomialGenerator_ne_zero hg; have h0' := isMonomialGenerator_ne_zero hg'
  have hx : x ≠ 0 := fun hx => h.2.1 (by rw [hx, zero_div])
  have h1 : Desingularization.LogRegularModels.IsUnitIn ξ (x / g ^ n') := by
    have : x / g ^ n' = (x / g' ^ n') * (g' / g) ^ n' := by
      rw [div_zpow]; field_simp
    rw [this]; exact isUnit_mul h' (isUnit_zpow (isUnit_div_of_isMonomialGenerator hg hg') n')
  have h2 : Desingularization.LogRegularModels.IsUnitIn ξ (g ^ (n' - n)) := by
    have : g ^ (n' - n) = (x / g ^ n) / (x / g ^ n') := by
      rw [zpow_sub₀ h0]; field_simp
    rw [this]; exact isUnit_div h h1
  have := eq_zero_of_isUnit_zpow_of_not_isUnit hg.1.1 hg.2.1 h2
  omega

theorem ord_eq_of_isUnit_div_zpow {π : Desingularization.LogRegularModels.IdealSheaf k K} {ξ : Subalgebra k K} {g x : K} {n : ℤ} (hg : IsMonomialGenerator π ξ g)
    (h : Desingularization.LogRegularModels.IsUnitIn ξ (x / g ^ n)) : ord π ξ x = n := by
  have hex : ∃ n : ℤ, ∃ g ∈ Desingularization.LogRegularModels.monomials π ξ, ¬ Desingularization.LogRegularModels.IsUnitIn ξ g ∧ (∀ m ∈ Desingularization.LogRegularModels.monomials π ξ, ∃ n : ℕ, Desingularization.LogRegularModels.IsUnitIn ξ (m / g ^ n)) ∧
      Desingularization.LogRegularModels.IsUnitIn ξ (x / g ^ n) := ⟨n, g, hg.1, hg.2.1, hg.2.2, h⟩
  unfold ord
  rw [dif_pos hex]
  obtain ⟨g', hg'1, hg'2, hg'3, hx⟩ := hex.choose_spec
  exact (exponent_eq_of_isMonomialGenerator hg ⟨hg'1, hg'2, hg'3⟩ h hx).symm

theorem ord_unit_mul {π : Desingularization.LogRegularModels.IdealSheaf k K} {ξ : Subalgebra k K} {u : K} (hu : Desingularization.LogRegularModels.IsUnitIn ξ u) (x : K) :
    ord π ξ (u * x) = ord π ξ x := by
  by_cases hex : ∃ n : ℤ, ∃ g ∈ Desingularization.LogRegularModels.monomials π ξ, ¬ Desingularization.LogRegularModels.IsUnitIn ξ g ∧ (∀ m ∈ Desingularization.LogRegularModels.monomials π ξ, ∃ n : ℕ, Desingularization.LogRegularModels.IsUnitIn ξ (m / g ^ n)) ∧
      Desingularization.LogRegularModels.IsUnitIn ξ (x / g ^ n)
  · obtain ⟨n, g, h1, h2, h3, hx⟩ := hex
    have hg : IsMonomialGenerator π ξ g := ⟨h1, h2, h3⟩
    rw [ord_eq_of_isUnit_div_zpow hg hx, ord_eq_of_isUnit_div_zpow (n := n) hg (by rw [mul_div_assoc]; exact isUnit_mul hu hx)]
  · have hex' : ¬ ∃ n : ℤ, ∃ g ∈ Desingularization.LogRegularModels.monomials π ξ, ¬ Desingularization.LogRegularModels.IsUnitIn ξ g ∧ (∀ m ∈ Desingularization.LogRegularModels.monomials π ξ, ∃ n : ℕ, Desingularization.LogRegularModels.IsUnitIn ξ (m / g ^ n)) ∧
        Desingularization.LogRegularModels.IsUnitIn ξ (u * x / g ^ n) := by
      rintro ⟨n, g, h1, h2, h3, hx⟩
      exact hex ⟨n, g, h1, h2, h3, isUnit_of_isUnit_mul_of_isUnit hu (by rw [← mul_div_assoc]; exact hx)⟩
    unfold ord; rw [dif_neg hex, dif_neg hex']

theorem exists_ord_eq_natCast_of_mem_monomials {π : Desingularization.LogRegularModels.IdealSheaf k K} {ξ : Subalgebra k K} {g m : K} (hg : IsMonomialGenerator π ξ g) (hm : m ∈ Desingularization.LogRegularModels.monomials π ξ) :
    ∃ n : ℕ, Desingularization.LogRegularModels.IsUnitIn ξ (m / g ^ n) ∧ ord π ξ m = n := by
  obtain ⟨n, hn⟩ := hg.2.2 m hm
  exact ⟨n, hn, ord_eq_of_isUnit_div_zpow (n := (n : ℤ)) hg (by rw [zpow_natCast]; exact hn)⟩

theorem ord_properties_of_isBoundaryComponent (K : Type u) [Field K] [Algebra k K] (π : Desingularization.LogRegularModels.IdealSheaf k K) (ξ : Subalgebra k K) (_hp : IsPoint ξ)
    (hc : IsBoundaryComponent π ξ) :
    (∀ m ∈ Desingularization.LogRegularModels.monomials π ξ, ∀ m' ∈ Desingularization.LogRegularModels.monomials π ξ, ord π ξ (m * m') = ord π ξ m + ord π ξ m' ∧
      ord π ξ (m / m') = ord π ξ m - ord π ξ m' ∧ 0 ≤ ord π ξ m ∧ (ord π ξ m = 0 ↔ Desingularization.LogRegularModels.IsUnitIn ξ m)) ∧
    ∀ u, Desingularization.LogRegularModels.IsUnitIn ξ u → ∀ x, ord π ξ (u * x) = ord π ξ x := by
  refine ⟨fun m hm m' hm' => ?_, fun u hu x => ord_unit_mul hu x⟩
  obtain ⟨g, hg⟩ := exists_isMonomialGenerator_of_isBoundaryComponent hc
  have h0 := isMonomialGenerator_ne_zero hg
  obtain ⟨n, hn, hon⟩ := exists_ord_eq_natCast_of_mem_monomials hg hm
  obtain ⟨n', hn', hon'⟩ := exists_ord_eq_natCast_of_mem_monomials hg hm'
  rw [hon, hon']
  refine ⟨ord_eq_of_isUnit_div_zpow hg (n := (n : ℤ) + n') ?_, ord_eq_of_isUnit_div_zpow hg (n := (n : ℤ) - n') ?_, by omega, ?_⟩
  · have : m * m' / g ^ ((n : ℤ) + n') = (m / g ^ n) * (m' / g ^ n') := by
      rw [zpow_add₀ h0, zpow_natCast, zpow_natCast]; field_simp
    rw [this]; exact isUnit_mul hn hn'
  · have hm0 := ne_zero_of_mem_monomials hm'
    have : m / m' / g ^ ((n : ℤ) - n') = (m / g ^ n) / (m' / g ^ n') := by
      rw [zpow_sub₀ h0, zpow_natCast, zpow_natCast]; field_simp
    rw [this]; exact isUnit_div hn hn'
  · constructor
    · intro h; have : n = 0 := by exact_mod_cast h
      rw [this, pow_zero, div_one] at hn; exact hn
    · intro h; have := ord_eq_of_isUnit_div_zpow (n := 0) hg (by rw [zpow_zero, div_one]; exact h)
      rw [hon] at this; exact_mod_cast this

end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators
