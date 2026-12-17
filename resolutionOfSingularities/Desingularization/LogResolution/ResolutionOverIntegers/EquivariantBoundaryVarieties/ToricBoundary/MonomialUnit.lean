import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FaceOfMonoid
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart
universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

section
variable {r : ℕ} (e : Fin r → Kˣ)

def monomialUnit (a : Fin r → ℤ) : Kˣ := ∏ i, e i ^ a i

theorem unitMonomial_eq_monomialUnit (a : Fin r → ℤ) : unitMonomial e a = (monomialUnit e a : K) := rfl

theorem monomialUnit_zero : monomialUnit e 0 = 1 := by simp [monomialUnit]

theorem monomialUnit_add (a b : Fin r → ℤ) : monomialUnit e (a + b) = monomialUnit e a * monomialUnit e b := by
  unfold monomialUnit
  rw [← Finset.prod_mul_distrib]
  congr 1
  ext1 i
  rw [Pi.add_apply, zpow_add]

theorem monomialUnit_neg (a : Fin r → ℤ) : monomialUnit e (-a) = (monomialUnit e a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← monomialUnit_add, neg_add_cancel, monomialUnit_zero]

theorem monomialUnit_sub (a b : Fin r → ℤ) : monomialUnit e (a - b) = monomialUnit e a * (monomialUnit e b)⁻¹ := by
  rw [sub_eq_add_neg, monomialUnit_add, monomialUnit_neg]

theorem monomialUnit_zsmul (n : ℤ) (a : Fin r → ℤ) : monomialUnit e (n • a) = monomialUnit e a ^ n := by
  unfold monomialUnit
  rw [← Finset.prod_zpow]
  congr 1
  ext1 i
  rw [Pi.smul_apply, smul_eq_mul, mul_comm, zpow_mul]

theorem monomialUnit_nsmul (n : ℕ) (a : Fin r → ℤ) : monomialUnit e (n • a) = monomialUnit e a ^ n := by
  rw [← natCast_zsmul, monomialUnit_zsmul, zpow_natCast]

theorem monomialUnit_sum {ι : Type*} (t : Finset ι) (f : ι → Fin r → ℤ) : monomialUnit e (∑ i ∈ t, f i) = ∏ i ∈ t, monomialUnit e (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [monomialUnit_zero]
  | insert j t hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, monomialUnit_add, ih]

theorem unitMonomial_add (a b : Fin r → ℤ) : unitMonomial e (a + b) = unitMonomial e a * unitMonomial e b := by
  simp only [unitMonomial_eq_monomialUnit, monomialUnit_add, Units.val_mul]

theorem unitMonomial_nsmul (n : ℕ) (a : Fin r → ℤ) : unitMonomial e (n • a) = unitMonomial e a ^ n := by
  simp only [unitMonomial_eq_monomialUnit, monomialUnit_nsmul, Units.val_pow_eq_pow_val]

def pulledMonomials {r' : ℕ} (s : (Fin r' → ℤ) →+ (Fin r → ℤ)) : Fin r' → Kˣ := fun i => monomialUnit e (s (Pi.single i 1))

theorem unitMonomial_pulledMonomials {r' : ℕ} (s : (Fin r' → ℤ) →+ (Fin r → ℤ)) (a : Fin r' → ℤ) :
    unitMonomial (pulledMonomials e s) a = unitMonomial e (s a) := by
  have ha : a = ∑ i, a i • (Pi.single i (1 : ℤ) : Fin r' → ℤ) := by
    ext j
    simp [Pi.single_apply]
  have h2 : monomialUnit e (s a) = ∏ i, monomialUnit e (s (Pi.single i 1)) ^ a i := by
    conv_lhs => rw [ha]
    rw [map_sum, monomialUnit_sum]
    congr 1
    ext1 i
    rw [map_zsmul, monomialUnit_zsmul]
  rw [unitMonomial_eq_monomialUnit, unitMonomial_eq_monomialUnit, h2]
  rfl
end

section
variable (R : Subalgebra k K)

theorem isUnitIn_mul {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_inv {a : K} (ha : IsUnitIn R a) : IsUnitIn R a⁻¹ :=
  ⟨ha.2.2, inv_ne_zero ha.2.1, by rw [inv_inv]; exact ha.1⟩

theorem isUnitIn_left_of_mul {a b : K} (ha : a ∈ R) (hb : b ∈ R) (h : IsUnitIn R (a * b)) : IsUnitIn R a := by
  have ha0 : a ≠ 0 := left_ne_zero_of_mul h.2.1
  have hb0 : b ≠ 0 := right_ne_zero_of_mul h.2.1
  refine ⟨ha, ha0, ?_⟩
  have : a⁻¹ = b * (a * b)⁻¹ := by field_simp
  rw [this]
  exact R.mul_mem hb h.2.2

theorem mul_mem_spanIn {u y : K} {Y : Set K} (hu : u ∈ R) (hy : y ∈ Y) : u * y ∈ spanIn R Y := by
  have : u * y = (⟨u, hu⟩ : R) • y := rfl
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hy)

theorem spanIn_subset_of_forall_mem {X Y : Set K} (h : ∀ x ∈ X, x ∈ spanIn R Y) : spanIn R X ⊆ spanIn R Y := by
  unfold spanIn
  exact Submodule.span_le.2 h

theorem spanIn_unit_mul {u x : K} (hu : IsUnitIn R u) : spanIn R {u * x} = spanIn R {x} := by
  apply Set.Subset.antisymm
  · apply spanIn_subset_of_forall_mem
    rintro _ rfl
    exact mul_mem_spanIn R hu.1 rfl
  · apply spanIn_subset_of_forall_mem
    intro y hy
    rw [Set.mem_singleton_iff.1 hy]
    have : x = u⁻¹ * (u * x) := by field_simp [hu.2.1]
    have h := mul_mem_spanIn R hu.2.2 (Set.mem_singleton (u * x))
    rwa [← this] at h

theorem radicalIn_unit_mul {u x : K} (hu : IsUnitIn R u) : radicalIn R {u * x} = radicalIn R {x} := by
  unfold radicalIn
  rw [spanIn_unit_mul R hu]

theorem mem_spanIn_iff_mem_ideal_span {S : Set K} (hS : S ⊆ R) (x : R) :
    (x : K) ∈ spanIn R S ↔ x ∈ Ideal.span {y : R | (y : K) ∈ S} := by
  constructor
  · intro hx
    have key : ∀ z ∈ Submodule.span R S, ∃ y ∈ Ideal.span {y : R | (y : K) ∈ S}, (y : K) = z := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz => exact ⟨⟨z, hS hz⟩, Ideal.subset_span hz, rfl⟩
      | zero => exact ⟨0, Ideal.zero_mem _, rfl⟩
      | add z w _ _ hz hw =>
        obtain ⟨a, ha, rfl⟩ := hz
        obtain ⟨b, hb, rfl⟩ := hw
        exact ⟨a + b, Ideal.add_mem _ ha hb, rfl⟩
      | smul c z _ hz =>
        obtain ⟨a, ha, rfl⟩ := hz
        exact ⟨c * a, Ideal.mul_mem_left _ _ ha, rfl⟩
    obtain ⟨y, hy, hyx⟩ := key _ hx
    rwa [Subtype.ext hyx] at hy
  · intro hx
    induction hx using Submodule.span_induction with
    | mem z hz => exact Submodule.subset_span hz
    | zero => exact Submodule.zero_mem _
    | add z w _ _ hz hw => exact Submodule.add_mem _ hz hw
    | smul c z _ hz => exact Submodule.smul_mem _ c hz

theorem exists_pow_div_mem_of_mem_radicalIn {π : Set K} {m x : K} (hm : m ∈ R) (hm0 : m ≠ 0) (hπ : π ⊆ radicalIn R {m}) (hx : x ∈ radicalIn R π) :
    ∃ N : ℕ, x ^ N / m ∈ R := by
  have hπR : π ⊆ R := fun y hy => (hπ hy).1
  set m' : R := ⟨m, hm⟩
  have hsing : ∀ y : R, (y : K) ∈ spanIn R {m} ↔ y ∈ Ideal.span {m'} := by
    intro y
    rw [mem_spanIn_iff_mem_ideal_span R (Set.singleton_subset_iff.2 hm)]
    have : {y : R | (y : K) ∈ ({m} : Set K)} = {m'} := by
      ext y
      simp [m', Subtype.ext_iff]
    rw [this]
  have hle : Ideal.span {y : R | (y : K) ∈ π} ≤ (Ideal.span {m'}).radical := by
    rw [Ideal.span_le]
    intro y hy
    obtain ⟨j, hj⟩ := (hπ hy).2
    exact ⟨j, (hsing (y ^ j)).1 (by simpa using hj)⟩
  obtain ⟨hxR, n, hn⟩ := hx
  set x' : R := ⟨x, hxR⟩
  have h1 : x' ^ n ∈ Ideal.span {y : R | (y : K) ∈ π} :=
    (mem_spanIn_iff_mem_ideal_span R hπR (x' ^ n)).1 (by simpa using hn)
  have h3 : x' ∈ (Ideal.span {m'}).radical := by
    have := Ideal.mem_radical_of_pow_mem (hle h1)
    exact this
  obtain ⟨N, hN⟩ := h3
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hN
  refine ⟨N, ?_⟩
  have : x ^ N / m = (a : K) := by
    have h2 := congrArg (fun z : R => (z : K)) ha
    simp only [Subalgebra.coe_mul, SubmonoidClass.coe_pow, m', x'] at h2
    rw [div_eq_iff hm0, ← h2]
  rw [this]
  exact a.2
end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit
