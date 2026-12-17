import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.LogRegularGaussCenters
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrataFiniteness
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_mono {A B : Subalgebra k K} (h : A ≤ B) {S : Set K} : spanIn A S ⊆ spanIn B S := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x x' _ _ h1 h2 => exact Submodule.add_mem _ h1 h2
  | smul a x _ h1 =>
    have := Submodule.smul_mem (Submodule.span B S) (⟨a, h a.2⟩ : B) h1
    simpa [Subalgebra.smul_def, spanIn] using this

theorem mem_spanIn_singleton {R : Subalgebra k K} {x y : K} : x ∈ spanIn R {y} ↔ ∃ a ∈ R, x = a * y := by
  simp only [spanIn, SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, a.2, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, ha⟩, rfl⟩

theorem mul_mem_spanIn {R : Subalgebra k K} {S : Set K} {a x : K} (ha : a ∈ R) (hx : x ∈ spanIn R S) :
    a * x ∈ spanIn R S := by
  have := Submodule.smul_mem (Submodule.span R S) (⟨a, ha⟩ : R) hx
  simpa [Subalgebra.smul_def, spanIn] using this

theorem spanIn_singleton_subset {R : Subalgebra k K} {S : Set K} {x : K} (hx : x ∈ spanIn R S) : spanIn R {x} ⊆ spanIn R S := by
  intro z hz
  obtain ⟨a, ha, rfl⟩ := mem_spanIn_singleton.1 hz
  exact mul_mem_spanIn ha hx

theorem mem_spanIn_of_mem {R : Subalgebra k K} {S : Set K} {x : K} (hx : x ∈ S) : x ∈ spanIn R S :=
  Submodule.subset_span hx

theorem mul_mem_nonUnitsIn {ξ : Subalgebra k K} {a x : K} (ha : a ∈ ξ) (hx : x ∈ nonUnitsIn ξ) : a * x ∈ nonUnitsIn ξ := by
  refine ⟨ξ.mul_mem ha hx.1, fun hu => hx.2 ⟨hx.1, ?_, ?_⟩⟩
  · rintro rfl; exact hu.2.1 (mul_zero a)
  · have hx0 : x ≠ 0 := by rintro rfl; exact hu.2.1 (mul_zero a)
    have : x⁻¹ = a * (a * x)⁻¹ := by
      have ha0 : a ≠ 0 := by rintro rfl; exact hu.2.1 (zero_mul x)
      field_simp
    rw [this]; exact ξ.mul_mem ha hu.2.2

theorem spanIn_subset_nonUnitsIn (hB : SubalgebraSpecProperties k) {ξ : Subalgebra k K} (hξ : IsLocalSubalgebra ξ) {T : Set K} (hT : T ⊆ nonUnitsIn ξ) :
    spanIn ξ T ⊆ nonUnitsIn ξ := by
  rw [← hB.nonU_add hξ]; exact Submodule.span_mono hT

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_one (R : Subalgebra k K) : IsUnitIn R (1 : K) := ⟨R.one_mem, one_ne_zero, by simp⟩

theorem isUnitIn_pow {R : Subalgebra k K} {a : K} (ha : IsUnitIn R a) : ∀ n : ℕ, IsUnitIn R (a ^ n)
  | 0 => by simpa using isUnitIn_one R
  | n + 1 => by rw [pow_succ]; exact isUnitIn_mul (isUnitIn_pow ha n) ha

theorem mem_nonUnitsIn_of_pow_mem {ξ : Subalgebra k K} {x : K} (hx : x ∈ ξ) {n : ℕ} (h : x ^ n ∈ nonUnitsIn ξ) : x ∈ nonUnitsIn ξ :=
  ⟨hx, fun hu => h.2 (isUnitIn_pow hu n)⟩

theorem isUnitIn_prod {R : Subalgebra k K} {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, IsUnitIn R (f i)) :
    IsUnitIn R (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isUnitIn_one R
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isUnitIn_mul (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem exists_mem_nonUnitsIn_of_prod_mem {ξ : Subalgebra k K} {ι : Type*} [Fintype ι] (f : ι → K) (hf : ∀ i, f i ∈ ξ)
    (h : (∏ i, f i) ∈ nonUnitsIn ξ) : ∃ i, f i ∈ nonUnitsIn ξ := by
  by_contra hn
  push Not at hn
  exact h.2 (isUnitIn_prod _ _ fun i _ => by_contra fun hu => hn i ⟨hf i, hu⟩)

theorem mem_nonUnitsIn_of_le {ξ ζ : Subalgebra k K} (h : ξ ≤ ζ) {x : K} (hx : x ∈ ξ) (hn : x ∈ nonUnitsIn ζ) : x ∈ nonUnitsIn ξ :=
  ⟨hx, fun hu => hn.2 ⟨h hu.1, hu.2.1, h hu.2.2⟩⟩

theorem isUnitIn_of_le {ξ ζ : Subalgebra k K} (h : ξ ≤ ζ) {x : K} (hx : IsUnitIn ξ x) : IsUnitIn ζ x :=
  ⟨h hx.1, hx.2.1, h hx.2.2⟩

theorem mem_nonUnitsIn_of_mem_radicalIn (hB : SubalgebraSpecProperties k) {ξ ζ : Subalgebra k K} (hζ : IsLocalSubalgebra ζ) (h : ξ ≤ ζ) {x y : K}
    (hx : x ∈ radicalIn ξ {y}) (hy : y ∈ nonUnitsIn ζ) : x ∈ nonUnitsIn ζ := by
  obtain ⟨hxξ, n, hn⟩ := hx
  refine mem_nonUnitsIn_of_pow_mem (h hxξ) (n := n) ?_
  exact spanIn_subset_nonUnitsIn hB hζ (by rintro _ rfl; exact hy) (spanIn_mono h hn)

theorem mem_nonUnitsIn_of_mem_spanIn (hB : SubalgebraSpecProperties k) {ξ ζ : Subalgebra k K} (hζ : IsLocalSubalgebra ζ) (h : ξ ≤ ζ) {x y : K}
    (hx : x ∈ spanIn ξ {y}) (hy : y ∈ nonUnitsIn ζ) : x ∈ nonUnitsIn ζ :=
  spanIn_subset_nonUnitsIn hB hζ (by rintro _ rfl; exact hy) (spanIn_mono h hx)

theorem le_of_forall_mem_nonUnitsIn (hB : SubalgebraSpecProperties k) {R ξ ζ : Subalgebra k K} (hξ : ξ ∈ spec R) (hζ : ζ ∈ spec R)
    (h : ∀ x ∈ R, x ∈ nonUnitsIn ζ → x ∈ nonUnitsIn ξ) : ξ ≤ ζ := by
  have hRζ : R ≤ ζ := (hB.spec_iff.1 hζ).2.1
  intro x hx
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := (hB.spec_iff.1 hξ).2.2 x hx
  have hbζ : IsUnitIn ζ b := by
    by_contra hn
    exact (h b hb ⟨hRζ hb, hn⟩).2 hbu
  rw [div_eq_mul_inv]; exact ζ.mul_mem (hRζ ha) hbζ.2.2

theorem eq_of_mem_spec_of_dominates (hB : SubalgebraSpecProperties k) {ξ ζ : Subalgebra k K} (hξ : IsLocalSubalgebra ξ) (hζ : ζ ∈ spec ξ) (hd : Dominates ζ ξ) :
    ζ = ξ := by
  have hζl : IsLocalSubalgebra ζ := (hB.spec_iff.1 hζ).1
  obtain ⟨R, -, huniq⟩ := hB.centre hζl (hB.spec_iff.1 hζ).2.1
  exact (huniq ζ ⟨hζ, ⟨le_rfl, subset_rfl⟩⟩).trans (huniq ξ ⟨hB.self hξ, hd⟩).symm

theorem mem_spanIn_of_mem_nonUnitsIn (hB : SubalgebraSpecProperties k) {R ξ ζ : Subalgebra k K} (hξ : ξ ∈ spec R) (hξζ : ξ ≤ ζ) {T : Set K}
    (hT : ∀ x ∈ R, x ∈ nonUnitsIn ζ → x ∈ spanIn R T) {x : K} (hx : x ∈ ξ) (hn : x ∈ nonUnitsIn ζ) : x ∈ spanIn ξ T := by
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := (hB.spec_iff.1 hξ).2.2 x hx
  have hRξ : R ≤ ξ := (hB.spec_iff.1 hξ).2.1
  have hab : a = b * (a / b) := by field_simp [hbu.2.1]
  have haN : a ∈ nonUnitsIn ζ := by rw [hab]; exact mul_mem_nonUnitsIn (hξζ (hRξ hb)) hn
  have : a / b = b⁻¹ * a := by rw [div_eq_inv_mul]
  rw [this]; exact mul_mem_spanIn hbu.2.2 (spanIn_mono hRξ (hT a ha haN))

structure BoundaryComponents (ξ : Subalgebra k K) {ι : Type*} (a : ι → K) (Z : ι → Subalgebra k K) : Prop where
  le : ∀ i, ξ ≤ Z i
  loc : ∀ i, IsLocalSubalgebra (Z i)
  mem : ∀ i, a i ∈ ξ
  non : ∀ i, a i ∈ nonUnitsIn (Z i)
  unit : ∀ i i', i' ≠ i → IsUnitIn (Z i) (a i')
  gen : ∀ i x, x ∈ ξ → x ∈ nonUnitsIn (Z i) → x ∈ spanIn ξ {a i}

theorem exists_equiv_spanIn_singleton_eq (hB : SubalgebraSpecProperties k) {ξ : Subalgebra k K} {ι κ : Type*} {a : ι → K} {b : κ → K}
    {Z : ι → Subalgebra k K} {Z' : κ → Subalgebra k K} (ha : BoundaryComponents ξ a Z) (hb : BoundaryComponents ξ b Z')
    (h1 : ∀ j, ∃ i, a i ∈ nonUnitsIn (Z' j)) (h2 : ∀ i, ∃ j, b j ∈ nonUnitsIn (Z i)) :
    ∃ f : κ ≃ ι, ∀ j, spanIn ξ {b j} = spanIn ξ {a (f j)} := by
  classical
  choose F hF using h1
  choose G hG using h2
  have k1 : ∀ j, a (F j) ∈ spanIn ξ {b j} := fun j => hb.gen j _ (ha.mem _) (hF j)
  have k2 : ∀ i, b (G i) ∈ spanIn ξ {a i} := fun i => ha.gen i _ (hb.mem _) (hG i)
  have gf : ∀ j, G (F j) = j := by
    intro j; by_contra hne
    have : b (G (F j)) ∈ nonUnitsIn (Z' j) :=
      mem_nonUnitsIn_of_mem_spanIn hB (hb.loc j) (hb.le j) (spanIn_singleton_subset (k1 j) (k2 (F j))) (hb.non j)
    exact this.2 (hb.unit j _ hne)
  have fg : ∀ i, F (G i) = i := by
    intro i; by_contra hne
    have : a (F (G i)) ∈ nonUnitsIn (Z i) :=
      mem_nonUnitsIn_of_mem_spanIn hB (ha.loc i) (ha.le i) (spanIn_singleton_subset (k2 i) (k1 (G i))) (ha.non i)
    exact this.2 (ha.unit i _ hne)
  refine ⟨⟨F, G, gf, fg⟩, fun j => Set.Subset.antisymm (spanIn_singleton_subset ?_) (spanIn_singleton_subset (k1 j))⟩
  have := k2 (F j); rwa [gf j] at this
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrataFiniteness
