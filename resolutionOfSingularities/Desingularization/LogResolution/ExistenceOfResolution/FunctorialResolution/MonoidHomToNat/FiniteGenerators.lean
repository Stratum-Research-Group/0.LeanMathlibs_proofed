import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.Defs
import Mathlib.GroupTheory.Finiteness
import Mathlib.Order.WellQuasiOrder
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidHomToNat.FiniteGenerators
universe u

section

section

variable {M : Type u} [CommMonoid M]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidHomToNat.toAdd_prod_pow_apply {ι : Type*} (s : Finset ι) (g : ι → (M →* Multiplicative ℕ)) (n : ι → ℕ) (a : M) :
    Multiplicative.toAdd ((∏ i ∈ s, g i ^ n i) a) = ∑ i ∈ s, n i * Multiplicative.toAdd (g i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, MonoidHom.mul_apply, toAdd_mul, ih]
    simp [toAdd_pow]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidHomToNat.toAdd_apply_prod_pow {ι : Type*} (s : Finset ι) (x : ι → M) (n : ι → ℕ) (u : M →* Multiplicative ℕ) :
    Multiplicative.toAdd (u (∏ i ∈ s, x i ^ n i)) = ∑ i ∈ s, n i * Multiplicative.toAdd (u (x i)) := by
  rw [map_prod, toAdd_prod]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_pow, toAdd_pow, smul_eq_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidHomToNat.exists_finset_generators (hM : Monoid.FG M) :
    ∃ t : Finset M, ∀ m : M, ∃ x : t → ℕ, (∏ a : t, (a : M) ^ x a) = m := by
  obtain ⟨t, ht⟩ := Monoid.isMulFG_iff.1 hM
  refine ⟨t, fun m => ?_⟩
  have hm : m ∈ Submonoid.closure (↑t : Set M) := by rw [ht]; trivial
  obtain ⟨f, -, hf⟩ := Submonoid.mem_closure_finset.1 hm
  refine ⟨fun a => f a, ?_⟩
  rw [← hf, ← Finset.prod_coe_sort t]

end

section

variable {M : Type u} [CommMonoid M]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidHomToNat.exists_finite_generators_of_fg (hM : Monoid.FG M) :
    ∃ (ι : Type u) (_ : Fintype ι) (g : ι → (M →* Multiplicative ℕ)),
      ∀ u : M →* Multiplicative ℕ, ∃ n : ι → ℕ, u = ∏ i, g i ^ n i := by
  classical
  obtain ⟨t, ht⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidHomToNat.exists_finset_generators hM
  let Φ : (M →* Multiplicative ℕ) → (t → ℕ) := fun u a => Multiplicative.toAdd (u (a : M))
  have hΦv : ∀ (u : M →* Multiplicative ℕ) (x : t → ℕ),
      Multiplicative.toAdd (u (∏ a : t, (a : M) ^ x a)) = ∑ a : t, x a * Φ u a := fun u x =>
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidHomToNat.toAdd_apply_prod_pow _ _ _ u
  have hinj : Function.Injective Φ := by
    intro u v h
    ext m
    obtain ⟨x, rfl⟩ := ht m
    have h1 := hΦv u x
    have h2 := hΦv v x
    rw [h] at h1
    exact Multiplicative.toAdd.injective (h1.trans h2.symm)
  let P : AddSubmonoid (t → ℕ) :=
    { carrier := Set.range Φ
      add_mem' := by
        rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
        exact ⟨u * v, by funext a; simp [Φ]⟩
      zero_mem' := ⟨1, by funext a; simp [Φ]⟩ }
  have hsub : ∀ x ∈ P, ∀ y, x + y ∈ P → y ∈ P := by
    rintro _ ⟨v, rfl⟩ y ⟨u, hu⟩
    have hle : ∀ m : M, Multiplicative.toAdd (v m) ≤ Multiplicative.toAdd (u m) := by
      intro m
      obtain ⟨x, rfl⟩ := ht m
      rw [hΦv, hΦv, hu]
      refine Finset.sum_le_sum fun a _ => Nat.mul_le_mul_left _ ?_
      simp
    let w : M →* Multiplicative ℕ :=
      { toFun := fun m => Multiplicative.ofAdd (Multiplicative.toAdd (u m) - Multiplicative.toAdd (v m))
        map_one' := by simp
        map_mul' := by
          intro a b
          have ha := hle a
          have hb := hle b
          simp only [map_mul, toAdd_mul]
          rw [← ofAdd_add]
          congr 1
          omega }
    refine ⟨w, ?_⟩
    funext a
    have := congrFun hu a
    simp only [Pi.add_apply] at this
    show Multiplicative.toAdd (Multiplicative.ofAdd _) = y a
    simp only [toAdd_ofAdd]
    change Multiplicative.toAdd (u a) - Φ v a = y a
    change Φ u a - Φ v a = y a
    omega
  obtain ⟨T, hT⟩ := AddSubmonoid.isAddFG_iff.1 (AddSubmonoid.fg_of_subtractive hsub)
  have hTP : ∀ τ ∈ T, ∃ v, Φ v = τ := by
    intro τ hτ
    have : τ ∈ P := by rw [← hT]; exact AddSubmonoid.subset_closure hτ
    exact this
  choose pre hpre using hTP
  refine ⟨T, inferInstance, fun τ => pre τ.1 τ.2, fun u => ?_⟩
  have hu : Φ u ∈ AddSubmonoid.closure (↑T : Set (t → ℕ)) := by rw [hT]; exact ⟨u, rfl⟩
  obtain ⟨f, -, hf⟩ := AddSubmonoid.mem_closure_finset.1 hu
  refine ⟨fun τ => f τ.1, hinj ?_⟩
  rw [← hf]
  funext a
  symm
  show Multiplicative.toAdd ((∏ τ : T, pre τ.1 τ.2 ^ f τ.1) (a : M)) = _
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidHomToNat.toAdd_prod_pow_apply, Finset.sum_apply, ← Finset.sum_coe_sort T]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Pi.smul_apply, smul_eq_mul]
  congr 1
  exact congrFun (hpre τ.1 τ.2) a

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidHomToNat.FiniteGenerators
