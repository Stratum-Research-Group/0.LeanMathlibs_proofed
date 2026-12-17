import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartMonomials
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution

universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

noncomputable def changeCoordinates {r : ℕ} (e : Fin r → Kˣ) (f : (Fin r → ℤ) ≃+ (Fin r → ℤ)) : Fin r → Kˣ :=
  fun i => ∏ j, e j ^ (f.symm (Pi.single i 1)) j

lemma addEquiv_symm_apply_eq_sum_single {r : ℕ} (f : (Fin r → ℤ) ≃+ (Fin r → ℤ)) (b : Fin r → ℤ) (j : Fin r) :
    f.symm b j = ∑ i, b i * f.symm (Pi.single i 1) j := by
  have hb : b = ∑ i, b i • (Pi.single i (1 : ℤ) : Fin r → ℤ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hb]
  rw [map_sum]
  simp only [map_zsmul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

lemma zpow_sum {G ι : Type*} [CommGroup G] (a : G) (s : Finset ι) (g : ι → ℤ) :
    a ^ (∑ i ∈ s, g i) = ∏ i ∈ s, a ^ g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add, ih]

lemma prod_changeCoordinates_zpow {r : ℕ} (e : Fin r → Kˣ) (f : (Fin r → ℤ) ≃+ (Fin r → ℤ)) (b : Fin r → ℤ) :
    (∏ i, changeCoordinates e f i ^ b i : Kˣ) = ∏ j, e j ^ (f.symm b) j := by
  simp only [changeCoordinates, ← Finset.prod_zpow, ← zpow_mul]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← zpow_sum, addEquiv_symm_apply_eq_sum_single f b j]
  congr 1
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem isSncAt_of_monoid_addEquiv_orthant {π : IdealSheaf k K} {R : Subalgebra k K} (C : LogCoordinates R (π R))
    (f : (Fin C.r → ℤ) ≃+ (Fin C.r → ℤ)) (hf : ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ f a i) : IsSncAt π R := by
  classical
  let Q' : AddSubmonoid (Fin C.r → ℤ) := C.Q.map f.toAddMonoidHom
  have hQ' : ∀ a, a ∈ Q' ↔ f.symm a ∈ C.Q := by
    intro a; constructor
    · rintro ⟨b, hb, rfl⟩; simpa using hb
    · intro h; exact ⟨f.symm a, h, by simp⟩
  have hm : ∀ b, ((∏ i, changeCoordinates C.e f i ^ b i : Kˣ) : K) = ((∏ i, C.e i ^ (f.symm b) i : Kˣ) : K) :=
    fun b => by rw [prod_changeCoordinates_zpow]
  have hne : ∀ a : Fin C.r → ℤ, a ≠ 0 ↔ f.symm a ≠ 0 := fun a => by
    constructor
    · intro h h'; exact h (by simpa using congrArg f h')
    · intro h h'; exact h (by rw [h', map_zero])
  have hset : {x | ∃ a ∈ Q', a ≠ 0 ∧ x = ((∏ i, changeCoordinates C.e f i ^ a i : Kˣ) : K)} =
      {x | ∃ a ∈ C.Q, a ≠ 0 ∧ x = ((∏ i, C.e i ^ a i : Kˣ) : K)} := by
    ext x; constructor
    · rintro ⟨a, ha, ha0, rfl⟩; exact ⟨f.symm a, (hQ' a).1 ha, (hne a).1 ha0, hm a⟩
    · rintro ⟨a, ha, ha0, rfl⟩
      refine ⟨f a, (hQ' _).2 (by simpa using ha), (hne _).2 (by simpa using ha0), ?_⟩
      rw [hm]; simp
  have hideal : nonUnitMonomialIdeal R (changeCoordinates C.e f) Q' = nonUnitMonomialIdeal R C.e C.Q := by
    unfold nonUnitMonomialIdeal; congr 1; ext x
    constructor
    · rintro ⟨a, ha, ha0, hx⟩; exact ⟨f.symm a, (hQ' a).1 ha, (hne a).1 ha0, hx.trans (hm a)⟩
    · rintro ⟨a, ha, ha0, hx⟩
      refine ⟨f a, (hQ' _).2 (by simpa using ha), (hne _).2 (by simpa using ha0), ?_⟩
      rw [hx, hm]; simp
  refine ⟨⟨C.r, C.c, changeCoordinates C.e f, Q', C.y, C.fg.map _, ?_, ?_, ?_, C.yR, ?_, ?_, C.dim, ?_, ?_, ?_⟩, ?_⟩
  · intro a n hn h
    exact (hQ' a).2 (C.sat (f.symm a) n hn (by rw [← map_nsmul]; exact (hQ' _).1 h))
  · rw [eq_top_iff]
    intro a _
    have h1 : f.symm a ∈ AddSubgroup.closure (C.Q : Set (Fin C.r → ℤ)) := by rw [C.gen]; trivial
    have h2 : ∀ x ∈ AddSubgroup.closure (C.Q : Set (Fin C.r → ℤ)),
        f x ∈ AddSubgroup.closure (Q' : Set (Fin C.r → ℤ)) := by
      intro x hx
      induction hx using AddSubgroup.closure_induction with
      | mem x hx => exact AddSubgroup.subset_closure ((hQ' _).2 (by simpa using hx))
      | zero => rw [map_zero]; exact AddSubgroup.zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact AddSubgroup.add_mem _ hx hy
      | neg x _ hx => rw [map_neg]; exact AddSubgroup.neg_mem _ hx
    simpa using h2 _ h1
  · intro a ha; rw [hm]; exact C.mem _ ((hQ' a).1 ha)
  · rw [hset]; exact C.maxl
  · rw [hideal]; exact C.dimq
  · intro m hmR hm0 hrad
    obtain ⟨a, ha, u, hu, rfl⟩ := C.mono m hmR hm0 hrad
    refine ⟨f a, (hQ' _).2 (by simpa using ha), u, hu, ?_⟩
    rw [hm]; simp
  · intro a ha b hb u hu h
    rw [hm, hm] at h
    exact f.symm.injective (C.inj _ ((hQ' a).1 ha) _ ((hQ' b).1 hb) u hu h)
  · obtain ⟨a₀, ha₀, hdom, hrad⟩ := C.bdry
    refine ⟨f a₀, (hQ' _).2 (by simpa using ha₀), fun a ha => ?_, ?_⟩
    · obtain ⟨n, hn⟩ := hdom _ ((hQ' a).1 ha)
      exact ⟨n, (hQ' _).2 (by rw [map_sub, map_nsmul, AddEquiv.symm_apply_apply]; exact hn)⟩
    · rw [hm]; simpa using hrad
  · intro a
    show a ∈ Q' ↔ _
    rw [hQ', hf]; simp

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart
