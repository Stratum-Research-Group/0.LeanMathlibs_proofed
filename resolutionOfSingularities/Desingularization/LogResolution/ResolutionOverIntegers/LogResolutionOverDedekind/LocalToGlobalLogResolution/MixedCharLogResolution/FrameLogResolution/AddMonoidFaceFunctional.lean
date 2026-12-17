import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricFaceDuality
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.IntegralClosureExponents
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.FarkasDuality
open Classical

section
variable {n m : ℕ} (g : Fin m → Fin n → ℤ) (F : Set (Fin n → ℤ))
  (hFQ : F ⊆ AddSubmonoid.closure (Set.range g)) (h0 : (0 : Fin n → ℤ) ∈ F)
  (hface : ∀ a ∈ AddSubmonoid.closure (Set.range g), ∀ b ∈ AddSubmonoid.closure (Set.range g),
    a + b ∈ F ↔ a ∈ F ∧ b ∈ F)
  (hsat : ∀ a, ∀ N : ℕ, 0 < N → N • a ∈ AddSubmonoid.closure (Set.range g) →
      a ∈ AddSubmonoid.closure (Set.range g))
include hFQ h0 hface hsat

theorem exists_addMonoidHom_nonneg_pos_off_face : ∃ mu : (Fin n → ℤ) →+ ℤ, (∀ q ∈ AddSubmonoid.closure (Set.range g), 0 ≤ mu q) ∧
    (∀ q ∈ F, mu q = 0) ∧ (∀ q ∈ AddSubmonoid.closure (Set.range g), q ∉ F → 0 < mu q) := by
  have hpos : ∀ i, ∃ y : Fin n → ℤ, (∀ j, 0 ≤ dotProductHom y (faceConstraints g F j)) ∧ (g i ∉ F → 0 < dotProductHom y (g i)) := by
    intro i
    by_cases hi : g i ∈ F
    · exact ⟨0, fun j => by simp [dotProductHom_apply], fun h => absurd hi h⟩
    rcases farkas_alternative (faceConstraints g F) (-g i) with ⟨y, hy, hyv⟩ | ⟨D, hD, z, hz⟩
    · exact ⟨y, hy, fun _ => by rw [map_neg] at hyv; linarith⟩
    · obtain ⟨f, hf, hQ⟩ := exists_add_mem_closure_of_nsmul_eq_sum g F hFQ h0 hface hsat _ D hD z hz
      exact absurd ((hface _ (mem_closure_range g i) _ hQ).1 (by rwa [add_neg_cancel_left])).1 hi
  choose Y hY0 hY using hpos
  have hy0c : ∀ j, 0 ≤ dotProductHom (∑ i, Y i) (faceConstraints g F j) := fun j => by
    rw [dotProductHom_sum_left]; exact Finset.sum_nonneg fun i _ => hY0 i j
  obtain ⟨hy0g, hy0Q, hy0F⟩ := nonneg_of_nonneg_faceConstraints g F hFQ hface _ hy0c
  refine ⟨dotProductHom (∑ i, Y i), hy0Q, hy0F, fun q hq hqF => ?_⟩
  obtain ⟨a, rfl⟩ := (mem_closure_range_iff g).1 hq
  obtain ⟨i, hai, hgi⟩ := exists_ne_zero_not_mem_of_sum_nsmul_not_mem g F hFQ h0 hface a hqF
  rw [dotProductHom_sum_nsmul]
  have h1 : 0 < dotProductHom (∑ i, Y i) (g i) := by
    rw [dotProductHom_sum_left]
    exact lt_of_lt_of_le (hY i hgi) (Finset.single_le_sum (f := fun j => dotProductHom (Y j) (g i))
      (fun j _ => (nonneg_of_nonneg_faceConstraints g F hFQ hface (Y j) (hY0 j)).1 i) (Finset.mem_univ i))
  have h2 : (0:ℤ) < (a i : ℤ) * dotProductHom (∑ i, Y i) (g i) :=
    mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hai) h1
  exact lt_of_lt_of_le h2 (Finset.single_le_sum (f := fun j => (a j : ℤ) * dotProductHom (∑ i, Y i) (g j))
    (fun j _ => mul_nonneg (by positivity) (hy0g j)) (Finset.mem_univ i))

end

theorem exists_finite_generators_of_subset_closure {n m : ℕ} (g : Fin m → Fin n → ℤ) {E : Set (Fin n → ℤ)}
    (hEQ : E ⊆ AddSubmonoid.closure (Set.range g)) :
    ∃ (s : ℕ) (ε : Fin s → Fin n → ℤ), (∀ j, ε j ∈ E) ∧
      ∀ a ∈ E, ∃ j, a - ε j ∈ AddSubmonoid.closure (Set.range g) := by
  set Et : Set (Fin m → ℕ) := {z | ∑ i, z i • g i ∈ E} with hEt
  set M : Set (Fin m → ℕ) := {z | z ∈ Et ∧ ∀ b ∈ Et, b ≤ z → b = z} with hMdef
  have hM : M.Finite := by
    apply WellQuasiOrderedLE.finite_of_isAntichain
    intro a ha b hb hab hle
    exact hab (hb.2 a ha.1 hle)
  obtain ⟨s, ε, hε⟩ := (hM.image (fun z => ∑ i, z i • g i)).fin_embedding
  refine ⟨s, ε, fun j => ?_, fun a ha => ?_⟩
  · have : ε j ∈ Set.range ε := Set.mem_range_self j
    rw [hε] at this
    obtain ⟨z, hz, hzj⟩ := this
    rw [← hzj]; exact hz.1
  · obtain ⟨z, rfl⟩ := (mem_closure_range_iff g).1 (hEQ ha)
    obtain ⟨z0, hz0, hmin⟩ :=
      (wellFounded_lt (α := Fin m → ℕ)).has_min {b | b ∈ Et ∧ b ≤ z} ⟨z, ha, le_rfl⟩
    have hz0M : z0 ∈ M := ⟨hz0.1, fun b hb hbz => by
      by_contra hne
      exact hmin b ⟨hb, hbz.trans hz0.2⟩ (lt_of_le_of_ne hbz hne)⟩
    have hmem : (∑ i, z0 i • g i) ∈ Set.range ε := by rw [hε]; exact ⟨z0, hz0M, rfl⟩
    obtain ⟨j, hj⟩ := hmem
    refine ⟨j, ?_⟩
    rw [hj]
    have : ∑ i, z i • g i - ∑ i, z0 i • g i = ∑ i, (z i - z0 i) • g i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_lhs => rw [← Nat.sub_add_cancel (hz0.2 i), add_nsmul]
      abel
    rw [this]
    exact AddSubmonoid.sum_mem _ fun i _ => AddSubmonoid.nsmul_mem _ (mem_closure_range g i) _

section
variable {n m : ℕ} (g : Fin m → Fin n → ℤ) (F : Set (Fin n → ℤ))
  (hFQ : F ⊆ AddSubmonoid.closure (Set.range g)) (h0 : (0 : Fin n → ℤ) ∈ F)
  (hface : ∀ a ∈ AddSubmonoid.closure (Set.range g), ∀ b ∈ AddSubmonoid.closure (Set.range g),
    a + b ∈ F ↔ a ∈ F ∧ b ∈ F)

lemma dotProductHom_cons (y : Fin (n + 1) → ℤ) (c : ℤ) (w : Fin n → ℤ) :
    dotProductHom y (Fin.cons c w) = y 0 * c + dotProductHom (Fin.tail y) w := by
  simp [dotProductHom_apply, Fin.sum_univ_succ, Fin.tail]

include hFQ h0 hface

theorem exists_nsmul_add_eq_sum_nsmul_add_of_forall_le {E : Set (Fin n → ℤ)} {s : ℕ} (ε : Fin s → Fin n → ℤ)
    (hE : ∀ a ∈ E, ∃ j, a - ε j ∈ AddSubmonoid.closure (Set.range g)) (q : Fin n → ℤ)
    (hq : ∀ lam : (Fin n → ℤ) →+ ℤ, (∀ a ∈ AddSubmonoid.closure (Set.range g), 0 ≤ lam a) →
      (∀ a ∈ F, lam a = 0) → ∀ b, (∀ a ∈ E, b ≤ lam a) → b ≤ lam q) :
    ∃ D : ℕ, 0 < D ∧ ∃ z : Fin s → ℕ, ∑ j, z j = D ∧ ∃ c ∈ AddSubmonoid.closure (Set.range g), ∃ u ∈ F,
      D • q + u = ∑ j, z j • ε j + c := by
  let A : Fin (s + (m + m)) → Fin (n + 1) → ℤ :=
    Fin.append (fun j => Fin.cons 1 (ε j)) (fun i => Fin.cons 0 (faceConstraints g F i))
  rcases farkas_alternative A (Fin.cons 1 q) with ⟨y, hy, hyv⟩ | ⟨D, hD, z, hz⟩
  · exfalso
    have h1 : ∀ j, 0 ≤ y 0 + dotProductHom (Fin.tail y) (ε j) := fun j => by
      have := hy (Fin.castAdd _ j)
      simp only [A, Fin.append_left, dotProductHom_cons] at this; linarith
    have h2 : ∀ i, 0 ≤ dotProductHom (Fin.tail y) (faceConstraints g F i) := fun i => by
      have := hy (Fin.natAdd _ i)
      simp only [A, Fin.append_right, dotProductHom_cons] at this; linarith
    obtain ⟨-, hQ, hF⟩ := nonneg_of_nonneg_faceConstraints g F hFQ hface _ h2
    rw [dotProductHom_cons] at hyv
    have := hq (dotProductHom (Fin.tail y)) hQ hF (-(y 0)) (fun a ha => by
      obtain ⟨j, hd⟩ := hE a ha
      have h3 := hQ _ hd
      rw [map_sub] at h3
      linarith [h1 j])
    linarith
  · rw [Fin.sum_univ_add] at hz
    simp only [A, Fin.append_left, Fin.append_right] at hz
    have hD' : ∑ j, z (Fin.castAdd _ j) = D := by
      have := congrFun hz 0
      simp [Finset.sum_apply] at this
      exact_mod_cast this.symm
    have hv : D • q = ∑ j, z (Fin.castAdd _ j) • ε j + ∑ i, z (Fin.natAdd s i) • faceConstraints g F i := by
      funext k
      have := congrFun hz k.succ
      simpa [Finset.sum_apply] using this
    rw [Fin.sum_univ_add] at hv
    simp only [faceConstraints, Fin.append_left, Fin.append_right] at hv
    set f := ∑ i, z (Fin.natAdd s (Fin.natAdd m i)) • (if g i ∈ F then g i else 0) with hfdef
    have hf : f ∈ F := sum_mem_face g F hFQ h0 hface _ _ fun i _ => nsmul_mem_face g F hFQ h0 hface (by
      split_ifs with h
      · exact h
      · exact h0) _
    have h0s : (∑ i, z (Fin.natAdd s (Fin.natAdd m i)) • (if g i ∈ F then -g i else 0)) + f = 0 := by
      rw [hfdef, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i _ => by split_ifs <;> simp
    refine ⟨D, hD, fun j => z (Fin.castAdd _ j), hD', ∑ i, z (Fin.natAdd s (Fin.castAdd m i)) • g i,
      AddSubmonoid.sum_mem _ fun i _ => AddSubmonoid.nsmul_mem _ (mem_closure_range g i) _, f, hf, ?_⟩
    rw [hv, add_assoc, add_assoc, h0s, add_zero]

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.IntegralClosureExponents
