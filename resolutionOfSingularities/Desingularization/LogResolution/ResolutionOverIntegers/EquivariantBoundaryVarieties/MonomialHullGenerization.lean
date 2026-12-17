import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BoundaryMonoid
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Submodule Classical
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

section
variable {π : IdealSheaf k K} {R R' : Subalgebra k K} {r : ℕ} {x : Fin r → K} (hx : ∀ i, x i ∈ R) (hle : R ≤ R')
  (hspan : ∀ {z : K} {T : Set K}, z ∈ spanIn R' T → ∃ b ∈ R, IsUnitIn R' b ∧ b * z ∈ spanIn R T)
  (hnonU : ∀ T : Set K, T ⊆ nonUnitsIn R' → spanIn R' T ⊆ nonUnitsIn R')
  (hcolon : ∀ E a, IsUpperSet E → {f | f ∈ R ∧ monomial x a * f ∈ monomialIdeal R x E} = monomialIdeal R x {b | b + a ∈ E})
  (hprime : ∀ S : Set (Fin r), ∀ f ∈ R, ∀ g ∈ R, f * g ∈ boundaryStratumIdeal R x S → f ∈ boundaryStratumIdeal R x S ∨ g ∈ boundaryStratumIdeal R x S)
  (hform : ∀ m ∈ boundaryMonoid π R', ∃ b : Fin r → ℕ, ∃ u, IsUnitIn R' u ∧ m = u * monomial x b)
include hx hle hspan hnonU hcolon hprime hform

theorem monomial_mem_of_expansion_mem {N : Set K} (hN : N = spanIn R' (N ∩ boundaryMonoid π R')) {f : K} (hfN : f ∈ N)
    (E : Set (Fin r → ℕ)) (M : Finset (Fin r → ℕ)) (hM : (M : Set (Fin r → ℕ)) = minimalElements E)
    (c : (Fin r → ℕ) → K) (hc : ∀ a, c a ∈ R) (hfc : f = ∑ a ∈ M, monomial x a * c a)
    (hno : ∀ a ∈ M, c a ∉ boundaryStratumIdeal R x Set.univ) :
    ∀ a ∈ E, monomial x a ∈ N := by
  set S : Set (Fin r) := {i | ¬ IsUnitIn R' (x i)} with hS
  have hxR' : ∀ i, x i ∈ R' := fun i => hle (hx i)
  set A' := M.image (restrictExponent S) with hA'
  have key : ∀ β₀ ∈ A', (∀ β ∈ A', β ≤ β₀ → β = β₀) → monomial x β₀ ∈ N := by
    intro β₀ hβ₀ hmin
    by_contra hβN
    obtain ⟨a₀, ha₀M, ha₀β⟩ := Finset.mem_image.1 hβ₀
    set h := ∑ a ∈ M.filter (fun a => restrictExponent S a = β₀), monomial x (a - β₀) * c a with hh_def
    have hhR : h ∈ R := sum_mem fun a _ => R.mul_mem (monomial_mem_of_forall_mem hx _) (hc a)
    have hHN := sum_filter_restrictExponent_not_mem_boundaryStratumIdeal hx hcolon M hM c hc hno S β₀ a₀ ha₀M ha₀β
    set F' : Set (Fin r → ℕ) := exponentsIn x N ∪ {b | ∃ a ∈ M, restrictExponent S a ≠ β₀ ∧ a ≤ b} with hF'
    have hGup := isUpperSet_exponentsIn_of_eq_span_inter hxR' hN
    have hup : IsUpperSet F' := by
      rintro b (hb | ⟨a, ha, h1, h2⟩) b' hbb'
      · exact Or.inl (hGup b hb b' hbb')
      · exact Or.inr ⟨a, ha, h1, h2.trans hbb'⟩
    have hdec : monomial x β₀ * h = f - ∑ a ∈ M.filter (fun a => ¬ restrictExponent S a = β₀), monomial x a * c a := by
      rw [hfc, ← Finset.sum_filter_add_sum_filter_not M (fun a => restrictExponent S a = β₀), add_sub_cancel_right, hh_def,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hpa := (Finset.mem_filter.1 ha).2
      have hβa : β₀ ≤ a := by rw [← hpa]; exact restrictExponent_le S a
      rw [← mul_assoc, ← monomial_eq_mul_monomial_sub x hβa]
    have hmemF' : monomial x β₀ * h ∈ monomialIdeal R' x F' := by
      rw [hdec]
      refine (span R' _).sub_mem ?_ (sum_mem fun a ha => ?_)
      · exact monomialIdeal_mono Set.subset_union_left (subset_monomialIdeal_exponentsIn_of_eq_span hform hN hfN)
      · obtain ⟨haM, hpa⟩ := Finset.mem_filter.1 ha
        rw [mul_comm]; exact mul_mem_spanIn (hle (hc a)) (monomial_mem_monomialIdeal (Or.inr ⟨a, haM, hpa, le_rfl⟩))
    obtain ⟨w, hwR, hwu, hw⟩ := hspan hmemF'
    have hcol : w * h ∈ monomialIdeal R x {b | b + β₀ ∈ F'} := by
      rw [← hcolon F' β₀ hup]
      refine ⟨R.mul_mem hwR hhR, ?_⟩
      rw [mul_left_comm]; exact hw
    have hbd : w * h ∈ boundaryStratumIdeal R x S := by
      refine monomialIdeal_subset_spanIn (fun b hb => ?_) hcol
      have hex : ∃ i ∈ S, 0 < b i := by
        by_contra hall
        push Not at hall
        have hbS : ∀ i, b i ≠ 0 → IsUnitIn R' (x i) := by
          intro i hi; by_contra hu; exact hi (Nat.le_zero.1 (hall i hu))
        have hb' : b + β₀ ∈ F' := hb
        rw [hF'] at hb'
        rcases hb' with hG | ⟨a, haM, hpa, hab⟩
        · apply hβN
          have hu := isUnitIn_monomial hbS
          have := mul_mem_of_eq_spanIn_boundaryMonoid hN hu.2.2 (show monomial x (b + β₀) ∈ N from hG)
          rwa [monomial_add, ← mul_assoc, inv_mul_cancel₀ hu.2.1, one_mul] at this
        · apply hpa
          refine hmin _ (Finset.mem_image_of_mem _ haM) ?_
          intro i
          have h1 := restrictExponent_mono S hab i
          have e1 : restrictExponent S (b + β₀) i ≤ β₀ i := by
            unfold restrictExponent; split_ifs with hiS
            · have := Nat.le_zero.1 (hall i hiS); simp [Pi.add_apply, this]
            · exact Nat.zero_le _
          exact h1.trans e1
      obtain ⟨i, hi, hpos⟩ := hex
      exact monomial_mem_boundaryStratumIdeal hx hi hpos
    have hSn : x '' S ⊆ nonUnitsIn R' := by
      rintro _ ⟨i, hi, rfl⟩; exact ⟨hxR' i, hi⟩
    rcases hprime S w hwR h hhR hbd with hw' | hh'
    · exact (hnonU _ hSn (spanIn_subset_of_le hle _ hw')).2 hwu
    · exact hHN hh'
  intro a ha
  obtain ⟨m, hm, hma⟩ := exists_mem_minimalElements_le ha
  have hmM : m ∈ M := by rw [← Finset.mem_coe, hM]; exact hm
  obtain ⟨β₀, ⟨hβ₀A, hβ₀le⟩, hβ₀min⟩ := WellFounded.has_min wellFounded_lt {β | β ∈ A' ∧ β ≤ restrictExponent S m}
    ⟨restrictExponent S m, Finset.mem_image_of_mem _ hmM, le_rfl⟩
  have hmin : ∀ β ∈ A', β ≤ β₀ → β = β₀ := fun β hβ hle' => by
    by_contra hne; exact hβ₀min β ⟨hβ, hle'.trans hβ₀le⟩ (lt_of_le_of_ne hle' hne)
  have hβa : β₀ ≤ a := hβ₀le.trans ((restrictExponent_le S m).trans hma)
  rw [monomial_eq_mul_monomial_sub x hβa, mul_comm]
  exact mul_mem_of_eq_spanIn_boundaryMonoid hN (hle (monomial_mem_of_forall_mem hx _)) (key β₀ hβ₀A hmin)

end

theorem mem_of_mem_spanIn_generization {π : IdealSheaf k K} {R ξ : Subalgebra k K} (C : LogCoordinates R (π R)) (hs : IsPositiveOrthant C)
    (hle : R ≤ ξ) (hspan : ∀ {z : K} {T : Set K}, z ∈ spanIn ξ T → ∃ b ∈ R, IsUnitIn ξ b ∧ b * z ∈ spanIn R T)
    (hnonU : ∀ T : Set K, T ⊆ nonUnitsIn R → spanIn R T ⊆ nonUnitsIn R)
    (hnonUξ : ∀ T : Set K, T ⊆ nonUnitsIn ξ → spanIn ξ T ⊆ nonUnitsIn ξ) (hbd : ∀ j, C.boundaryEquation j ∈ nonUnitsIn ξ)
    (hcolon : ∀ E a, IsUpperSet E → {f | f ∈ R ∧ monomial C.boundaryEquation a * f ∈ monomialIdeal R C.boundaryEquation E} = monomialIdeal R C.boundaryEquation {b | b + a ∈ E})
    (hprime : ∀ S : Set (Fin C.r), ∀ f ∈ R, ∀ g ∈ R, f * g ∈ boundaryStratumIdeal R C.boundaryEquation S → f ∈ boundaryStratumIdeal R C.boundaryEquation S ∨ g ∈ boundaryStratumIdeal R C.boundaryEquation S)
    (h1 : ∀ f ∈ R, f ≠ 0 → IsUpperSet (exponentUpperSet R C.boundaryEquation f) ∧ f ∈ monomialIdeal R C.boundaryEquation (exponentUpperSet R C.boundaryEquation f) ∧
      (minimalElements (exponentUpperSet R C.boundaryEquation f)).Finite ∧
      ∀ (s : Finset (Fin C.r → ℕ)) (c : (Fin C.r → ℕ) → K), (s : Set (Fin C.r → ℕ)) = minimalElements (exponentUpperSet R C.boundaryEquation f) →
        (∀ a ∈ s, c a ∈ R) → f = ∑ a ∈ s, monomial C.boundaryEquation a * c a → ∀ a ∈ s, c a ∉ boundaryStratumIdeal R C.boundaryEquation Set.univ)
    {N : Set K} (hN : N = spanIn R (N ∩ boundaryMonoid π R)) {z : K} (hz : z ∈ R) (hzξ : z ∈ spanIn ξ N) : z ∈ N := by
  obtain ⟨s, hsR, hsu, hsz⟩ := hspan hzξ
  rw [spanIn_idem hN] at hsz
  by_cases h0 : z = 0
  · rw [h0]; exact zero_mem_of_eq_spanIn_boundaryMonoid hN
  obtain ⟨-, hzE, hfin, hcl⟩ := h1 z hz h0
  have hx := boundaryEquation_mem C hs
  obtain ⟨M, hM⟩ : ∃ M : Finset (Fin C.r → ℕ), (M : Set (Fin C.r → ℕ)) = minimalElements (exponentUpperSet R C.boundaryEquation z) :=
    ⟨hfin.toFinset, Set.Finite.coe_toFinset hfin⟩
  obtain ⟨c, hc, hzc⟩ := exists_expansion_minimalElements hx M hM hzE
  have hno := hcl M c hM (fun a _ => hc a) hzc
  have hno' : ∀ a ∈ M, s * c a ∉ boundaryStratumIdeal R C.boundaryEquation Set.univ := by
    intro a ha hsa
    rcases hprime Set.univ s hsR (c a) (hc a) hsa with h | h
    · have hsub : C.boundaryEquation '' Set.univ ⊆ nonUnitsIn ξ := by rintro _ ⟨j, -, rfl⟩; exact hbd j
      exact (hnonUξ _ hsub (spanIn_subset_of_le hle _ h)).2 hsu
    · exact hno a ha h
  have hszc : s * z = ∑ a ∈ M, monomial C.boundaryEquation a * (s * c a) := by
    rw [hzc, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
  have hall := monomial_mem_of_expansion_mem hx le_rfl (fun {z' T} hz' => ⟨1, R.one_mem, isUnitIn_one R, by rwa [one_mul]⟩) hnonU
    hcolon hprime (fun m hm => exists_eq_mul_monomial_of_mem_boundaryMonoid C hs hm) hN hsz (exponentUpperSet R C.boundaryEquation z) M
    hM (fun a => s * c a) (fun a => R.mul_mem hsR (hc a)) hszc hno'
  exact monomialIdeal_exponentsIn_subset C hN (monomialIdeal_mono (fun a ha => hall a ha) hzE)

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull
