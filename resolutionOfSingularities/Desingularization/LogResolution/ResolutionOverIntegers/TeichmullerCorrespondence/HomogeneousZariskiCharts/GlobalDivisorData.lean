import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.OrderAlongPrime
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorDivisors
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

structure GlobalDivisorData {j : ℕ} (G : TorusGrading Λ K j) (A : Subalgebra Λ K) (S : Set K) (J : IdealSheaf Λ K) (r : ℕ)
    (P : Fin r → Ideal A) : Prop where
  chart : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A
  inv : G.IsHomogeneous A
  sub : S ⊆ A
  hom : ∀ s ∈ S, IsHomogeneous G s
  fin : S.Finite
  gen : ∀ R ∈ spec A, J R = spanIn R S
  min : ∀ i, P i ∈ (idealOfSet A S).minimalPrimes
  surj : ∀ Q ∈ (idealOfSet A S).minimalPrimes, ∃ i, P i = Q
  inj : Function.Injective P

section
variable {j : ℕ} {G : TorusGrading Λ K j} {A : Subalgebra Λ K} {S : Set K} {J : IdealSheaf Λ K} {r : ℕ} {P : Fin r → Ideal A}

theorem GlobalDivisorData.isHomogeneousIdeal (d : GlobalDivisorData G A S J r P) (i : Fin r) : IsHomogeneousIdeal G (P i) :=
  isHomogeneousIdeal_of_mem_minimalPrimes G d.inv d.hom (d.min i)

theorem exists_local_generators_prod_pow_orderAlong (hm0 : MonomialIdealIntersectColonPrime Λ) (d : GlobalDivisorData G A S J r P) {p : Ideal A} (hp : p.IsPrime)
    (hsnc : IsStrictNormalCrossingsPrincipal J (localizationAt A p)) :
    ∃ y : Fin r → K, (∀ i, P i ≤ p → y i ∈ homogeneousElements G (P i) ∧ y i ≠ 0 ∧
      spanIn (localizationAt A p) (idealSet (P i)) = spanIn (localizationAt A p) {y i}) ∧ (∀ i, ¬ P i ≤ p → y i = 1) ∧
      spanIn (localizationAt A p) S = spanIn (localizationAt A p) {∏ i, y i ^ orderAlong J (localizationAt A (P i))} := by
  classical
  have hRp : localizationAt A p ∈ spec A := ⟨p, hp, rfl⟩
  obtain ⟨n, x, e, hx, hJx⟩ := isLocalMonomial_of_isStrictNormalCrossingsPrincipal hm0 d.chart d.sub hRp (d.gen _ hRp) hsnc
  have hJ : spanIn (localizationAt A p) S = spanIn (localizationAt A p) {∏ c, x c ^ e c} :=
    (d.gen _ hRp).symm.trans hJx
  have hg : ∀ i, P i ≤ p → ∃ t ∈ homogeneousElements G (P i), t ≠ 0 ∧
      spanIn (localizationAt A p) (idealSet (P i)) = spanIn (localizationAt A p) {t} :=
    fun i hi => exists_homogeneous_generator_spanIn_idealSet d.sub hp hx hJ (d.min i) (d.isHomogeneousIdeal i) hi
  let y : Fin r → K := fun i => if h : P i ≤ p then (hg i h).choose else 1
  have hyg : ∀ i, P i ≤ p → y i ∈ homogeneousElements G (P i) ∧ y i ≠ 0 ∧
      spanIn (localizationAt A p) (idealSet (P i)) = spanIn (localizationAt A p) {y i} := by
    intro i hi
    have hyi : y i = (hg i hi).choose := dif_pos hi
    rw [hyi]
    exact (hg i hi).choose_spec
  have hy1 : ∀ i, ¬ P i ≤ p → y i = 1 := fun i hi => dif_neg hi
  obtain ⟨β, hβ⟩ := exists_spanIn_eq_prod_pow d.sub hp hx hJ P d.surj y fun i hi => (hyg i hi).2.2
  refine ⟨y, hyg, hy1, ?_⟩
  rw [hβ]
  have hprod : ∏ i, y i ^ β i = ∏ i, y i ^ orderAlong J (localizationAt A (P i)) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : P i ≤ p
    · have hyg' : ∀ i, P i ≤ p → y i ∈ idealSet (P i) ∧ y i ≠ 0 ∧
          spanIn (localizationAt A p) (idealSet (P i)) = spanIn (localizationAt A p) {y i} :=
        fun i hi => ⟨(hyg i hi).1.1, (hyg i hi).2⟩
      obtain ⟨h1, h2⟩ := spanIn_localizationAt_eq_pow_and_nonUnitsIn hp d.min d.inj hyg' hy1 β hβ hi
      have hEi : localizationAt A (P i) ∈ spec A := ⟨P i, (d.min i).1.1, rfl⟩
      rw [orderAlong_eq (hyg i hi).2.1 h2 ((d.gen _ hEi).trans h1)]
    · rw [hy1 i hi, one_pow, one_pow]
  rw [hprod]

theorem one_le_orderAlong (hm0 : MonomialIdealIntersectColonPrime Λ) (d : GlobalDivisorData G A S J r P) (hsnc : ∀ R ∈ spec A, IsStrictNormalCrossingsPrincipal J R) (i : Fin r) :
    1 ≤ orderAlong J (localizationAt A (P i)) := by
  have hPi : (P i).IsPrime := (d.min i).1.1
  have hEi : localizationAt A (P i) ∈ spec A := ⟨P i, hPi, rfl⟩
  obtain ⟨y, hyg, hy1, hJ⟩ := exists_local_generators_prod_pow_orderAlong hm0 d hPi (hsnc _ hEi)
  have hyg' : ∀ k, P k ≤ P i → y k ∈ idealSet (P k) ∧ y k ≠ 0 ∧
      spanIn (localizationAt A (P i)) (idealSet (P k)) = spanIn (localizationAt A (P i)) {y k} :=
    fun k hk => ⟨(hyg k hk).1.1, (hyg k hk).2⟩
  obtain ⟨h1, -⟩ := spanIn_localizationAt_eq_pow_and_nonUnitsIn hPi d.min d.inj hyg' hy1 _ hJ (le_refl (P i))
  by_contra h0
  have h0' : orderAlong J (localizationAt A (P i)) = 0 := by omega
  rw [h0', pow_zero] at h1
  have h1S : (1 : K) ∈ spanIn (localizationAt A (P i)) S := h1 ▸ mem_spanIn_of_mem rfl
  have hsub : spanIn (localizationAt A (P i)) S ⊆ nonUnitsIn (localizationAt A (P i)) := by
    rw [nonUnitsIn_localizationAt hPi]
    exact spanIn_subset_spanIn fun s hs => mem_spanIn_of_mem (subset_idealSet_of_idealOfSet_le d.sub (d.min i).1.2 hs)
  exact (hsub h1S).2 (NormalAffineChart.isUnitIn_one _)

end
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorDivisors
