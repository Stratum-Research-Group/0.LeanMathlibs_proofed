import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.MinimalPrimeGenerators
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorDivisors
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

open Classical in
noncomputable def orderAlong (J : IdealSheaf Λ K) (E : Subalgebra Λ K) : ℕ :=
  if h : ∃ n t, t ≠ 0 ∧ spanIn E {t} = nonUnitsIn E ∧ J E = spanIn E {t ^ n} then h.choose else 0

theorem eq_of_spanIn_pow_eq {E : Subalgebra Λ K} {t : K} (ht0 : t ≠ 0) (htE : t ∈ E) (htu : ¬ IsUnitIn E t) {a b : ℕ}
    (h : spanIn E {t ^ a} = spanIn E {t ^ b}) : a = b := by
  have key : ∀ a b : ℕ, a < b → spanIn E {t ^ a} = spanIn E {t ^ b} → False := by
    intro a b hab h
    have h1 : t ^ a ∈ spanIn E {t ^ b} := h ▸ mem_spanIn_of_mem rfl
    obtain ⟨r, hr, hre⟩ := mem_spanIn_singleton_iff.1 h1
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hab
    apply htu
    have hta : t ^ a ≠ 0 := pow_ne_zero _ ht0
    have e1 : 1 = (r * t ^ c) * t := by
      have : t ^ a * 1 = t ^ a * ((r * t ^ c) * t) := by
        conv_lhs => rw [mul_one, hre]
        ring
      exact mul_left_cancel₀ hta this
    refine ⟨htE, ht0, ?_⟩
    rw [← eq_inv_of_mul_eq_one_left e1.symm]
    exact mul_mem hr (pow_mem htE _)
  rcases lt_trichotomy a b with hab | hab | hab
  · exact (key a b hab h).elim
  · exact hab
  · exact (key b a hab h.symm).elim

theorem orderAlong_eq {J : IdealSheaf Λ K} {E : Subalgebra Λ K} {t : K} {m : ℕ} (ht0 : t ≠ 0)
    (ht : spanIn E {t} = nonUnitsIn E) (hJ : J E = spanIn E {t ^ m}) : orderAlong J E = m := by
  have hex : ∃ n t, t ≠ 0 ∧ spanIn E {t} = nonUnitsIn E ∧ J E = spanIn E {t ^ n} := ⟨m, t, ht0, ht, hJ⟩
  unfold orderAlong; rw [dif_pos hex]
  obtain ⟨t', ht'0, ht', hJ'⟩ := hex.choose_spec
  have htN : t ∈ nonUnitsIn E := ht ▸ mem_spanIn_of_mem rfl
  have has : AssociatedIn E t' t := associatedIn_of_spanIn_eq ht'0 (ht'.trans ht.symm)
  have h2 : spanIn E {t ^ hex.choose} = spanIn E {t ^ m} :=
    ((has.pow _).spanIn_eq.symm.trans hJ'.symm).trans hJ
  exact eq_of_spanIn_pow_eq ht0 htN.1 htN.2 h2

theorem isUnitIn_prod {ι : Type*} {E : Subalgebra Λ K} (s : Finset ι) (f : ι → K) (h : ∀ j ∈ s, IsUnitIn E (f j)) :
    IsUnitIn E (∏ j ∈ s, f j) :=
  Finset.prod_induction f (IsUnitIn E) (fun _ _ ha hb => AwayLocalization.isUnitIn_mul ha hb) (NormalAffineChart.isUnitIn_one E) h

section
variable {A : Subalgebra Λ K} {S : Set K} {p : Ideal A} {r : ℕ} {P : Fin r → Ideal A} {y : Fin r → K}

theorem spanIn_localizationAt_eq_pow_and_nonUnitsIn (hp : p.IsPrime) (hPm : ∀ i, P i ∈ (idealOfSet A S).minimalPrimes) (hinj : Function.Injective P)
    (hyg : ∀ i, P i ≤ p → y i ∈ idealSet (P i) ∧ y i ≠ 0 ∧
      spanIn (localizationAt A p) (idealSet (P i)) = spanIn (localizationAt A p) {y i})
    (hy1 : ∀ i, ¬ P i ≤ p → y i = 1) (β : Fin r → ℕ)
    (hJ : spanIn (localizationAt A p) S = spanIn (localizationAt A p) {∏ i, y i ^ β i}) {i : Fin r} (hi : P i ≤ p) :
    spanIn (localizationAt A (P i)) S = spanIn (localizationAt A (P i)) {y i ^ β i} ∧
      spanIn (localizationAt A (P i)) {y i} = nonUnitsIn (localizationAt A (P i)) := by
  classical
  have hPi : (P i).IsPrime := (hPm i).1.1
  have hRE : localizationAt A p ≤ localizationAt A (P i) := (localizationAt_le_localizationAt_iff hp hPi).2 hi
  refine ⟨?_, ?_⟩
  · rw [← spanIn_spanIn hRE, hJ, spanIn_spanIn hRE]
    apply AssociatedIn.spanIn_eq
    refine ⟨∏ j ∈ Finset.univ.erase i, y j ^ β j, ?_, (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm⟩
    refine isUnitIn_prod _ _ fun j hj => AwayLocalization.isUnitIn_pow ?_ _
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    by_cases hjp : P j ≤ p
    · obtain ⟨⟨a, ha, hae⟩, -, hspan⟩ := hyg j hjp
      rw [← hae]
      refine isUnitIn_localizationAt fun haPi => hji (hinj ?_)
      have hle : P j ≤ P i := by
        intro b hb
        have h1 : (b : K) ∈ spanIn (localizationAt A p) (idealSet (P j)) := mem_spanIn_of_mem ⟨b, hb, rfl⟩
        rw [hspan] at h1
        refine mem_of_mem_spanIn_localizationAt_idealSet hp hPi hi (spanIn_subset_spanIn ?_ h1)
        rw [Set.singleton_subset_iff, ← hae]; exact mem_spanIn_of_mem ⟨a, haPi, rfl⟩
      exact le_antisymm hle ((hPm i).2 (hPm j).1 hle)
    · rw [hy1 j hjp]; exact NormalAffineChart.isUnitIn_one _
  · rw [nonUnitsIn_localizationAt hPi, ← spanIn_spanIn hRE (idealSet (P i)), (hyg i hi).2.2, spanIn_spanIn hRE]

end
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorDivisors
