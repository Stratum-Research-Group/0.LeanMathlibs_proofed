import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.HomogeneousPrincipalOpensBasis
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.ExistsHomogeneousOutside
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousPrincipalNeighborhoods
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousOutside
universe u
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem adjoinInverse_le {A C : Subalgebra Λ K} {f : K} (h : A ≤ C) (hf : f⁻¹ ∈ C) : adjoinInverse A f ≤ C :=
  Algebra.adjoin_le (Set.union_subset h (Set.singleton_subset_iff.2 hf))

theorem mem_adjoinInverse_iff {A : Subalgebra Λ K} {f x : K} (hf : f ∈ A) (h0 : f ≠ 0) :
    x ∈ adjoinInverse A f ↔ ∃ n : ℕ, f ^ n * x ∈ A := by
  refine ⟨exists_pow_mul_mem_of_mem_adjoinInverse hf h0, fun ⟨n, hn⟩ => ?_⟩
  have e : x = (f⁻¹) ^ n * (f ^ n * x) := by
    rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ h0), one_mul]
  rw [e]
  exact mul_mem (pow_mem (inv_mem_adjoinInverse A f) _) (le_adjoinInverse A f hn)

theorem isUnitIn_localizationAt {A : Subalgebra Λ K} {p : Ideal A} {b : A} (hb : b ∉ p) : IsUnitIn (localizationAt A p) (b : K) :=
  ⟨le_localizationAt A p b.2, coe_ne_zero_of_not_mem hb, inv_mem_localizationAt hb⟩

theorem inv_eq_pow_mul_inv_pow_mul {f b : K} (h0 : f ≠ 0) (n : ℕ) : b⁻¹ = f ^ n * (f ^ n * b)⁻¹ := by
  rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ h0), one_mul]

theorem le_of_mem_spec {A R : Subalgebra Λ K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  exact le_localizationAt A p

theorem mem_spec_and_isUnitIn_of_mem_spec_adjoinInverse {A : Subalgebra Λ K} {f : K} (hf : f ∈ A) (h0 : f ≠ 0) {R : Subalgebra Λ K}
    (hR : R ∈ spec (adjoinInverse A f)) : R ∈ spec A ∧ IsUnitIn R f := by
  obtain ⟨P, hP, rfl⟩ := hR
  let ι := Subalgebra.inclusion (le_adjoinInverse A f)
  let fa : adjoinInverse A f := ⟨f, le_adjoinInverse A f hf⟩
  have hfa : fa ∉ P := by
    intro h
    apply hP.ne_top
    rw [Ideal.eq_top_iff_one]
    have e : fa * ⟨f⁻¹, inv_mem_adjoinInverse A f⟩ = 1 := Subtype.ext (mul_inv_cancel₀ h0)
    rw [← e]
    exact P.mul_mem_right _ h
  have hp : (P.comap ι).IsPrime := Ideal.comap_isPrime ι P
  have hfp : (⟨f, hf⟩ : A) ∉ P.comap ι := fun h => hfa (Ideal.mem_comap.1 h)
  refine ⟨⟨P.comap ι, hp, le_antisymm ?_ ?_⟩, isUnitIn_localizationAt hfa⟩
  · apply Algebra.adjoin_le
    apply Set.union_subset
    · exact adjoinInverse_le (le_localizationAt A _) (isUnitIn_localizationAt hfp).2.2
    · rintro _ ⟨b, hb, rfl⟩
      obtain ⟨n, hn⟩ := exists_pow_mul_mem_of_mem_adjoinInverse hf h0 b.2
      have ha : (⟨_, hn⟩ : A) ∉ P.comap ι := by
        intro h
        rw [Ideal.mem_comap] at h
        have e : ι ⟨_, hn⟩ = fa ^ n * b := Subtype.ext (by simp [ι, fa])
        rw [e] at h
        rcases hP.mem_or_mem h with h | h
        · exact hfa (hP.mem_of_pow_mem _ h)
        · exact hb h
      show (b : K)⁻¹ ∈ _
      rw [inv_eq_pow_mul_inv_pow_mul h0 n]
      exact mul_mem (le_localizationAt A _ (pow_mem hf n)) (isUnitIn_localizationAt ha).2.2
  · apply Algebra.adjoin_le
    apply Set.union_subset
    · exact fun x hx => le_localizationAt _ P (le_adjoinInverse A f hx)
    · rintro _ ⟨b, hb, rfl⟩
      exact Algebra.subset_adjoin (Or.inr ⟨ι b, fun h => hb (Ideal.mem_comap.2 h), rfl⟩)

theorem mem_spec_adjoinInverse_of_isUnitIn {A : Subalgebra Λ K} {f : K} {R : Subalgebra Λ K}
    (hR : R ∈ spec A) (hu : IsUnitIn R f) : R ∈ spec (adjoinInverse A f) := by
  obtain ⟨p, hp, rfl⟩ := hR
  exact localizationAt_mem_spec_of_le hp (le_adjoinInverse A f) (adjoinInverse_le (le_localizationAt A p) hu.2.2)

theorem spec_adjoinInverse {A : Subalgebra Λ K} {f : K} (hf : f ∈ A) (h0 : f ≠ 0) :
    spec (adjoinInverse A f) = {R | R ∈ spec A ∧ IsUnitIn R f} := by
  ext R
  exact ⟨fun h => mem_spec_and_isUnitIn_of_mem_spec_adjoinInverse hf h0 h, fun h => mem_spec_adjoinInverse_of_isUnitIn h.1 h.2⟩

theorem isHomogeneous_adjoinInverse {n : ℕ} (G : TorusGrading Λ K n) {A : Subalgebra Λ K} {f : K} (hf : f ∈ A) (h0 : f ≠ 0)
    (hA : G.IsHomogeneous A) {l₀ : Fin n → ℤ} (hl₀ : f ∈ G.pc l₀) : G.IsHomogeneous (adjoinInverse A f) := by
  intro x hx
  obtain ⟨m, hm⟩ := exists_pow_mul_mem_of_mem_adjoinInverse hf h0 hx
  have hfi : f⁻¹ ^ m ∈ G.pc (m • -l₀) := pow_mem_piece G (G.inv _ _ hl₀) m
  have key : ∀ y ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule A,
      f⁻¹ ^ m * y ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule (adjoinInverse A f) := by
    intro y hy
    refine Submodule.iSup_induction
      (motive := fun y => f⁻¹ ^ m * y ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule (adjoinInverse A f)) _ hy ?_ ?_ ?_
    · intro l y hy
      obtain ⟨h1, h2⟩ := Submodule.mem_inf.mp hy
      refine Submodule.mem_iSup_of_mem (m • -l₀ + l) (Submodule.mem_inf.mpr ⟨G.mul _ _ _ _ hfi h1, ?_⟩)
      show f⁻¹ ^ m * y ∈ adjoinInverse A f
      exact mul_mem (pow_mem (inv_mem_adjoinInverse A f) m) (le_adjoinInverse A f h2)
    · simp
    · intro y z hy hz
      rw [mul_add]
      exact add_mem hy hz
  have e : x = f⁻¹ ^ m * (f ^ m * x) := by
    rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ h0), one_mul]
  rw [e]
  exact key _ (hA hm)

theorem mem_range_algebraMap_of_mem {A : Subalgebra Λ K} {y : K} (h : y ∈ A) : y ∈ Set.range (algebraMap A K) :=
  ⟨⟨y, h⟩, rfl⟩

theorem exists_isIntegral_pow_mul_of_isIntegral_adjoinInverse {A : Subalgebra Λ K} {f x : K} (hf : f ∈ A) (h0 : f ≠ 0) (hx : IsIntegral (adjoinInverse A f) x) :
    ∃ N : ℕ, IsIntegral A (f ^ N * x) := by
  obtain ⟨p, hp, hpx⟩ := hx
  have hc : ∀ i, ∃ n : ℕ, f ^ n * (p.coeff i : K) ∈ A := fun i => exists_pow_mul_mem_of_mem_adjoinInverse hf h0 (p.coeff i).2
  choose n hn using hc
  set d := p.natDegree with hd
  let N := (Finset.range (d + 1)).sup n
  let P : Polynomial K := p.map (algebraMap (adjoinInverse A f) K)
  have hPd : P.natDegree = d := hp.natDegree_map _
  let q : Polynomial K := P.scaleRoots (f ^ N)
  refine ⟨N, ?_⟩
  have hqm : q.Monic := (Polynomial.monic_scaleRoots_iff _).2 (hp.map _)
  have hql : q ∈ Polynomial.lifts (algebraMap A K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [Polynomial.coeff_scaleRoots, hPd, Polynomial.coeff_map]
    apply mem_range_algebraMap_of_mem
    rcases lt_trichotomy i d with hi | rfl | hi
    · have hni : n i ≤ N := Finset.le_sup (f := n) (Finset.mem_range.2 (by omega))
      have e : (algebraMap (adjoinInverse A f) K (p.coeff i)) * (f ^ N) ^ (d - i) =
          (f ^ N) ^ (d - i - 1) * (f ^ (N - n i) * (f ^ n i * (p.coeff i : K))) := by
        have h3 : (f ^ N) ^ (d - i) = (f ^ N) ^ (d - i - 1) * (f ^ (N - n i) * f ^ n i) := by
          rw [← pow_add, Nat.sub_add_cancel hni, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d - i)]
        rw [h3]
        show (p.coeff i : K) * _ = _
        ring
      rw [e]
      exact mul_mem (pow_mem (pow_mem hf _) _) (mul_mem (pow_mem hf _) (hn i))
    · rw [Nat.sub_self, pow_zero, mul_one]
      have h1 : p.coeff p.natDegree = 1 := hp
      rw [h1, map_one]
      exact one_mem _
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi, map_zero, zero_mul]
      exact zero_mem _
  obtain ⟨q', hq', -, hq'm⟩ := Polynomial.lifts_and_degree_eq_and_monic hql hqm
  refine ⟨q', hq'm, ?_⟩
  rw [← Polynomial.eval_map, hq']
  have h2 := Polynomial.scaleRoots_eval₂_eq_zero (p := P) (RingHom.id K) (r := x) (s := f ^ N)
    (by rw [Polynomial.eval₂_id, Polynomial.eval_map]; exact hpx)
  exact h2

theorem isNormalAffineChart_adjoinInverse {A : Subalgebra Λ K} {f : K} (hA : IsNormalAffineChart A) (hf : f ∈ A) (h0 : f ≠ 0) :
    IsNormalAffineChart (adjoinInverse A f) := by
  classical
  obtain ⟨⟨t, ht⟩, hfr, hn⟩ := hA
  refine ⟨⟨insert f⁻¹ t, ?_⟩, ?_, ?_⟩
  · apply le_antisymm
    · rw [Finset.coe_insert]
      refine Algebra.adjoin_le (Set.insert_subset (inv_mem_adjoinInverse A f) fun x hx => le_adjoinInverse A f ?_)
      rw [← ht]
      exact Algebra.subset_adjoin hx
    · apply adjoinInverse_le
      · rw [← ht]
        exact Algebra.adjoin_mono (by rw [Finset.coe_insert]; exact Set.subset_insert _ _)
      · exact Algebra.subset_adjoin (by simp)
  · intro x
    obtain ⟨a, ha, b, hb, hb0, e⟩ := hfr x
    exact ⟨a, le_adjoinInverse A f ha, b, le_adjoinInverse A f hb, hb0, e⟩
  · intro x hx
    obtain ⟨N, hN⟩ := exists_isIntegral_pow_mul_of_isIntegral_adjoinInverse hf h0 hx
    exact (mem_adjoinInverse_iff hf h0).2 ⟨N, hn _ hN⟩

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousPrincipalNeighborhoods
