import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdjoinInverse
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Submodule Polynomial
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem mem_range_algebraMap_of_mem {A : Subalgebra k K} {y : K} (h : y ∈ A) : y ∈ Set.range (algebraMap A K) := ⟨⟨y, h⟩, rfl⟩

theorem exists_isIntegral_pow_mul_of_isIntegral_adjoinInv {A : Subalgebra k K} {f x : K} (hf : f ∈ A) (h0 : f ≠ 0) (hx : IsIntegral (adjoinInv A f) x) :
    ∃ N : ℕ, IsIntegral A (f ^ N * x) := by
  obtain ⟨p, hp, hpx⟩ := hx
  have hc : ∀ i, ∃ n : ℕ, f ^ n * (p.coeff i : K) ∈ A := fun i => (mem_adjoinInv_iff hf h0).1 (p.coeff i).2
  choose n hn using hc
  set d := p.natDegree with hd
  let N := (Finset.range (d + 1)).sup n
  let P : K[X] := p.map (algebraMap (adjoinInv A f) K)
  have hPd : P.natDegree = d := hp.natDegree_map _
  let q : K[X] := P.scaleRoots (f ^ N)
  refine ⟨N, ?_⟩
  have hqm : q.Monic := (monic_scaleRoots_iff _).2 (hp.map _)
  have hql : q ∈ Polynomial.lifts (algebraMap A K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]; intro i
    rw [coeff_scaleRoots, hPd, Polynomial.coeff_map]
    apply mem_range_algebraMap_of_mem
    rcases lt_trichotomy i d with hi | rfl | hi
    · have hni : n i ≤ N := Finset.le_sup (f := n) (Finset.mem_range.2 (by omega))
      have e : (algebraMap (adjoinInv A f) K (p.coeff i)) * (f ^ N) ^ (d - i) =
          (f ^ N) ^ (d - i - 1) * (f ^ (N - n i) * (f ^ n i * (p.coeff i : K))) := by
        have h3 : (f ^ N) ^ (d - i) = (f ^ N) ^ (d - i - 1) * (f ^ (N - n i) * f ^ n i) := by
          rw [← pow_add, Nat.sub_add_cancel hni, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d - i)]
        rw [h3]; show (p.coeff i : K) * _ = _; ring
      rw [e]
      exact mul_mem (pow_mem (pow_mem hf _) _) (mul_mem (pow_mem hf _) (hn i))
    · rw [Nat.sub_self, pow_zero, mul_one]
      have : p.coeff p.natDegree = 1 := hp
      rw [this, map_one]; exact one_mem _
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi, map_zero, zero_mul]; exact zero_mem _
  obtain ⟨q', hq', -, hq'm⟩ := Polynomial.lifts_and_degree_eq_and_monic hql hqm
  refine ⟨q', hq'm, ?_⟩
  rw [← Polynomial.eval_map, hq']
  have := scaleRoots_eval₂_eq_zero (p := P) (RingHom.id K) (r := x) (s := f ^ N)
    (by rw [eval₂_id, Polynomial.eval_map]; exact hpx)
  exact this

theorem inv_eq_pow_mul_inv_pow_mul {f b : K} (h0 : f ≠ 0) (n : ℕ) : b⁻¹ = f ^ n * (f ^ n * b)⁻¹ := by
  rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ h0), one_mul]

theorem mem_spec_and_isUnitIn_of_mem_spec_adjoinInv {A : Subalgebra k K} {f : K} (hf : f ∈ A) (h0 : f ≠ 0) {R : Subalgebra k K}
    (hR : R ∈ spec (adjoinInv A f)) : R ∈ spec A ∧ IsUnitIn R f := by
  obtain ⟨P, hP, rfl⟩ := hR
  let ι := Subalgebra.inclusion (le_adjoinInv A f)
  let fa : adjoinInv A f := ⟨f, le_adjoinInv A f hf⟩
  have hfa : fa ∉ P := by
    intro h
    apply hP.ne_top
    rw [Ideal.eq_top_iff_one]
    have : fa * ⟨f⁻¹, inv_mem_adjoinInv A f⟩ = 1 := Subtype.ext (mul_inv_cancel₀ h0)
    rw [← this]; exact P.mul_mem_right _ h
  have hp : (P.comap ι).IsPrime := Ideal.comap_isPrime ι P
  have hfp : (⟨f, hf⟩ : A) ∉ P.comap ι := fun h => hfa (Ideal.mem_comap.1 h)
  refine ⟨⟨P.comap ι, hp, le_antisymm ?_ ?_⟩, isUnitIn_localizationAt_of_not_mem hfa⟩
  · apply Algebra.adjoin_le
    apply Set.union_subset
    · exact adjoinInv_le (le_localizationAt A _) (isUnitIn_localizationAt_of_not_mem hfp).2.2
    · rintro _ ⟨b, hb, rfl⟩
      obtain ⟨n, hn⟩ := (mem_adjoinInv_iff hf h0).1 b.2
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
      exact mul_mem (le_localizationAt A _ (pow_mem hf n)) (isUnitIn_localizationAt_of_not_mem ha).2.2
  · apply Algebra.adjoin_le
    apply Set.union_subset
    · exact fun x hx => le_localizationAt _ P (le_adjoinInv A f hx)
    · rintro _ ⟨b, hb, rfl⟩
      exact Algebra.subset_adjoin (Or.inr ⟨ι b, fun h => hb (Ideal.mem_comap.2 h), rfl⟩)

theorem mem_spec_adjoinInv_of_isUnitIn {A : Subalgebra k K} {f : K} (hf : f ∈ A) (h0 : f ≠ 0) {R : Subalgebra k K}
    (hR : R ∈ spec A) (hu : IsUnitIn R f) : R ∈ spec (adjoinInv A f) := by
  obtain ⟨p, hp, rfl⟩ := hR
  let fA : A := ⟨f, hf⟩
  have hfp : fA ∉ p := fun h => not_isUnitIn_localizationAt_of_mem hp h hu
  have hfn : ∀ n : ℕ, fA ^ n ∉ p := fun n h => hfp (hp.mem_of_pow_mem _ h)
  let P : Ideal (adjoinInv A f) :=
    { carrier := {y | ∃ n : ℕ, ∃ a ∈ p, f ^ n * (y : K) = (a : K)}
      add_mem' := by
        rintro y z ⟨n, a, ha, e⟩ ⟨m, b, hb, e'⟩
        refine ⟨n + m, fA ^ m * a + fA ^ n * b, add_mem (p.mul_mem_left _ ha) (p.mul_mem_left _ hb), ?_⟩
        show f ^ (n + m) * ((y : K) + z) = f ^ m * (a : K) + f ^ n * (b : K)
        rw [← e, ← e']; ring
      zero_mem' := ⟨0, 0, zero_mem _, by simp⟩
      smul_mem' := by
        rintro c y ⟨n, a, ha, e⟩
        obtain ⟨l, hl⟩ := (mem_adjoinInv_iff hf h0).1 c.2
        refine ⟨l + n, ⟨_, hl⟩ * a, p.mul_mem_left _ ha, ?_⟩
        show f ^ (l + n) * ((c : K) * y) = (f ^ l * c) * (a : K)
        rw [← e]; ring }
  have memP : ∀ y : adjoinInv A f, y ∈ P ↔ ∃ n : ℕ, ∃ a ∈ p, f ^ n * (y : K) = (a : K) := fun _ => Iff.rfl
  have key : ∀ (y : adjoinInv A f) (l : ℕ) (hl : f ^ l * (y : K) ∈ A), y ∈ P → (⟨_, hl⟩ : A) ∈ p := by
    rintro y l hl ⟨n, a, ha, e⟩
    have : fA ^ n * ⟨_, hl⟩ = fA ^ l * a := Subtype.ext (by
      show f ^ n * (f ^ l * (y : K)) = f ^ l * (a : K)
      rw [← e]; ring)
    have h2 : fA ^ n * ⟨_, hl⟩ ∈ p := by rw [this]; exact p.mul_mem_left _ ha
    exact (hp.mem_or_mem h2).resolve_left (hfn n)
  have hP : P.IsPrime := by
    refine ⟨?_, ?_⟩
    · rw [Ne, Ideal.eq_top_iff_one]
      intro h
      have := key 1 0 (by simp [one_mem]) h
      apply hfn 0; convert this using 1; exact Subtype.ext (by simp)
    · intro y z hyz
      obtain ⟨l, hl⟩ := (mem_adjoinInv_iff hf h0).1 y.2
      obtain ⟨m, hm⟩ := (mem_adjoinInv_iff hf h0).1 z.2
      have hmem : f ^ (l + m) * ((y * z : adjoinInv A f) : K) ∈ A := by
        have : f ^ (l + m) * ((y : K) * z) = (f ^ l * y) * (f ^ m * z) := by ring
        show f ^ (l + m) * ((y : K) * z) ∈ A
        rw [this]; exact mul_mem hl hm
      have hyz' := key (y * z) (l + m) hmem hyz
      have e : (⟨_, hmem⟩ : A) = ⟨_, hl⟩ * ⟨_, hm⟩ := Subtype.ext (by
        show f ^ (l + m) * ((y : K) * z) = (f ^ l * y) * (f ^ m * z); ring)
      rw [e] at hyz'
      rcases hp.mem_or_mem hyz' with h | h
      · exact Or.inl ⟨l, _, h, rfl⟩
      · exact Or.inr ⟨m, _, h, rfl⟩
  refine ⟨P, hP, le_antisymm ?_ ?_⟩
  · apply Algebra.adjoin_le
    apply Set.union_subset
    · exact fun x hx => le_localizationAt _ P (le_adjoinInv A f hx)
    · rintro _ ⟨b, hb, rfl⟩
      refine Algebra.subset_adjoin (Or.inr ⟨⟨b, le_adjoinInv A f b.2⟩, ?_, rfl⟩)
      rintro ⟨n, a, ha, e⟩
      have : fA ^ n * b = a := Subtype.ext (by simpa [fA] using e)
      rw [← this] at ha
      exact (hp.mem_or_mem ha).elim (hfn n) hb
  · apply Algebra.adjoin_le
    apply Set.union_subset
    · exact adjoinInv_le (le_localizationAt A _) hu.2.2
    · rintro _ ⟨b, hb, rfl⟩
      obtain ⟨l, hl⟩ := (mem_adjoinInv_iff hf h0).1 b.2
      have ha : (⟨_, hl⟩ : A) ∉ p := fun h => hb ⟨l, _, h, rfl⟩
      show (b : K)⁻¹ ∈ _
      rw [inv_eq_pow_mul_inv_pow_mul h0 l]
      exact mul_mem (le_localizationAt A _ (pow_mem hf l)) (isUnitIn_localizationAt_of_not_mem ha).2.2

theorem isNormalAffineChart_adjoinInv_and_spec_eq {A : Subalgebra k K} {f : K} (hA : IsNormalAffineChart A) (hf : f ∈ A) (h0 : f ≠ 0) :
    IsNormalAffineChart (adjoinInv A f) ∧ spec (adjoinInv A f) = {R ∈ spec A | IsUnitIn R f} := by
  classical
  obtain ⟨⟨t, ht⟩, hfr, hn⟩ := hA
  refine ⟨⟨⟨insert f⁻¹ t, ?_⟩, ?_, ?_⟩, ?_⟩
  · apply le_antisymm
    · rw [Finset.coe_insert]
      refine Algebra.adjoin_le (Set.insert_subset (inv_mem_adjoinInv A f) fun x hx => le_adjoinInv A f ?_)
      rw [← ht]; exact Algebra.subset_adjoin hx
    · apply adjoinInv_le
      · rw [← ht]; exact Algebra.adjoin_mono (by rw [Finset.coe_insert]; exact Set.subset_insert _ _)
      · exact Algebra.subset_adjoin (by simp)
  · intro x
    obtain ⟨a, ha, b, hb, hb0, e⟩ := hfr x
    exact ⟨a, le_adjoinInv A f ha, b, le_adjoinInv A f hb, hb0, e⟩
  · intro x hx
    obtain ⟨N, hN⟩ := exists_isIntegral_pow_mul_of_isIntegral_adjoinInv hf h0 hx
    exact (mem_adjoinInv_iff hf h0).2 ⟨N, hn _ hN⟩
  · ext R
    exact ⟨mem_spec_and_isUnitIn_of_mem_spec_adjoinInv hf h0, fun h => mem_spec_adjoinInv_of_isUnitIn hf h0 h.1 h.2⟩
end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart
