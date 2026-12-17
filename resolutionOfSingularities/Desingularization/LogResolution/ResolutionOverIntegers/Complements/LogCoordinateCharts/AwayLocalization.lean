import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.BoundaryChartCovering
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.AwayLocalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Submodule Polynomial
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem le_localizationAt (A : Subalgebra k K) (p : Ideal A) : A ≤ localizationAt A p := fun _ hx =>
  Algebra.subset_adjoin (Or.inl hx)

theorem coe_ne_zero_of_not_mem {A : Subalgebra k K} {p : Ideal A} {b : A} (hb : b ∉ p) : (b : K) ≠ 0 :=
  fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact zero_mem _)

theorem mem_localizationAt_iff {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) {x : K} :
    x ∈ localizationAt A p ↔ ∃ a b : A, b ∉ p ∧ x = a / b := by
  have h1 : (1 : A) ∉ p := (Ideal.ne_top_iff_one p).1 hp.ne_top
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨b, hb, rfl⟩
      · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
      · exact ⟨1, b, hb, by simp⟩
    | algebraMap r => exact ⟨algebraMap k A r, 1, h1, by simp⟩
    | add x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a
      obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * t + s * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by
        push_cast; rw [div_add_div _ _ (coe_ne_zero_of_not_mem hs) (coe_ne_zero_of_not_mem ht)]⟩
    | mul x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a
      obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by
        push_cast; rw [div_mul_div_comm]⟩
  · rintro ⟨a, b, hb, rfl⟩
    rw [div_eq_mul_inv]
    exact mul_mem (le_localizationAt A p a.2) (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩))

theorem isUnitIn_localizationAt_of_not_mem {A : Subalgebra k K} {p : Ideal A} {b : A} (hb : b ∉ p) :
    IsUnitIn (localizationAt A p) (b : K) :=
  ⟨le_localizationAt _ p b.2, coe_ne_zero_of_not_mem hb, Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)⟩

theorem le_away (A : Subalgebra k K) (f : K) : A ≤ away A f := fun _ hx =>
  Algebra.subset_adjoin (Or.inl hx)

theorem inv_mem_away (A : Subalgebra k K) (f : K) : f⁻¹ ∈ away A f :=
  Algebra.subset_adjoin (Or.inr rfl)

theorem away_le_of_inv_mem {A C : Subalgebra k K} {f : K} (h : A ≤ C) (hf : f⁻¹ ∈ C) : away A f ≤ C :=
  Algebra.adjoin_le (Set.union_subset h (Set.singleton_subset_iff.2 hf))

theorem mem_away_iff {A : Subalgebra k K} {f x : K} (hf : f ∈ A) (h0 : f ≠ 0) :
    x ∈ away A f ↔ ∃ n : ℕ, f ^ n * x ∈ A := by
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · exact ⟨0, by rw [pow_zero, one_mul]; exact hx⟩
      · rw [Set.mem_singleton_iff.1 hx]
        exact ⟨1, by rw [pow_one, mul_inv_cancel₀ h0]; exact one_mem _⟩
    | algebraMap r => exact ⟨0, by simpa using A.algebraMap_mem r⟩
    | add x y _ _ a b =>
      obtain ⟨n, hn⟩ := a
      obtain ⟨m, hm⟩ := b
      refine ⟨n + m, ?_⟩
      have : f ^ (n + m) * (x + y) = f ^ m * (f ^ n * x) + f ^ n * (f ^ m * y) := by ring
      rw [this]
      exact add_mem (mul_mem (pow_mem hf _) hn) (mul_mem (pow_mem hf _) hm)
    | mul x y _ _ a b =>
      obtain ⟨n, hn⟩ := a
      obtain ⟨m, hm⟩ := b
      refine ⟨n + m, ?_⟩
      have : f ^ (n + m) * (x * y) = (f ^ n * x) * (f ^ m * y) := by ring
      rw [this]
      exact mul_mem hn hm
  · rintro ⟨n, hn⟩
    have : x = (f⁻¹) ^ n * (f ^ n * x) := by
      rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ h0), one_mul]
    rw [this]
    exact mul_mem (pow_mem (inv_mem_away A f) _) (le_away A f hn)

theorem not_isUnitIn_localizationAt_of_mem {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) {a : A} (ha : a ∈ p) :
    ¬ IsUnitIn (localizationAt A p) (a : K) := by
  rintro ⟨-, h0, hi⟩
  obtain ⟨c, s, hs, e⟩ := (mem_localizationAt_iff hp).1 hi
  apply hs
  have h1 : (c : K) = (a : K)⁻¹ * s := by rw [e, div_mul_cancel₀ _ (coe_ne_zero_of_not_mem hs)]
  have : s = a * c := Subtype.ext (by
    show (s : K) = a * c
    rw [h1, ← mul_assoc, mul_inv_cancel₀ h0, one_mul])
  rw [this]
  exact p.mul_mem_right _ ha

theorem exists_isUnitIn_subset_away_of_mem_spec {A R : Subalgebra k K} {T : Set K} (hR : R ∈ spec A) (hT : T.Finite) (hTR : T ⊆ R) :
    ∃ f ∈ A, IsUnitIn R f ∧ T ⊆ away A f := by
  obtain ⟨p, hp, rfl⟩ := hR
  classical
  obtain ⟨F, rfl⟩ := hT.exists_finset_coe
  clear hT
  have key : ∃ f : A, f ∉ p ∧ ∀ t ∈ (F : Set K), (f : K) * t ∈ A := by
    induction F using Finset.induction_on with
    | empty => exact ⟨1, (Ideal.ne_top_iff_one p).1 hp.ne_top, by simp⟩
    | insert a F ha ih =>
      obtain ⟨f, hf, hF⟩ := ih (fun x hx => hTR (by simp [hx]))
      obtain ⟨b, s, hs, e⟩ :=
        (mem_localizationAt_iff hp).1 (hTR (Finset.mem_coe.2 (Finset.mem_insert_self a F)))
      refine ⟨f * s, fun h => (hp.mem_or_mem h).elim hf hs, ?_⟩
      intro t ht
      rw [Finset.coe_insert] at ht
      rcases ht with rfl | ht
      · have : ((f * s : A) : K) * t = f * b := by
          rw [e]; push_cast; field_simp [coe_ne_zero_of_not_mem hs]
        rw [this]
        exact mul_mem f.2 b.2
      · have : ((f * s : A) : K) * t = s * (f * t) := by push_cast; ring
        rw [this]
        exact mul_mem s.2 (hF t ht)
  obtain ⟨f, hf, hF⟩ := key
  exact ⟨f, f.2, isUnitIn_localizationAt_of_not_mem hf, fun t ht =>
    (mem_away_iff f.2 (coe_ne_zero_of_not_mem hf)).2 ⟨1, by rw [pow_one]; exact hF t ht⟩⟩

theorem mem_range_algebraMap_of_mem {A : Subalgebra k K} {y : K} (h : y ∈ A) :
    y ∈ Set.range (algebraMap A K) := ⟨⟨y, h⟩, rfl⟩

theorem exists_isIntegral_pow_mul_of_isIntegral_away {A : Subalgebra k K} {f x : K} (hf : f ∈ A) (h0 : f ≠ 0)
    (hx : IsIntegral (away A f) x) :
    ∃ N : ℕ, IsIntegral A (f ^ N * x) := by
  obtain ⟨p, hp, hpx⟩ := hx
  have hc : ∀ i, ∃ n : ℕ, f ^ n * (p.coeff i : K) ∈ A := fun i =>
    (mem_away_iff hf h0).1 (p.coeff i).2
  choose n hn using hc
  set d := p.natDegree with hd
  let N := (Finset.range (d + 1)).sup n
  let P : K[X] := p.map (algebraMap (away A f) K)
  have hPd : P.natDegree = d := hp.natDegree_map _
  let q : K[X] := P.scaleRoots (f ^ N)
  refine ⟨N, ?_⟩
  have hqm : q.Monic := (monic_scaleRoots_iff _).2 (hp.map _)
  have hql : q ∈ Polynomial.lifts (algebraMap A K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [coeff_scaleRoots, hPd, Polynomial.coeff_map]
    apply mem_range_algebraMap_of_mem
    rcases lt_trichotomy i d with hi | rfl | hi
    · have hni : n i ≤ N := Finset.le_sup (f := n) (Finset.mem_range.2 (by omega))
      have e : (algebraMap (away A f) K (p.coeff i)) * (f ^ N) ^ (d - i) =
          (f ^ N) ^ (d - i - 1) * (f ^ (N - n i) * (f ^ n i * (p.coeff i : K))) := by
        have h3 : (f ^ N) ^ (d - i) = (f ^ N) ^ (d - i - 1) * (f ^ (N - n i) * f ^ n i) := by
          rw [← pow_add, Nat.sub_add_cancel hni, ← pow_succ,
            Nat.sub_add_cancel (by omega : 1 ≤ d - i)]
        rw [h3]
        show (p.coeff i : K) * _ = _
        ring
      rw [e]
      exact mul_mem (pow_mem (pow_mem hf _) _) (mul_mem (pow_mem hf _) (hn i))
    · rw [Nat.sub_self, pow_zero, mul_one]
      have : p.coeff p.natDegree = 1 := hp
      rw [this, map_one]
      exact one_mem _
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi, map_zero, zero_mul]
      exact zero_mem _
  obtain ⟨q', hq', -, hq'm⟩ := Polynomial.lifts_and_degree_eq_and_monic hql hqm
  refine ⟨q', hq'm, ?_⟩
  rw [← Polynomial.eval_map, hq']
  exact scaleRoots_eval₂_eq_zero (p := P) (RingHom.id K) (r := x) (s := f ^ N)
    (by rw [eval₂_id, Polynomial.eval_map]; exact hpx)

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.AwayLocalization
