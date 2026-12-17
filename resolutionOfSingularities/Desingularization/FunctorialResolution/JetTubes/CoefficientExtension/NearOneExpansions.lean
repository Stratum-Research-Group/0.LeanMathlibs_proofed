import Desingularization.FunctorialResolution.JetTubes.CoefficientExtension.Normalization
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes.CoefficientExtension

open MvPolynomial Desingularization.SemistableReduction.BallPresentations Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.Functorial.StableCharts

noncomputable section

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r L : ℕ}

def HasGenericValue (c : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (v : K) : Prop :=
  ∃ P Q : MvPolynomial (Coordinate r L) K, eval identityValue Q ≠ 0 ∧ c * Desingularization.Functorial.StableCharts.ofPolynomial r L K Q = Desingularization.Functorial.StableCharts.ofPolynomial r L K P ∧ eval identityValue P = v * eval identityValue Q

theorem hasGenericValue_mul {c₁ c₂ : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} {v₁ v₂ : K} (h₁ : HasGenericValue c₁ v₁) (h₂ : HasGenericValue c₂ v₂) : HasGenericValue (c₁ * c₂) (v₁ * v₂) := by
  obtain ⟨P₁, Q₁, hQ₁, h₁c, h₁v⟩ := h₁
  obtain ⟨P₂, Q₂, hQ₂, h₂c, h₂v⟩ := h₂
  refine ⟨P₁ * P₂, Q₁ * Q₂, ?_, ?_, ?_⟩
  · rw [map_mul]
    exact mul_ne_zero hQ₁ hQ₂
  · rw [map_mul, map_mul, ← h₁c, ← h₂c]
    ring
  · rw [map_mul, map_mul, h₁v, h₂v]
    ring

theorem hasGenericValue_algebraMap (a : K) : HasGenericValue (algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) a) a := by
  refine ⟨C a, 1, by simp, ?_, by simp⟩
  rw [map_one, mul_one, algebraMap_base_field]

theorem hasGenericValue_one : HasGenericValue (1 : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) 1 := by
  have h := hasGenericValue_algebraMap (r := r) (L := L) (K := K) (1 : K)
  rwa [map_one] at h

theorem hasGenericValue_pow {c : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} {v : K} (h : HasGenericValue c v) (n : ℕ) : HasGenericValue (c ^ n) (v ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact hasGenericValue_one
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact hasGenericValue_mul ih h

theorem hasGenericValue_inv {c : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} {v : K} (h : HasGenericValue c v) (hv : v ≠ 0) : HasGenericValue c⁻¹ v⁻¹ := by
  obtain ⟨P, Q, hQ, hc, hPv⟩ := h
  have hinj : Function.Injective (Desingularization.Functorial.StableCharts.ofPolynomial r L K) :=
    IsFractionRing.injective _ _
  have hP : eval identityValue P ≠ 0 := by
    rw [hPv]
    exact mul_ne_zero hv hQ
  have hP0 : Desingularization.Functorial.StableCharts.ofPolynomial r L K P ≠ 0 := by
    intro h0
    apply hP
    rw [(map_eq_zero_iff _ hinj).mp h0, map_zero]
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hc
    exact hP0 hc.symm
  refine ⟨Q, P, hP, ?_, ?_⟩
  · rw [← hc, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
  · rw [hPv, ← mul_assoc, inv_mul_cancel₀ hv, one_mul]

theorem hasGenericValue_action {ρ : LinearRepresentationData k r L} {α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} (hact : IsRationalAction ρ α) (f : K) : HasGenericValue (α f) f := by
  exact hact.identity f

theorem hasGenericValue_unique {c : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} {v w : K} (h₁ : HasGenericValue c v) (h₂ : HasGenericValue c w) : v = w := by
  obtain ⟨P₁, Q₁, hQ₁, h₁c, h₁v⟩ := h₁
  obtain ⟨P₂, Q₂, hQ₂, h₂c, h₂v⟩ := h₂
  have hinj : Function.Injective (Desingularization.Functorial.StableCharts.ofPolynomial r L K) :=
    IsFractionRing.injective _ _
  have e : P₁ * Q₂ = P₂ * Q₁ := hinj (by rw [map_mul, map_mul, ← h₁c, ← h₂c]; ring)
  have e' := congrArg (eval identityValue) e
  rw [map_mul, map_mul, h₁v, h₂v] at e'
  have h0 : (v - w) * (eval identityValue Q₁ * eval identityValue Q₂) = 0 := by
    linear_combination e'
  rcases mul_eq_zero.mp h0 with h | h
  · exact sub_eq_zero.mp h
  · exact absurd h (mul_ne_zero hQ₁ hQ₂)

private theorem exists_sub_C_eval_eq_sum {R : Type*} [CommRing R] [Fintype (Coordinate r L)]
    (Q : MvPolynomial (Coordinate r L) R) :
    ∃ q : Coordinate r L → MvPolynomial (Coordinate r L) R,
      Q - C (eval identityValue Q) = ∑ x, (X x - C (identityValue x)) * q x := by
  classical
  refine MvPolynomial.induction_on (motive := fun Q => ∃ q : Coordinate r L → MvPolynomial (Coordinate r L) R,
      Q - C (eval identityValue Q) = ∑ x, (X x - C (identityValue x)) * q x) Q ?_ ?_ ?_
  · intro a
    exact ⟨0, by simp⟩
  · rintro p q ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, ?_⟩
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ← ha, ← hb, map_add]
    ring
  · rintro p i ⟨a, ha⟩
    refine ⟨fun x => a x * X i + if x = i then C (eval identityValue p) else 0, ?_⟩
    have h1 : ∑ x, (X x - C (identityValue x)) * (a x * X i) =
        (p - C (eval identityValue p)) * X i := by
      rw [ha, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => by ring
    have h2 : ∑ x, (X x - C (identityValue x)) * (if x = i then C (eval identityValue p) else 0) =
        (X i - C (identityValue i)) * C (eval identityValue p) := by
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [mul_add, Finset.sum_add_distrib]
    rw [h1, h2, map_mul, eval_X, C_mul]
    ring

theorem exists_taylor_expansion {R : Type*} [CommRing R] (Q : MvPolynomial (Coordinate r L) R) (hQ : eval identityValue Q = 0) :
    ∃ (Sx : Finset (Coordinate r L)) (q : Coordinate r L → MvPolynomial (Coordinate r L) R), Q = ∑ x ∈ Sx, (X x - C (identityValue x)) * q x := by
  classical
  haveI : Fintype (Coordinate r L) := Fintype.ofFinite _
  obtain ⟨q, hq⟩ := exists_sub_C_eval_eq_sum Q
  rw [hQ, map_zero, sub_zero] at hq
  exact ⟨Finset.univ, q, hq⟩

theorem exists_expansion_of_value_one (A : Subalgebra k K) {c : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} (hc : c ∈ coordinateRing r L A) (hv : HasGenericValue c 1) :
    ∃ (Sx : Finset (Coordinate r L)) (cx : Coordinate r L → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K), (∀ x, cx x ∈ coordinateRing r L A) ∧
      c = 1 + ∑ x ∈ Sx, algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (X x - C (identityValue x)) * cx x := by
  obtain ⟨P, N, hPN⟩ := hasPowerDenominator_det_of_mem A hc
  obtain ⟨P', Q, hQ, hcQ, hPQ⟩ := hv
  rw [one_mul] at hPQ
  have hDK : Desingularization.Functorial.StableCharts.toFunctionField r L A (determinant r L A) =
      Desingularization.Functorial.StableCharts.ofPolynomial r L K (determinant r L K) := toFunctionField_det A
  have hD0 : Desingularization.Functorial.StableCharts.toFunctionField r L A (determinant r L A) ≠ 0 := by
    rw [hDK]
    exact det_ne_zero K
  have hinjK : Function.Injective (Desingularization.Functorial.StableCharts.ofPolynomial r L K) :=
    IsFractionRing.injective _ _
  have hPK : MvPolynomial.map A.val.toRingHom P * Q = determinant r L K ^ N * P' := by
    apply hinjK
    rw [map_mul, map_mul, map_pow, ← toFunctionField_apply, ← hPN, ← hDK, ← hcQ]
    ring
  have hevP : eval identityValue P = 1 := by
    have h3 := congrArg (eval identityValue) hPK
    rw [map_mul, map_mul, map_pow, eval_identity_map, det_eval_identity, one_pow, one_mul, hPQ] at h3
    have h4 : A.val.toRingHom (eval identityValue P) = 1 := mul_right_cancel₀ hQ (h3.trans (one_mul _).symm)
    exact Subtype.ext h4
  have hev0 : eval identityValue (P - determinant r L A ^ N) = 0 := by
    rw [map_sub, map_pow, hevP, det_eval_identity, one_pow, sub_self]
  obtain ⟨Sx, q, hq⟩ := exists_taylor_expansion _ hev0
  have hT : ∀ x, Desingularization.Functorial.StableCharts.toFunctionField r L A (X x - C (identityValue x)) =
      algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (X x - C (identityValue x)) := by
    intro x
    rw [toFunctionField_apply, map_sub, map_X, map_C, map_identityCoordinate]
  have key := congrArg (Desingularization.Functorial.StableCharts.toFunctionField r L A) hq
  rw [map_sub, map_pow, map_sum] at key
  simp only [map_mul, hT] at key
  rw [← hPN] at key
  have hinvmem := det_inv_mem (r := r) (L := L) A
  refine ⟨Sx, fun x => (Desingularization.Functorial.StableCharts.toFunctionField r L A (determinant r L A))⁻¹ ^ N *
    Desingularization.Functorial.StableCharts.toFunctionField r L A (q x),
    fun x => Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hinvmem _) (toFunctionField_mem A _), ?_⟩
  generalize Desingularization.Functorial.StableCharts.toFunctionField r L A (determinant r L A) = D at hD0 key ⊢
  have hDN : D⁻¹ ^ N * D ^ N = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hD0, one_pow]
  have hc' : c = 1 + D⁻¹ ^ N * (c * D ^ N - D ^ N) := by
    linear_combination (1 - c) * hDN
  conv_lhs => rw [hc']
  rw [key, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun x _ => by ring

theorem extRing_mono {A B : Subalgebra k K} (h : A ≤ B) : coordinateRing r L A ≤ coordinateRing r L B := by
  unfold coordinateRing
  apply Algebra.adjoin_mono
  apply Set.union_subset_union_left
  apply Set.union_subset_union_left
  exact Set.image_mono h

theorem extRingAway_le {A B : Subalgebra k K} {h h' : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} (hB : coordinateRing r L A ≤ localizedCoordinateRing r L B h') (hinv : h⁻¹ ∈ localizedCoordinateRing r L B h') :
    localizedCoordinateRing r L A h ≤ localizedCoordinateRing r L B h' := by
  exact Algebra.adjoin_le (Set.union_subset hB (Set.singleton_subset_iff.mpr hinv))

theorem extRing_le_extRingAway {A B : Subalgebra k K} (h : A ≤ B) (h' : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) : coordinateRing r L A ≤ localizedCoordinateRing r L B h' := by
  exact fun x hx => mem_away_of_mem B h' (extRing_mono h hx)

theorem algebraMap_mem_extRing (A : Subalgebra k K) {a : K} (ha : a ∈ A) : algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) a ∈ coordinateRing r L A := by
  exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨a, ha, rfl⟩))

theorem exists_pow_mul_mem_extRing (B : Subalgebra k K) {h c : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} (hh : h ∈ coordinateRing r L B) (hc : c ∈ localizedCoordinateRing r L B h) :
    ∃ n, ∀ m, n ≤ m → h ^ m * c ∈ coordinateRing r L B := by
  have hc' : c ∈ Algebra.adjoin k ((coordinateRing r L B : Set (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)) ∪ {h⁻¹}) := hc
  clear hc
  induction hc' using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact ⟨0, fun m _ => Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hh m) hx⟩
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      refine ⟨1, fun m hm => ?_⟩
      by_cases h0 : h = 0
      · subst h0
        simp
      · obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hm
        rw [add_comm, pow_succ, mul_assoc, mul_inv_cancel₀ h0, mul_one]
        exact Subalgebra.pow_mem _ hh _
  | algebraMap a =>
    exact ⟨0, fun m _ => Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hh m) (Subalgebra.algebraMap_mem _ a)⟩
  | add x y _ _ hx hy =>
    obtain ⟨n₁, hn₁⟩ := hx
    obtain ⟨n₂, hn₂⟩ := hy
    refine ⟨max n₁ n₂, fun m hm => ?_⟩
    rw [mul_add]
    exact add_mem (hn₁ m (le_of_max_le_left hm)) (hn₂ m (le_of_max_le_right hm))
  | mul x y _ _ hx hy =>
    obtain ⟨n₁, hn₁⟩ := hx
    obtain ⟨n₂, hn₂⟩ := hy
    refine ⟨n₁ + n₂, fun m hm => ?_⟩
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hm
    have e : h ^ (n₁ + n₂ + m') * (x * y) = (h ^ (n₁ + m') * x) * (h ^ n₂ * y) := by ring
    rw [e]
    exact Subalgebra.mul_mem _ (hn₁ _ (by omega)) (hn₂ _ le_rfl)

theorem exists_pow_mul_mem_extRing_fintype (B : Subalgebra k K) {h : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} (hh : h ∈ coordinateRing r L B) {E : Type*} [Fintype E]
    (c : E → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (hc : ∀ e, c e ∈ localizedCoordinateRing r L B h) : ∃ n, ∀ m, n ≤ m → ∀ e, h ^ m * c e ∈ coordinateRing r L B := by
  classical
  choose n hn using fun e => exists_pow_mul_mem_extRing B hh (hc e)
  exact ⟨Finset.univ.sup n, fun m hm e => hn e m ((Finset.le_sup (Finset.mem_univ e)).trans hm)⟩

def GeneratesUnitIdeal (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)) (s : Set (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)) : Prop :=
  (1 : R) ∈ Ideal.span {x : R | (x : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) ∈ s}

theorem combination_mem_span {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)} {s : Set (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)} {Λ : Type*} (t : Finset Λ)
    (c f : Λ → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (hc : ∀ w, c w ∈ R) (hf : ∀ w ∈ t, f w ∈ R) (hs : ∀ w ∈ t, f w ∈ s)
    (hx : ∑ w ∈ t, c w * f w ∈ R) :
    (⟨∑ w ∈ t, c w * f w, hx⟩ : R) ∈ Ideal.span {x : R | (x : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) ∈ s} := by
  have e : (⟨∑ w ∈ t, c w * f w, hx⟩ : R) =
      ∑ w ∈ t.attach, (⟨c w.1, hc w.1⟩ : R) * ⟨f w.1, hf w.1 w.2⟩ := by
    apply Subtype.ext
    simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul]
    exact (Finset.sum_attach t (fun w => c w * f w)).symm
  rw [e]
  exact Ideal.sum_mem _ fun w _ => Ideal.mul_mem_left _ _ (Ideal.subset_span (hs w.1 w.2))

theorem generatesUnitIdeal_of_sum_eq_one {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)} {s : Set (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)} {Λ : Type*} (t : Finset Λ)
    (c f : Λ → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (hc : ∀ w, c w ∈ R) (hf : ∀ w ∈ t, f w ∈ R) (hs : ∀ w ∈ t, f w ∈ s)
    (e : ∑ w ∈ t, c w * f w = 1) : GeneratesUnitIdeal R s := by
  unfold GeneratesUnitIdeal
  have hx : ∑ w ∈ t, c w * f w ∈ R := e ▸ R.one_mem
  have h1 : (⟨∑ w ∈ t, c w * f w, hx⟩ : R) = 1 := Subtype.ext e
  rw [← h1]
  exact combination_mem_span t c f hc hf hs hx

theorem exists_sum_eq_one_of_generatesUnitIdeal {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)} {Λ : Type*} (t : Finset Λ) (f : Λ → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)
    (hf : ∀ w ∈ t, f w ∈ R) (hU : GeneratesUnitIdeal R (f '' (t : Set Λ))) :
    ∃ c : Λ → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K, (∀ w, c w ∈ R) ∧ ∑ w ∈ t, c w * f w = 1 := by
  classical
  suffices H : ∀ z ∈ Ideal.span {x : R | (x : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) ∈ f '' (t : Set Λ)},
      ∃ d : Λ → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K, (∀ w, d w ∈ R) ∧ ∑ w ∈ t, d w * f w = z by
    obtain ⟨d, hd, e⟩ := H 1 hU
    exact ⟨d, hd, by rw [e]; rfl⟩
  intro z hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w₀, hw₀, e⟩ := hx
    refine ⟨fun w => if w = w₀ then 1 else 0, fun w => ?_, ?_⟩
    · show (if w = w₀ then (1 : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) else 0) ∈ R
      split_ifs
      · exact R.one_mem
      · exact R.zero_mem
    · simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_coe.mp hw₀, if_true]
      exact e
  | zero => exact ⟨0, fun _ => R.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨d₁, hd₁, e₁⟩ := hx
    obtain ⟨d₂, hd₂, e₂⟩ := hy
    refine ⟨d₁ + d₂, fun w => R.add_mem (hd₁ w) (hd₂ w), ?_⟩
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, e₁, e₂]
    rfl
  | smul a x _ hx =>
    obtain ⟨d, hd, e⟩ := hx
    refine ⟨fun w => (a : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) * d w, fun w => R.mul_mem a.2 (hd w), ?_⟩
    simp only [mul_assoc, ← Finset.mul_sum, e]
    rfl

theorem generatesUnitIdeal_pow {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)} {s : Set (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)} (hU : GeneratesUnitIdeal R s) (n : ℕ) :
    GeneratesUnitIdeal R ((fun x => x ^ n) '' s) := by
  unfold GeneratesUnitIdeal at hU ⊢
  have htop : Ideal.span {x : R | (x : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) ∈ s} = ⊤ := (Ideal.eq_top_iff_one _).mpr hU
  have hpow := Ideal.span_pow_eq_top _ htop n
  rw [← Ideal.eq_top_iff_one, eq_top_iff, ← hpow]
  apply Ideal.span_mono
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨(y : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K), hy, by simp⟩

theorem generatesUnitIdeal_of_span {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)} {s s' : Set (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)} (hU : GeneratesUnitIdeal R s)
    (h : ∀ y : R, (y : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) ∈ s → y ∈ Ideal.span {x : R | (x : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) ∈ s'}) : GeneratesUnitIdeal R s' := by
  unfold GeneratesUnitIdeal at hU ⊢
  exact Ideal.span_le.mpr (fun y hy => h y hy) hU

theorem generatesUnitIdeal_mono {R R' : Subalgebra k (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)} (hle : R ≤ R') {s : Set (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)} (hU : GeneratesUnitIdeal R s) : GeneratesUnitIdeal R' s := by
  unfold GeneratesUnitIdeal at hU ⊢
  have h1 := Ideal.mem_map_of_mem (Subalgebra.inclusion hle) hU
  rw [map_one, Ideal.map_span] at h1
  refine Ideal.span_mono ?_ h1
  rintro _ ⟨y, hy, rfl⟩
  exact hy

structure IsNearOneChartSystem {ι Λ : Type} [Fintype Λ] (α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (Ch : ι → Subalgebra k K) (ci cj : Λ → ι)
    (h : Λ → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) : Prop where
  isCharts : IsChartCover α Ch ci cj h
  exists_value_one : ∀ i, ∃ w, ci w = i ∧ cj w = i ∧ HasGenericValue (h w) 1
  ne_zero : ∀ w, h w ≠ 0

theorem IsNearOneChartSystem.generatesUnitIdeal {ι Λ : Type} [Fintype Λ] {α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} {Ch : ι → Subalgebra k K} {ci cj : Λ → ι}
    {h : Λ → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} (hS : IsNearOneChartSystem α Ch ci cj h) (i : ι) : GeneratesUnitIdeal (coordinateRing r L (Ch i)) {x | ∃ w, ci w = i ∧ h w = x} := by
  classical
  obtain ⟨c, hc, e⟩ := hS.isCharts.partition_unity i
  refine generatesUnitIdeal_of_sum_eq_one _ c h hc ?_ ?_ e
  · intro w hw
    have hw' : ci w = i := by simpa using hw
    rw [← hw']
    exact hS.isCharts.mem_coordinateRing w
  · intro w hw
    have hw' : ci w = i := by simpa using hw
    exact ⟨w, hw', rfl⟩

theorem IsNearOneChartSystem.exists_near_one_expansion {ι Λ : Type} [Fintype Λ] {α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} {Ch : ι → Subalgebra k K} {ci cj : Λ → ι}
    {h : Λ → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} (hS : IsNearOneChartSystem α Ch ci cj h) :
    ∀ i, ∃ w, ci w = i ∧ cj w = i ∧ ∃ (Sx : Finset (Coordinate r L)) (cx : Coordinate r L → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K),
      (∀ x, cx x ∈ coordinateRing r L (Ch i)) ∧
      h w = 1 + ∑ x ∈ Sx, (algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (X x - C (identityValue x))) * cx x := by
  intro i
  obtain ⟨w, hwi, hwj, hv⟩ := hS.exists_value_one i
  have hmem : h w ∈ coordinateRing r L (Ch i) := by
    rw [← hwi]
    exact hS.isCharts.mem_coordinateRing w
  exact ⟨w, hwi, hwj, exists_expansion_of_value_one (Ch i) hmem hv⟩

end

end Desingularization.FunctorialResolution.JetTubes.CoefficientExtension
