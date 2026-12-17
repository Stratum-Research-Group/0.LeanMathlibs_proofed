import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.FunctorialResolution.EquivariantResolution.Defs
import Desingularization.SemistableReduction.LogChartAlgebra.LocalizationAndDomination
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
namespace Desingularization.Functorial.StableCharts

open MvPolynomial

section

variable {A : Type*} [CommRing A] {σ : Type*}

theorem isNilpotent_of_coeff {B : Type*} [CommRing B] (T : MvPolynomial σ B)
    (h : ∀ m, IsNilpotent (coeff m T)) : IsNilpotent T := by
  exact MvPolynomial.isNilpotent_iff.mpr h

theorem eq_zero_of_add_nilpotent {B : Type*} [CommRing B] {T₁ T₀ Y : B} (h1 : ∀ Z, T₁ * Z = 0 → Z = 0)
    {n : ℕ} (hn : T₀ ^ n = 0) (h : (T₁ + T₀) * Y = 0) : Y = 0 := by
  have hT : T₁ * Y = -(T₀ * Y) := by linear_combination h
  have key : ∀ j, j ≤ n → T₀ ^ (n - j) * Y = 0 := by
    intro j
    induction j with
    | zero => intro _; simp [hn]
    | succ j ih =>
      intro hj
      have hprev : T₀ ^ (n - j) * Y = 0 := ih (by omega)
      have hnj : n - j = (n - (j + 1)) + 1 := by omega
      apply h1
      rw [mul_left_comm, hT, mul_neg, ← mul_assoc, ← pow_succ, ← hnj, hprev, neg_zero]
  simpa using key n le_rfl

private theorem mem_map_C_of_mul_primary_poly {R : Type*} [CommRing R]
    (hR : ∀ x y : R, x * y = 0 → y ≠ 0 → IsNilpotent x) :
    ∀ x y : Polynomial R, x * y = 0 → y ≠ 0 → IsNilpotent x := by
  intro x y hxy hy
  have hx : x ∉ nonZeroDivisors (Polynomial R) := notMem_nonZeroDivisors_iff_left.mpr ⟨y, hxy, hy⟩
  obtain ⟨a, ha, hax⟩ := Polynomial.notMem_nonZeroDivisors_iff.mp hx
  rw [Polynomial.isNilpotent_iff]
  intro n
  refine hR _ a ?_ ha
  have := congrArg (fun f => Polynomial.coeff f n) hax
  simpa [mul_comm] using this

private theorem mem_map_C_of_mul_primary_equiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    (hS : ∀ x y : S, x * y = 0 → y ≠ 0 → IsNilpotent x) :
    ∀ x y : R, x * y = 0 → y ≠ 0 → IsNilpotent x := by
  intro x y hxy hy
  have h := hS (e x) (e y) (by rw [← map_mul, hxy, map_zero]) (by simpa using hy)
  exact (IsNilpotent.map_iff e.injective).mp h

private theorem mem_map_C_of_mul_primary_fin {R : Type*} [CommRing R]
    (hR : ∀ x y : R, x * y = 0 → y ≠ 0 → IsNilpotent x) (n : ℕ) :
    ∀ x y : MvPolynomial (Fin n) R, x * y = 0 → y ≠ 0 → IsNilpotent x := by
  induction n with
  | zero => exact mem_map_C_of_mul_primary_equiv (MvPolynomial.isEmptyRingEquiv R (Fin 0)) hR
  | succ n ih =>
    exact mem_map_C_of_mul_primary_equiv (MvPolynomial.finSuccEquiv R n).toRingEquiv
      (mem_map_C_of_mul_primary_poly ih)

private theorem mem_map_C_of_mul_primary_finite {R : Type*} [CommRing R] {τ : Type*} [Finite τ]
    (hR : ∀ x y : R, x * y = 0 → y ≠ 0 → IsNilpotent x) :
    ∀ x y : MvPolynomial τ R, x * y = 0 → y ≠ 0 → IsNilpotent x := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin τ
  exact mem_map_C_of_mul_primary_equiv (MvPolynomial.renameEquiv R e).toRingEquiv
    (mem_map_C_of_mul_primary_fin hR n)

theorem mem_map_C_of_mul_primary [Finite σ] {q : Ideal A} (hq : q.IsPrimary) {t P : MvPolynomial σ A}
    (ht : t ∉ Ideal.map (C : A →+* MvPolynomial σ A) q.radical)
    (htP : t * P ∈ Ideal.map (C : A →+* MvPolynomial σ A) q) :
    P ∈ Ideal.map (C : A →+* MvPolynomial σ A) q := by
  classical
  have hB : ∀ x y : A ⧸ q, x * y = 0 → y ≠ 0 → IsNilpotent x := by
    intro x y hxy hy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hxy
    have hb : b ∉ q := fun h => hy (Ideal.Quotient.eq_zero_iff_mem.mpr h)
    rcases (Ideal.isPrimary_iff.mp hq).2 (by rwa [mul_comm] at hxy) with h | h
    · exact absurd h hb
    · obtain ⟨n, hn⟩ := h
      exact ⟨n, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact hn⟩
  have hmem : ∀ f : MvPolynomial σ A, f ∈ Ideal.map (C : A →+* MvPolynomial σ A) q ↔
      MvPolynomial.map (Ideal.Quotient.mk q) f = 0 := by
    intro f
    rw [MvPolynomial.mem_map_C_iff, MvPolynomial.ext_iff]
    simp [MvPolynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem]
  rw [hmem]
  by_contra hP
  have htP := (hmem _).mp htP
  rw [map_mul] at htP
  have hnil := mem_map_C_of_mul_primary_finite hB _ _ htP hP
  apply ht
  rw [MvPolynomial.mem_map_C_iff]
  intro m
  obtain ⟨n, hn⟩ := (MvPolynomial.isNilpotent_iff.mp hnil) m
  rw [MvPolynomial.coeff_map, ← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hn
  exact ⟨n, hn⟩

end

section

variable {A : Type*} [CommRing A] {σ : Type*}

theorem exists_pow_mul_mem [Finite σ] [IsNoetherianRing A] (𝔞 : Ideal A) (s P : MvPolynomial σ A)
    (h : ∀ p : Ideal A, p.IsPrime → s ∉ Ideal.map (C : A →+* MvPolynomial σ A) p →
      ∃ t, t ∉ Ideal.map (C : A →+* MvPolynomial σ A) p ∧ t * P ∈ Ideal.map (C : A →+* MvPolynomial σ A) 𝔞) :
    ∃ M : ℕ, s ^ M * P ∈ Ideal.map (C : A →+* MvPolynomial σ A) 𝔞 := by
  classical
  obtain ⟨S, hS, hSp⟩ := Submodule.isLasker A A 𝔞
  have hJ : ∀ J ∈ S, ∃ M : ℕ, s ^ M * P ∈ Ideal.map (C : A →+* MvPolynomial σ A) J := by
    intro J hJS
    have hprim : Ideal.IsPrimary J := hSp hJS
    have hle : 𝔞 ≤ J := by rw [← hS]; exact Finset.inf_le (f := id) hJS
    by_cases hs : s ∈ Ideal.map (C : A →+* MvPolynomial σ A) (Ideal.radical J)
    · obtain ⟨n, hn⟩ := Ideal.exists_radical_pow_le_of_fg (J : Ideal A)
        (IsNoetherian.noetherian _)
      refine ⟨n, Ideal.mul_mem_right _ _ ?_⟩
      have h1 : s ^ n ∈ (Ideal.map (C : A →+* MvPolynomial σ A) (Ideal.radical J)) ^ n :=
        Ideal.pow_mem_pow hs n
      rw [← Ideal.map_pow] at h1
      exact Ideal.map_mono hn h1
    · obtain ⟨t, ht, htP⟩ := h _ (Ideal.isPrime_radical hprim) hs
      exact ⟨0, by
        rw [pow_zero, one_mul]
        exact mem_map_C_of_mul_primary hprim ht (Ideal.map_mono hle htP)⟩
  choose! Mf hMf using hJ
  refine ⟨∑ J ∈ S, Mf J, ?_⟩
  rw [MvPolynomial.mem_map_C_iff]
  intro m
  rw [← hS]
  rw [show (S.inf id : Submodule A A) = S.inf (fun J => J) from rfl, Submodule.mem_finsetInf]
  intro J hJS
  have hsum : Mf J ≤ ∑ J ∈ S, Mf J := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hJS
  have := Ideal.mul_mem_left (Ideal.map (C : A →+* MvPolynomial σ A) J) (s ^ (∑ J ∈ S, Mf J - Mf J)) (hMf J hJS)
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hsum] at this
  exact (MvPolynomial.mem_map_C_iff.mp this) m

end

section

open Desingularization.SemistableReduction.BallPresentations Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.FunctorialResolution.EquivariantResolution

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r L : ℕ}

instance finite_coordinates : Finite (Coordinate r L) := by
  refine Finite.of_injective (β := (Fin r × Fin r) ⊕ (Fin 2 ⊕ Fin L)) (fun x => match x with
    | .linear a b => Sum.inl (a, b) | .firstTorus => Sum.inr (Sum.inl 0) | .secondTorus => Sum.inr (Sum.inl 1)
    | .translation l => Sum.inr (Sum.inr l)) ?_
  intro x y hxy
  cases x <;> cases y <;> simp_all

noncomputable abbrev ofPolynomial (r L : ℕ) (K : Type u) [Field K] : MvPolynomial (Coordinate r L) K →+* _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K :=
  algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)

noncomputable def toFunctionField (r L : ℕ) (A : Subalgebra k K) : MvPolynomial (Coordinate r L) A →+* _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K :=
  (Desingularization.Functorial.StableCharts.ofPolynomial r L K).comp (MvPolynomial.map A.val.toRingHom)

theorem toFunctionField_injective (A : Subalgebra k K) : Function.Injective (Desingularization.Functorial.StableCharts.toFunctionField r L A) := by
  exact (IsFractionRing.injective (MvPolynomial (Coordinate r L) K) _).comp
    (MvPolynomial.map_injective _ Subtype.val_injective)

theorem toFunctionField_apply (A : Subalgebra k K) (P : MvPolynomial (Coordinate r L) A) :
    Desingularization.Functorial.StableCharts.toFunctionField r L A P = Desingularization.Functorial.StableCharts.ofPolynomial r L K (MvPolynomial.map A.val.toRingHom P) := rfl

theorem algebraMap_base_field (a : K) : algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) a = Desingularization.Functorial.StableCharts.ofPolynomial r L K (C a) := by
  rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Coordinate r L) K)]
  rfl

theorem algebraMap_ground_field (c : k) : algebraMap k (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) c = Desingularization.Functorial.StableCharts.ofPolynomial r L K (C (algebraMap k K c)) := by
  rw [IsScalarTower.algebraMap_apply k K, algebraMap_base_field]

theorem toFunctionField_C (A : Subalgebra k K) (a : A) : Desingularization.Functorial.StableCharts.toFunctionField r L A (C a) = algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) a := by
  rw [toFunctionField_apply, map_C, algebraMap_base_field]
  rfl

theorem toFunctionField_X (A : Subalgebra k K) (x : Coordinate r L) : Desingularization.Functorial.StableCharts.toFunctionField r L A (X x) = Desingularization.Functorial.StableCharts.ofPolynomial r L K (X x) := by
  rw [toFunctionField_apply, map_X]

theorem map_identityCoordinate {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : Coordinate r L) :
    f (identityValue x) = identityValue x := by
  cases x with
  | linear a b => simp only [identityValue]; split_ifs <;> simp
  | firstTorus => simp only [identityValue, map_one]
  | secondTorus => simp only [identityValue, map_one]
  | translation l => simp only [identityValue, map_zero]

theorem eval_identity_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (P : MvPolynomial (Coordinate r L) R) :
    eval identityValue (MvPolynomial.map f P) = f (eval identityValue P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p x hp => simp only [map_mul, map_X, eval_X, hp, map_identityCoordinate]

theorem det_eval_identity (R : Type*) [CommRing R] : eval identityValue (determinant r L R) = 1 := by
  rw [determinant.eq_1, map_mul, map_mul, RingHom.map_det]
  have hI : (eval (identityValue : Coordinate r L → R)).mapMatrix
      (Matrix.of fun a b => (X (Coordinate.linear a b) : MvPolynomial (Coordinate r L) R)) = 1 := by
    ext a b
    simp [identityValue, Matrix.one_apply]
  rw [hI]
  simp [identityValue]

theorem map_det {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    MvPolynomial.map f (determinant r L R) = determinant r L S := by
  rw [determinant.eq_1, determinant.eq_1, map_mul, map_mul, RingHom.map_det, map_X, map_X]
  have hM : (MvPolynomial.map f).mapMatrix
      (Matrix.of fun a b => (X (Coordinate.linear a b) : MvPolynomial (Coordinate r L) R)) =
      Matrix.of fun a b => (X (Coordinate.linear a b) : MvPolynomial (Coordinate r L) S) := by
    ext a b
    simp
  rw [hM]

theorem det_ne_zero (K : Type u) [Field K] : Desingularization.Functorial.StableCharts.ofPolynomial r L K (determinant r L K) ≠ 0 := by
  intro h
  have h0 : determinant r L K = 0 :=
    IsFractionRing.injective (MvPolynomial (Coordinate r L) K) _ (by rw [h, map_zero])
  have h1 := det_eval_identity (r := r) (L := L) K
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

theorem toFunctionField_det (A : Subalgebra k K) : Desingularization.Functorial.StableCharts.toFunctionField r L A (determinant r L A) = Desingularization.Functorial.StableCharts.ofPolynomial r L K (determinant r L K) := by
  rw [toFunctionField_apply, map_det]

def HasPowerDenominator (A : Subalgebra k K) (s : MvPolynomial (Coordinate r L) A) (c : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) : Prop :=
  ∃ (P : MvPolynomial (Coordinate r L) A) (N : ℕ), c * Desingularization.Functorial.StableCharts.toFunctionField r L A s ^ N = Desingularization.Functorial.StableCharts.toFunctionField r L A P

theorem hasPowerDenominator_adjoin (A : Subalgebra k K) (s : MvPolynomial (Coordinate r L) A) {G : Set (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)}
    (hG : ∀ c ∈ G, Desingularization.Functorial.StableCharts.HasPowerDenominator A s c) {c : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} (hc : c ∈ Algebra.adjoin k G) : Desingularization.Functorial.StableCharts.HasPowerDenominator A s c := by
  induction hc using Algebra.adjoin_induction with
  | mem x hx => exact hG x hx
  | algebraMap c =>
    refine ⟨C (algebraMap k A c), 0, ?_⟩
    rw [pow_zero, mul_one, toFunctionField_C, algebraMap_ground_field, algebraMap_base_field]
    rfl
  | add x y _ _ hx hy =>
    obtain ⟨P₁, N₁, e₁⟩ := hx
    obtain ⟨P₂, N₂, e₂⟩ := hy
    refine ⟨P₁ * s ^ N₂ + P₂ * s ^ N₁, N₁ + N₂, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, ← e₁, ← e₂]
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨P₁, N₁, e₁⟩ := hx
    obtain ⟨P₂, N₂, e₂⟩ := hy
    refine ⟨P₁ * P₂, N₁ + N₂, ?_⟩
    rw [map_mul, ← e₁, ← e₂]
    ring

theorem hasPowerDenominator_det_of_mem (A : Subalgebra k K) {c : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} (hc : c ∈ coordinateRing r L A) : Desingularization.Functorial.StableCharts.HasPowerDenominator A (determinant r L A) c := by
  rw [coordinateRing.eq_1] at hc
  refine hasPowerDenominator_adjoin A _ ?_ hc
  rintro c ((⟨a, ha, rfl⟩ | ⟨x, rfl⟩) | hc)
  · refine ⟨C ⟨a, ha⟩, 0, ?_⟩
    rw [pow_zero, mul_one, toFunctionField_C]
  · exact ⟨X x, 0, by rw [pow_zero, mul_one, toFunctionField_X]⟩
  · rw [Set.mem_singleton_iff] at hc
    subst hc
    refine ⟨1, 1, ?_⟩
    rw [pow_one, map_one, toFunctionField_det]
    exact inv_mul_cancel₀ (det_ne_zero K)

theorem toFunctionField_mem (A : Subalgebra k K) (P : MvPolynomial (Coordinate r L) A) : Desingularization.Functorial.StableCharts.toFunctionField r L A P ∈ coordinateRing r L A := by
  rw [coordinateRing.eq_1]
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [toFunctionField_C]
    exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨a, a.2, rfl⟩))
  | add p q hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
  | mul_X p x hp =>
    rw [map_mul]
    refine Subalgebra.mul_mem _ hp ?_
    rw [toFunctionField_X]
    exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨x, rfl⟩))

theorem det_inv_mem (A : Subalgebra k K) : (Desingularization.Functorial.StableCharts.toFunctionField r L A (determinant r L A))⁻¹ ∈ coordinateRing r L A := by
  rw [toFunctionField_det, coordinateRing.eq_1]
  exact Algebra.subset_adjoin (Or.inr rfl)

theorem mem_away_of_mem (A : Subalgebra k K) (h : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) {c : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} (hc : c ∈ coordinateRing r L A) : c ∈ localizedCoordinateRing r L A h := by
  rw [localizedCoordinateRing.eq_1]
  exact Algebra.subset_adjoin (Or.inl hc)

theorem inv_mem_away (A : Subalgebra k K) (h : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) : h⁻¹ ∈ localizedCoordinateRing r L A h := by
  rw [localizedCoordinateRing.eq_1]
  exact Algebra.subset_adjoin (Or.inr rfl)

end

section

open Desingularization.SemistableReduction.BallPresentations Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.FunctorialResolution.EquivariantResolution

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r L : ℕ}

def HasValueAtIdentity (A : Subalgebra k K) (c : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (v : A) : Prop :=
  ∃ (P : MvPolynomial (Coordinate r L) A) (N : ℕ), c * Desingularization.Functorial.StableCharts.toFunctionField r L A (determinant r L A) ^ N = Desingularization.Functorial.StableCharts.toFunctionField r L A P ∧ eval identityValue P = v

theorem hasValueAtIdentity_add {A : Subalgebra k K} {c₁ c₂ : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} {v₁ v₂ : A} (h₁ : Desingularization.Functorial.StableCharts.HasValueAtIdentity A c₁ v₁) (h₂ : Desingularization.Functorial.StableCharts.HasValueAtIdentity A c₂ v₂) :
    Desingularization.Functorial.StableCharts.HasValueAtIdentity A (c₁ + c₂) (v₁ + v₂) := by
  obtain ⟨P₁, N₁, e₁, w₁⟩ := h₁
  obtain ⟨P₂, N₂, e₂, w₂⟩ := h₂
  unfold HasValueAtIdentity
  refine ⟨P₁ * determinant r L A ^ N₂ + P₂ * determinant r L A ^ N₁, N₁ + N₂, ?_, ?_⟩
  · rw [map_add, map_mul, map_mul, map_pow, map_pow, ← e₁, ← e₂]
    ring
  · simp only [map_add, map_mul, map_pow, det_eval_identity, one_pow, mul_one, w₁, w₂]

theorem hasValueAtIdentity_mul {A : Subalgebra k K} {c₁ c₂ : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} {v₁ v₂ : A} (h₁ : Desingularization.Functorial.StableCharts.HasValueAtIdentity A c₁ v₁) (h₂ : Desingularization.Functorial.StableCharts.HasValueAtIdentity A c₂ v₂) :
    Desingularization.Functorial.StableCharts.HasValueAtIdentity A (c₁ * c₂) (v₁ * v₂) := by
  obtain ⟨P₁, N₁, e₁, w₁⟩ := h₁
  obtain ⟨P₂, N₂, e₂, w₂⟩ := h₂
  unfold HasValueAtIdentity
  refine ⟨P₁ * P₂, N₁ + N₂, ?_, ?_⟩
  · rw [map_mul, ← e₁, ← e₂]
    ring
  · rw [map_mul, w₁, w₂]

theorem exists_hasValueAtIdentity {A : Subalgebra k K} {c : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} (hc : c ∈ coordinateRing r L A) : ∃ v, Desingularization.Functorial.StableCharts.HasValueAtIdentity A c v := by
  obtain ⟨P, N, e⟩ := hasPowerDenominator_det_of_mem A hc
  exact ⟨eval identityValue P, by unfold HasValueAtIdentity; exact ⟨P, N, e, rfl⟩⟩

theorem hasValueAtIdentity_near_one (A : Subalgebra k K) (S : Finset (Coordinate r L)) (c : Coordinate r L → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (hc : ∀ x, c x ∈ coordinateRing r L A) :
    Desingularization.Functorial.StableCharts.HasValueAtIdentity A (1 + ∑ x ∈ S, Desingularization.Functorial.StableCharts.ofPolynomial r L K (X x - C (identityValue x)) * c x) 1 := by
  have hpoly : ∀ Q : MvPolynomial (Coordinate r L) A,
      HasValueAtIdentity A (toFunctionField r L A Q) (eval identityValue Q) := by
    intro Q
    unfold HasValueAtIdentity
    exact ⟨Q, 0, by rw [pow_zero, mul_one], rfl⟩
  have hterm : ∀ x, HasValueAtIdentity A (ofPolynomial r L K (X x - C (identityValue x)) * c x) 0 := by
    intro x
    obtain ⟨v, hv⟩ := exists_hasValueAtIdentity (hc x)
    have he : ofPolynomial r L K (X x - C (identityValue x)) =
        toFunctionField r L A (X x - C (identityValue x)) := by
      rw [toFunctionField_apply]
      congr 1
      rw [map_sub, MvPolynomial.map_X, MvPolynomial.map_C, map_identityCoordinate A.val.toRingHom x]
    have h0 := hpoly (X x - C (identityValue x))
    have hv0 : eval identityValue (X x - C (identityValue x) : MvPolynomial (Coordinate r L) A) = 0 := by
      rw [map_sub, eval_X, eval_C, sub_self]
    rw [← he, hv0] at h0
    simpa using hasValueAtIdentity_mul h0 hv
  have hsum : HasValueAtIdentity A (∑ x ∈ S, ofPolynomial r L K (X x - C (identityValue x)) * c x) 0 := by
    induction S using Finset.induction_on with
    | empty => simpa using hpoly 0
    | insert a S ha ih =>
      rw [Finset.sum_insert ha]
      simpa using hasValueAtIdentity_add (hterm a) ih
  simpa using hasValueAtIdentity_add (by simpa using hpoly 1) hsum

theorem hasPowerDenominator_of_mem_away (A : Subalgebra k K) {h : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} {H : MvPolynomial (Coordinate r L) A} {m : ℕ}
    (hh : h * Desingularization.Functorial.StableCharts.toFunctionField r L A (determinant r L A) ^ m = Desingularization.Functorial.StableCharts.toFunctionField r L A H) {c : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} (hc : c ∈ localizedCoordinateRing r L A h) :
    Desingularization.Functorial.StableCharts.HasPowerDenominator A (determinant r L A * H) c := by
  rw [localizedCoordinateRing.eq_1] at hc
  refine hasPowerDenominator_adjoin A _ ?_ hc
  intro c' hc'
  rcases hc' with hc' | hc'
  · obtain ⟨P, N, e⟩ := hasPowerDenominator_det_of_mem A hc'
    unfold HasPowerDenominator
    refine ⟨P * H ^ N, N, ?_⟩
    rw [map_mul, mul_pow, ← mul_assoc, e, map_mul, map_pow]
  · rw [Set.mem_singleton_iff] at hc'
    subst hc'
    unfold HasPowerDenominator
    by_cases h0 : h = 0
    · exact ⟨0, 0, by simp [h0]⟩
    · refine ⟨determinant r L A ^ (m + 1), 1, ?_⟩
      rw [pow_one, map_mul, ← hh, map_pow]
      field_simp
      ring

theorem exists_common_denominator (A : Subalgebra k K) {h : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} (hh : h ∈ coordinateRing r L A) :
    ∃ s : MvPolynomial (Coordinate r L) A, Desingularization.Functorial.StableCharts.toFunctionField r L A s ≠ 0 ∧ (Desingularization.Functorial.StableCharts.toFunctionField r L A s)⁻¹ ∈ localizedCoordinateRing r L A h ∧
      ∀ c ∈ localizedCoordinateRing r L A h, Desingularization.Functorial.StableCharts.HasPowerDenominator A s c := by
  obtain ⟨H, m, hH⟩ := hasPowerDenominator_det_of_mem A hh
  have hD : toFunctionField r L A (determinant r L A) ≠ 0 := by
    rw [toFunctionField_det]
    exact det_ne_zero K
  by_cases h0 : h = 0
  · subst h0
    refine ⟨determinant r L A, hD, mem_away_of_mem A 0 (det_inv_mem A), ?_⟩
    intro c hc
    rw [localizedCoordinateRing.eq_1] at hc
    refine hasPowerDenominator_adjoin A _ ?_ hc
    intro c' hc'
    rcases hc' with hc' | hc'
    · exact hasPowerDenominator_det_of_mem A hc'
    · rw [Set.mem_singleton_iff, inv_zero] at hc'
      subst hc'
      unfold HasPowerDenominator
      exact ⟨0, 0, by simp⟩
  · refine ⟨determinant r L A * H, ?_, ?_, fun c hc => hasPowerDenominator_of_mem_away A hH hc⟩
    · rw [map_mul, ← hH]
      exact mul_ne_zero hD (mul_ne_zero h0 (pow_ne_zero _ hD))
    · rw [map_mul, ← hH, mul_inv, mul_inv, ← inv_pow]
      exact Subalgebra.mul_mem _ (mem_away_of_mem A h (det_inv_mem A))
        (Subalgebra.mul_mem _ (inv_mem_away A h)
          (Subalgebra.pow_mem _ (mem_away_of_mem A h (det_inv_mem A)) _))

end

section

open Desingularization.SemistableReduction.BallPresentations Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.FunctorialResolution.EquivariantResolution

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r L : ℕ}

noncomputable def translateToIdentity (r L : ℕ) (R : Type*) [CommRing R] : MvPolynomial (Coordinate r L) R →ₐ[R] MvPolynomial (Coordinate r L) R :=
  aeval fun x => X x + C (identityValue x)

noncomputable def translateFromIdentity (r L : ℕ) (R : Type*) [CommRing R] : MvPolynomial (Coordinate r L) R →ₐ[R] MvPolynomial (Coordinate r L) R :=
  aeval fun x => X x - C (identityValue x)

noncomputable def identityExpansion (r L : ℕ) (K : Type u) [Field K] (P : MvPolynomial (Coordinate r L) K) : MvPowerSeries (Coordinate r L) K :=
  ((Desingularization.Functorial.StableCharts.translateToIdentity r L K P : MvPolynomial (Coordinate r L) K) : MvPowerSeries (Coordinate r L) K)

theorem translateFromIdentity_translateToIdentity (R : Type*) [CommRing R] (P : MvPolynomial (Coordinate r L) R) : Desingularization.Functorial.StableCharts.translateFromIdentity r L R (Desingularization.Functorial.StableCharts.translateToIdentity r L R P) = P := by
  have h : (Desingularization.Functorial.StableCharts.translateFromIdentity r L R).comp
      (Desingularization.Functorial.StableCharts.translateToIdentity r L R) = AlgHom.id R _ := by
    apply MvPolynomial.algHom_ext
    intro x
    simp [Desingularization.Functorial.StableCharts.translateFromIdentity,
      Desingularization.Functorial.StableCharts.translateToIdentity]
  exact DFunLike.congr_fun h P

theorem map_translateToIdentity {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (P : MvPolynomial (Coordinate r L) R) :
    MvPolynomial.map f (Desingularization.Functorial.StableCharts.translateToIdentity r L R P) = Desingularization.Functorial.StableCharts.translateToIdentity r L S (MvPolynomial.map f P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [Desingularization.Functorial.StableCharts.translateToIdentity]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p x hp =>
    simp only [map_mul, hp]
    congr 1
    simp [Desingularization.Functorial.StableCharts.translateToIdentity,
      Desingularization.Functorial.StableCharts.map_identityCoordinate]

theorem algHom_mem_map_C {R : Type*} [CommRing R] (φ : MvPolynomial (Coordinate r L) R →ₐ[R] MvPolynomial (Coordinate r L) R)
    {I : Ideal R} {Y : MvPolynomial (Coordinate r L) R} (hY : Y ∈ Ideal.map (C : R →+* MvPolynomial (Coordinate r L) R) I) :
    φ Y ∈ Ideal.map (C : R →+* MvPolynomial (Coordinate r L) R) I := by
  have h : Ideal.map (C : R →+* MvPolynomial (Coordinate r L) R) I ≤
      (Ideal.map (C : R →+* MvPolynomial (Coordinate r L) R) I).comap φ := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, Ideal.mem_comap]
    have hφ : φ (C a) = C a := by
      rw [← MvPolynomial.algebraMap_eq]
      exact φ.commutes a
    rw [hφ]
    exact Ideal.mem_map_of_mem _ ha
  exact h hY

theorem eval_mem_of_mem_map_C {R : Type*} [CommRing R] {I : Ideal R} {Y : MvPolynomial (Coordinate r L) R}
    (hY : Y ∈ Ideal.map (C : R →+* MvPolynomial (Coordinate r L) R) I) : eval identityValue Y ∈ I := by
  have h : Ideal.map (C : R →+* MvPolynomial (Coordinate r L) R) I ≤ I.comap (eval identityValue) := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    simpa [Ideal.mem_comap] using ha
  exact h hY

def IsRegularAt (A : Subalgebra k K) (p : Ideal A) (F : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) : Prop :=
  ∃ P Q : MvPolynomial (Coordinate r L) A, Q ∉ Ideal.map (C : A →+* MvPolynomial (Coordinate r L) A) p ∧
    F * Desingularization.Functorial.StableCharts.toFunctionField r L A Q = Desingularization.Functorial.StableCharts.toFunctionField r L A P

def IsRegularWithValuesIn (A : Subalgebra k K) (p 𝔞 : Ideal A) (F : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) : Prop :=
  ∃ P Q : MvPolynomial (Coordinate r L) A, Q ∉ Ideal.map (C : A →+* MvPolynomial (Coordinate r L) A) p ∧
    P ∈ Ideal.map (C : A →+* MvPolynomial (Coordinate r L) A) 𝔞 ∧ F * Desingularization.Functorial.StableCharts.toFunctionField r L A Q = Desingularization.Functorial.StableCharts.toFunctionField r L A P

variable {A : Subalgebra k K} {p : Ideal A}

theorem isPrime_map_C (hp : p.IsPrime) : (Ideal.map (C : A →+* MvPolynomial (Coordinate r L) A) p).IsPrime := by
  have h := MvPolynomial.ker_map (σ := Coordinate r L) (Ideal.Quotient.mk p)
  rw [Ideal.mk_ker] at h
  rw [← h]
  exact RingHom.ker_isPrime _

theorem mul_not_mem_map_C (hp : p.IsPrime) {Q₁ Q₂ : MvPolynomial (Coordinate r L) A}
    (h₁ : Q₁ ∉ Ideal.map (C : A →+* MvPolynomial (Coordinate r L) A) p)
    (h₂ : Q₂ ∉ Ideal.map (C : A →+* MvPolynomial (Coordinate r L) A) p) :
    Q₁ * Q₂ ∉ Ideal.map (C : A →+* MvPolynomial (Coordinate r L) A) p := by
  intro h
  exact ((Desingularization.Functorial.StableCharts.isPrime_map_C hp).mem_or_mem h).elim h₁ h₂

theorem one_not_mem_map_C (hp : p.IsPrime) : (1 : MvPolynomial (Coordinate r L) A) ∉ Ideal.map (C : A →+* MvPolynomial (Coordinate r L) A) p := by
  intro h
  exact (Desingularization.Functorial.StableCharts.isPrime_map_C hp).ne_top ((Ideal.eq_top_iff_one _).2 h)

theorem isRegularAt_add (hp : p.IsPrime) {F₁ F₂ : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} (h₁ : Desingularization.Functorial.StableCharts.IsRegularAt A p F₁) (h₂ : Desingularization.Functorial.StableCharts.IsRegularAt A p F₂) : Desingularization.Functorial.StableCharts.IsRegularAt A p (F₁ + F₂) := by
  obtain ⟨P₁, Q₁, hQ₁, e₁⟩ := h₁
  obtain ⟨P₂, Q₂, hQ₂, e₂⟩ := h₂
  refine ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, Desingularization.Functorial.StableCharts.mul_not_mem_map_C hp hQ₁ hQ₂, ?_⟩
  simp only [map_add, map_mul]
  linear_combination (Desingularization.Functorial.StableCharts.toFunctionField r L A Q₂) * e₁ + (Desingularization.Functorial.StableCharts.toFunctionField r L A Q₁) * e₂

theorem isRegularAt_mul (hp : p.IsPrime) {F₁ F₂ : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} (h₁ : Desingularization.Functorial.StableCharts.IsRegularAt A p F₁) (h₂ : Desingularization.Functorial.StableCharts.IsRegularAt A p F₂) : Desingularization.Functorial.StableCharts.IsRegularAt A p (F₁ * F₂) := by
  obtain ⟨P₁, Q₁, hQ₁, e₁⟩ := h₁
  obtain ⟨P₂, Q₂, hQ₂, e₂⟩ := h₂
  refine ⟨P₁ * P₂, Q₁ * Q₂, Desingularization.Functorial.StableCharts.mul_not_mem_map_C hp hQ₁ hQ₂, ?_⟩
  simp only [map_mul]
  linear_combination (F₂ * Desingularization.Functorial.StableCharts.toFunctionField r L A Q₂) * e₁ + (Desingularization.Functorial.StableCharts.toFunctionField r L A P₁) * e₂

theorem isRegularAt_toFunctionField (hp : p.IsPrime) (P : MvPolynomial (Coordinate r L) A) : Desingularization.Functorial.StableCharts.IsRegularAt A p (Desingularization.Functorial.StableCharts.toFunctionField r L A P) := by
  exact ⟨P, 1, Desingularization.Functorial.StableCharts.one_not_mem_map_C hp, by simp⟩

theorem isRegularWithValuesIn_zero (hp : p.IsPrime) (𝔞 : Ideal A) : Desingularization.Functorial.StableCharts.IsRegularWithValuesIn A p 𝔞 (0 : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) := by
  exact ⟨0, 1, Desingularization.Functorial.StableCharts.one_not_mem_map_C hp, Submodule.zero_mem _, by simp⟩

theorem isRegularWithValuesIn_add (hp : p.IsPrime) {𝔞 : Ideal A} {F₁ F₂ : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} (h₁ : Desingularization.Functorial.StableCharts.IsRegularWithValuesIn A p 𝔞 F₁) (h₂ : Desingularization.Functorial.StableCharts.IsRegularWithValuesIn A p 𝔞 F₂) :
    Desingularization.Functorial.StableCharts.IsRegularWithValuesIn A p 𝔞 (F₁ + F₂) := by
  obtain ⟨P₁, Q₁, hQ₁, hP₁, e₁⟩ := h₁
  obtain ⟨P₂, Q₂, hQ₂, hP₂, e₂⟩ := h₂
  refine ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, Desingularization.Functorial.StableCharts.mul_not_mem_map_C hp hQ₁ hQ₂,
    Ideal.add_mem _ (Ideal.mul_mem_right _ _ hP₁) (Ideal.mul_mem_right _ _ hP₂), ?_⟩
  simp only [map_add, map_mul]
  linear_combination (Desingularization.Functorial.StableCharts.toFunctionField r L A Q₂) * e₁ + (Desingularization.Functorial.StableCharts.toFunctionField r L A Q₁) * e₂

theorem isRegularWithValuesIn_mul (hp : p.IsPrime) {𝔞 : Ideal A} {F₁ F₂ : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} (h₁ : Desingularization.Functorial.StableCharts.IsRegularAt A p F₁) (h₂ : Desingularization.Functorial.StableCharts.IsRegularWithValuesIn A p 𝔞 F₂) :
    Desingularization.Functorial.StableCharts.IsRegularWithValuesIn A p 𝔞 (F₁ * F₂) := by
  obtain ⟨P₁, Q₁, hQ₁, e₁⟩ := h₁
  obtain ⟨P₂, Q₂, hQ₂, hP₂, e₂⟩ := h₂
  refine ⟨P₁ * P₂, Q₁ * Q₂, Desingularization.Functorial.StableCharts.mul_not_mem_map_C hp hQ₁ hQ₂,
    Ideal.mul_mem_left _ _ hP₂, ?_⟩
  simp only [map_mul]
  linear_combination (F₂ * Desingularization.Functorial.StableCharts.toFunctionField r L A Q₂) * e₁ + (Desingularization.Functorial.StableCharts.toFunctionField r L A P₁) * e₂

def regularSubalgebra (α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (A : Subalgebra k K) (p : Ideal A) (hp : p.IsPrime) : Subalgebra k K where
  carrier := {u | IsRegularAt A p (α u)}
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq, map_mul] at *; exact Desingularization.Functorial.StableCharts.isRegularAt_mul hp ha hb
  one_mem' := by
    simp only [Set.mem_ofPred_eq, map_one]; simpa using Desingularization.Functorial.StableCharts.isRegularAt_toFunctionField (r := r) (L := L) (A := A) hp 1
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq, map_add] at *; exact Desingularization.Functorial.StableCharts.isRegularAt_add hp ha hb
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, map_zero]; simpa using Desingularization.Functorial.StableCharts.isRegularAt_toFunctionField (r := r) (L := L) (A := A) hp 0
  algebraMap_mem' := fun c => by
    simp only [Set.mem_ofPred_eq, AlgHom.commutes]
    have : algebraMap k (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) c = Desingularization.Functorial.StableCharts.toFunctionField r L A (C (algebraMap k A c)) := by
      rw [Desingularization.Functorial.StableCharts.toFunctionField_C, Desingularization.Functorial.StableCharts.algebraMap_ground_field, Desingularization.Functorial.StableCharts.algebraMap_base_field]; rfl
    rw [this]; exact Desingularization.Functorial.StableCharts.isRegularAt_toFunctionField hp _

theorem isUnit_in_regularSubalgebra {α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} (hp : p.IsPrime) {u : K} {P Q : MvPolynomial (Coordinate r L) A}
    (hQ : Q ∉ Ideal.map (C : A →+* MvPolynomial (Coordinate r L) A) p)
    (hP : P ∉ Ideal.map (C : A →+* MvPolynomial (Coordinate r L) A) p) (e : α u * Desingularization.Functorial.StableCharts.toFunctionField r L A Q = Desingularization.Functorial.StableCharts.toFunctionField r L A P) :
    _root_.Desingularization.LogRegularModels.IsUnitIn (Desingularization.Functorial.StableCharts.regularSubalgebra α A p hp) u := by
  have hPne : Desingularization.Functorial.StableCharts.toFunctionField r L A P ≠ 0 := by
    intro h0
    apply hP
    have : P = 0 := Desingularization.Functorial.StableCharts.toFunctionField_injective A (by rw [h0, map_zero])
    rw [this]
    exact Submodule.zero_mem _
  have hu : u ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul] at e
    exact hPne e.symm
  refine ⟨⟨P, Q, hQ, e⟩, hu, ?_⟩
  refine ⟨Q, P, hP, ?_⟩
  have hαu : α u ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at e
    exact hPne e.symm
  rw [map_inv₀, ← e]
  field_simp

theorem isLocal_regularSubalgebra (α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (hp : p.IsPrime) : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra (Desingularization.Functorial.StableCharts.regularSubalgebra α A p hp) := by
  intro x hx
  obtain ⟨P, Q, hQ, e⟩ := hx
  by_cases hP : P ∈ Ideal.map (C : A →+* MvPolynomial (Coordinate r L) A) p
  · right
    refine Desingularization.Functorial.StableCharts.isUnit_in_regularSubalgebra hp hQ (P := Q - P) ?_ ?_
    · intro h
      apply hQ
      have := Ideal.add_mem _ h hP
      simpa using this
    · rw [map_sub, map_one, map_sub, sub_mul, one_mul, e]
  · left
    exact Desingularization.Functorial.StableCharts.isUnit_in_regularSubalgebra hp hQ hP e

end

section

open Desingularization.SemistableReduction.BallPresentations Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.FunctorialResolution.EquivariantResolution

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r L : ℕ}

private theorem isRegularWithValuesIn_of_taylor_loc {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) {x : K}
    (hx : x ∈ _root_.Desingularization.LogRegularModels.localizationAt A p) :
    ∃ v : A, v ∉ p ∧ (v : K) * x ∈ A := by
  rw [_root_.Desingularization.LogRegularModels.localizationAt.eq_1] at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact ⟨1, fun h => hp.ne_top ((Ideal.eq_top_iff_one p).mpr h), by simpa using hx⟩
    · refine ⟨b, hb, ?_⟩
      have hb0 : (b : K) ≠ 0 := by
        intro h0
        apply hb
        have : b = 0 := Subtype.ext h0
        rw [this]; exact p.zero_mem
      rw [mul_inv_cancel₀ hb0]; exact A.one_mem
  | algebraMap c =>
    exact ⟨1, fun h => hp.ne_top ((Ideal.eq_top_iff_one p).mpr h), by simpa using A.algebraMap_mem c⟩
  | add x y _ _ hx hy =>
    obtain ⟨v₁, hv₁, h₁⟩ := hx
    obtain ⟨v₂, hv₂, h₂⟩ := hy
    refine ⟨v₁ * v₂, fun h => (hp.mem_or_mem h).elim hv₁ hv₂, ?_⟩
    have : ((v₁ * v₂ : A) : K) * (x + y) = (v₂ : K) * ((v₁ : K) * x) + (v₁ : K) * ((v₂ : K) * y) := by
      push_cast; ring
    rw [this]
    exact A.add_mem (A.mul_mem v₂.2 h₁) (A.mul_mem v₁.2 h₂)
  | mul x y _ _ hx hy =>
    obtain ⟨v₁, hv₁, h₁⟩ := hx
    obtain ⟨v₂, hv₂, h₂⟩ := hy
    refine ⟨v₁ * v₂, fun h => (hp.mem_or_mem h).elim hv₁ hv₂, ?_⟩
    have : ((v₁ * v₂ : A) : K) * (x * y) = ((v₁ : K) * x) * ((v₂ : K) * y) := by
      push_cast; ring
    rw [this]
    exact A.mul_mem h₁ h₂

private theorem isRegularWithValuesIn_of_taylor_span {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) {S : Set K}
    {x : K} (hx : x ∈ Submodule.span (_root_.Desingularization.LogRegularModels.localizationAt A p) S) :
    ∃ u : A, u ∉ p ∧ (u : K) * x ∈ Submodule.span A S := by
  have h1 : (1 : A) ∉ p := fun h => hp.ne_top ((Ideal.eq_top_iff_one p).mpr h)
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨1, h1, by simpa using Submodule.subset_span hx⟩
  | zero => exact ⟨1, h1, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨u₁, hu₁, h₁⟩ := hx
    obtain ⟨u₂, hu₂, h₂⟩ := hy
    refine ⟨u₁ * u₂, fun h => (hp.mem_or_mem h).elim hu₁ hu₂, ?_⟩
    have := Submodule.add_mem _ (Submodule.smul_mem _ u₂ h₁) (Submodule.smul_mem _ u₁ h₂)
    convert this using 1
    simp only [Subalgebra.smul_def, smul_eq_mul]
    push_cast; ring
  | smul a x _ hx =>
    obtain ⟨u, hu, h⟩ := hx
    obtain ⟨v, hv, hva⟩ := isRegularWithValuesIn_of_taylor_loc hp a.2
    refine ⟨v * u, fun h => (hp.mem_or_mem h).elim hv hu, ?_⟩
    have := Submodule.smul_mem (Submodule.span A S) (⟨_, hva⟩ : A) h
    convert this using 1
    simp only [Subalgebra.smul_def, smul_eq_mul]
    push_cast; ring

theorem isRegularWithValuesIn_of_taylor (α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) (𝔞 : Ideal A)
    {S : Set K} (h𝔞 : ∀ a : A, (a : K) ∈ Submodule.span A S → a ∈ 𝔞)
    {g : K} (Φg : MvPowerSeries (Coordinate r L) K)
    (hΦ : ∀ P Q : MvPolynomial (Coordinate r L) K, eval identityValue Q ≠ 0 → α g * Desingularization.Functorial.StableCharts.ofPolynomial r L K Q = Desingularization.Functorial.StableCharts.ofPolynomial r L K P →
      Φg * Desingularization.Functorial.StableCharts.identityExpansion r L K Q = Desingularization.Functorial.StableCharts.identityExpansion r L K P)
    (hcoef : ∀ m, MvPowerSeries.coeff m Φg ∈ _root_.Desingularization.LogRegularModels.spanIn (_root_.Desingularization.LogRegularModels.localizationAt A p) S)
    {s0 : MvPolynomial (Coordinate r L) A} (hs0 : eval identityValue s0 ∉ p) (hrep : Desingularization.Functorial.StableCharts.HasPowerDenominator A s0 (α g)) : Desingularization.Functorial.StableCharts.IsRegularWithValuesIn A p 𝔞 (α g) := by
  classical
  obtain ⟨P0, N, hPN⟩ := hrep
  have h1 : (1 : A) ∉ p := fun h => hp.ne_top ((Ideal.eq_top_iff_one p).mpr h)
  have hrelK : α g * Desingularization.Functorial.StableCharts.ofPolynomial r L K (MvPolynomial.map A.val.toRingHom (s0 ^ N)) =
      Desingularization.Functorial.StableCharts.ofPolynomial r L K (MvPolynomial.map A.val.toRingHom P0) := by
    have h := hPN
    rw [← map_pow, Desingularization.Functorial.StableCharts.toFunctionField_apply, Desingularization.Functorial.StableCharts.toFunctionField_apply] at h
    exact h
  have hev : eval identityValue (MvPolynomial.map A.val.toRingHom (s0 ^ N)) ≠ 0 := by
    rw [Desingularization.Functorial.StableCharts.eval_identity_map]
    intro h0
    have h0' : eval identityValue (s0 ^ N) = 0 := Subtype.ext h0
    rw [map_pow] at h0'
    exact hs0 (hp.mem_of_pow_mem N (h0' ▸ p.zero_mem))
  have hT := hΦ _ _ hev hrelK
  simp only [Desingularization.Functorial.StableCharts.identityExpansion, ← Desingularization.Functorial.StableCharts.map_translateToIdentity] at hT
  have hcoefP : ∀ m, ((MvPolynomial.coeff m (Desingularization.Functorial.StableCharts.translateToIdentity r L A P0) : A) : K) ∈
      Submodule.span (_root_.Desingularization.LogRegularModels.localizationAt A p) S := by
    intro m
    have hm := congrArg (MvPowerSeries.coeff m) hT
    rw [MvPowerSeries.coeff_mul] at hm
    simp only [MvPolynomial.coeff_coe, MvPolynomial.coeff_map] at hm
    change _ = ((MvPolynomial.coeff m (Desingularization.Functorial.StableCharts.translateToIdentity r L A P0) : A) : K) at hm
    rw [← hm]
    refine Submodule.sum_mem _ (fun x _ => ?_)
    have hA : ((MvPolynomial.coeff x.2 (Desingularization.Functorial.StableCharts.translateToIdentity r L A (s0 ^ N)) : A) : K) ∈
        _root_.Desingularization.LogRegularModels.localizationAt A p := by
      rw [_root_.Desingularization.LogRegularModels.localizationAt.eq_1]
      exact Algebra.subset_adjoin (Or.inl (MvPolynomial.coeff x.2 (Desingularization.Functorial.StableCharts.translateToIdentity r L A (s0 ^ N))).2)
    have hc := hcoef x.1
    rw [_root_.Desingularization.LogRegularModels.spanIn.eq_1] at hc
    have := Submodule.smul_mem _ (⟨_, hA⟩ : _root_.Desingularization.LogRegularModels.localizationAt A p) hc
    rw [Subalgebra.smul_def, smul_eq_mul, mul_comm] at this
    exact this
  have hden : ∀ m, ∃ u : A, u ∉ p ∧ u * MvPolynomial.coeff m (Desingularization.Functorial.StableCharts.translateToIdentity r L A P0) ∈ 𝔞 := by
    intro m
    obtain ⟨u, hu, hmem⟩ := isRegularWithValuesIn_of_taylor_span hp (hcoefP m)
    exact ⟨u, hu, h𝔞 _ (by simpa using hmem)⟩
  choose u hu hum using hden
  set TP := Desingularization.Functorial.StableCharts.translateToIdentity r L A P0 with hTP
  let U : A := ∏ m ∈ TP.support, u m
  have hU : U ∉ p := by
    have : U ∈ p.primeCompl := Submonoid.prod_mem _ (fun m _ => hu m)
    exact this
  have hUT : Desingularization.Functorial.StableCharts.translateToIdentity r L A (C U * P0) ∈ Ideal.map (C : A →+* MvPolynomial (Coordinate r L) A) 𝔞 := by
    rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq, ← hTP, MvPolynomial.mem_map_C_iff]
    intro m
    rw [MvPolynomial.coeff_C_mul]
    by_cases hm : m ∈ TP.support
    · show (∏ m ∈ TP.support, u m) * _ ∈ 𝔞
      rw [← Finset.prod_erase_mul _ _ hm, mul_assoc]; exact 𝔞.mul_mem_left _ (hum m)
    · rw [MvPolynomial.notMem_support_iff.mp hm, mul_zero]; exact 𝔞.zero_mem
  have hPmem : C U * P0 ∈ Ideal.map (C : A →+* MvPolynomial (Coordinate r L) A) 𝔞 := by
    have h2 := Desingularization.Functorial.StableCharts.algHom_mem_map_C (Desingularization.Functorial.StableCharts.translateFromIdentity r L A) hUT
    rwa [Desingularization.Functorial.StableCharts.translateFromIdentity_translateToIdentity] at h2
  have hQ : C U * s0 ^ N ∉ Ideal.map (C : A →+* MvPolynomial (Coordinate r L) A) p := by
    intro h
    have h3 := Desingularization.Functorial.StableCharts.eval_mem_of_mem_map_C h
    rw [map_mul, eval_C, map_pow] at h3
    exact (hp.mem_or_mem h3).elim hU (fun h' => hs0 (hp.mem_of_pow_mem N h'))
  refine ⟨C U * P0, C U * s0 ^ N, hQ, hPmem, ?_⟩
  rw [map_mul, map_mul, map_pow, ← hPN]
  ring

theorem exists_valuationRing_dominates (O : Subalgebra k K) [IsLocalRing O] :
    ∃ V : Subalgebra k K, (∀ z : K, z ∈ V ∨ z⁻¹ ∈ V) ∧ _root_.Desingularization.LogRegularModels.Dominates V O := by
  haveI : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  obtain ⟨B, hle, hloc⟩ := (LocalSubring.mk O.toSubring).exists_le_valuationSubring
  let V : Subalgebra k K :=
    { B.toSubring with
      algebraMap_mem' := fun c => hle (O.algebraMap_mem c) }
  refine ⟨V, fun z => B.mem_or_inv_mem z, ?_⟩
  rw [_root_.Desingularization.LogRegularModels.Dominates.eq_1]
  refine ⟨fun x hx => hle hx, ?_⟩
  rintro f ⟨hfO, hnu⟩
  refine ⟨hle hfO, fun hV => hnu ?_⟩
  rw [_root_.Desingularization.LogRegularModels.IsUnitIn.eq_1] at hV ⊢
  obtain ⟨-, hf0, hfinv⟩ := hV
  have hu : IsUnit (Subring.inclusion hle (⟨f, hfO⟩ : O.toSubring)) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨f⁻¹, hfinv⟩, Subtype.ext ?_⟩
    exact mul_inv_cancel₀ hf0
  obtain ⟨g, hg⟩ := isUnit_iff_exists_inv.mp (hloc.map_nonunit _ hu)
  have hg' : f * (g : K) = 1 := congrArg Subtype.val hg
  have : (g : K) = f⁻¹ := by
    exact eq_inv_of_mul_eq_one_right hg'
  exact ⟨hfO, hf0, this ▸ g.2⟩

private theorem eq_of_dominates_isLocalRing {V : Subalgebra k K}
    (hV : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra V) : IsLocalRing V := by
  rw [Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra.eq_1] at hV
  have key : ∀ y : K, (hy : y ∈ V) → _root_.Desingularization.LogRegularModels.IsUnitIn V y →
      IsUnit (⟨y, hy⟩ : V) := by
    intro y hy hu
    rw [_root_.Desingularization.LogRegularModels.IsUnitIn.eq_1] at hu
    exact isUnit_iff_exists_inv.mpr ⟨⟨y⁻¹, hu.2.2⟩, Subtype.ext (mul_inv_cancel₀ hu.2.1)⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  rcases hV a a.2 with h | h
  · exact Or.inl (key a a.2 h)
  · exact Or.inr (key _ (V.sub_mem V.one_mem a.2) h)

private theorem eq_of_dominates_trans {A B C : Subalgebra k K}
    (h₁ : _root_.Desingularization.LogRegularModels.Dominates A B)
    (h₂ : _root_.Desingularization.LogRegularModels.Dominates B C) :
    _root_.Desingularization.LogRegularModels.Dominates A C := by
  rw [_root_.Desingularization.LogRegularModels.Dominates.eq_1] at *
  exact ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩

theorem eq_of_dominates {X : _root_.Desingularization.LogRegularModels.Model k K} (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X) {V R₁ R₂ : Subalgebra k K} (hV : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra V)
    (h₁ : R₁ ∈ X) (h₂ : R₂ ∈ X) (d₁ : _root_.Desingularization.LogRegularModels.Dominates V R₁) (d₂ : _root_.Desingularization.LogRegularModels.Dominates V R₂) : R₁ = R₂ := by
  haveI := eq_of_dominates_isLocalRing hV
  obtain ⟨W, hW, hWV⟩ := Desingularization.Functorial.StableCharts.exists_valuationRing_dominates V
  rw [_root_.Desingularization.LogRegularModels.IsNormalVariety.eq_1] at hX
  exact hX.2 R₁ h₁ R₂ h₂ W hW (eq_of_dominates_trans hWV d₁) (eq_of_dominates_trans hWV d₂)

theorem toFunctionField_mem_span {A : Subalgebra k K} {𝔞 : Ideal A} {T : Set K} (h𝔞 : ∀ a ∈ 𝔞, (a : K) ∈ T)
    (B : Subalgebra k (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)) (hB : ∀ P, Desingularization.Functorial.StableCharts.toFunctionField r L A P ∈ B) {Y : MvPolynomial (Coordinate r L) A}
    (hY : Y ∈ Ideal.map (C : A →+* MvPolynomial (Coordinate r L) A) 𝔞) :
    Desingularization.Functorial.StableCharts.toFunctionField r L A Y ∈ Submodule.span B (algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) '' T) := by
  classical
  rw [MvPolynomial.mem_map_C_iff] at hY
  rw [Y.as_sum, map_sum]
  refine Submodule.sum_mem _ (fun m _ => ?_)
  have hmono : MvPolynomial.monomial m (Y.coeff m) = C (Y.coeff m) * MvPolynomial.monomial m 1 := by
    rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [hmono, map_mul, Desingularization.Functorial.StableCharts.toFunctionField_C]
  have h := Submodule.smul_mem (Submodule.span B (algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) '' T))
    (⟨_, hB (MvPolynomial.monomial m 1)⟩ : B) (Submodule.subset_span ⟨_, h𝔞 _ (hY m), rfl⟩)
  rw [Subalgebra.smul_def, smul_eq_mul, mul_comm] at h
  exact h

end

section

open Desingularization.SemistableReduction.BallPresentations Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.FunctorialResolution.EquivariantResolution

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r L : ℕ}

private theorem stable_chart_isRegularAt_of_hasPowerDenominator {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime)
    {s : MvPolynomial (Coordinate r L) A} {c : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K}
    (hs : s ∉ Ideal.map (C : A →+* MvPolynomial (Coordinate r L) A) p)
    (hc : Desingularization.Functorial.StableCharts.HasPowerDenominator A s c) :
    Desingularization.Functorial.StableCharts.IsRegularAt A p c := by
  obtain ⟨P, N, e⟩ := hc
  refine ⟨P, s ^ N, ?_, ?_⟩
  · intro hmem
    exact hs ((Desingularization.Functorial.StableCharts.isPrime_map_C hp).mem_of_pow_mem N hmem)
  · rw [map_pow]; exact e

private theorem stable_chart_not_mem_of_eval {A : Subalgebra k K} {p : Ideal A}
    {s : MvPolynomial (Coordinate r L) A} (hs : eval identityValue s ∉ p) :
    s ∉ Ideal.map (C : A →+* MvPolynomial (Coordinate r L) A) p :=
  fun hmem => hs (Desingularization.Functorial.StableCharts.eval_mem_of_mem_map_C hmem)

theorem stable_chart (α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (W : _root_.Desingularization.LogRegularModels.Model k K) (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W)
    {ι Λ : Type} [Fintype Λ] (A : ι → Subalgebra k K) (ci cj : Λ → ι) (h : Λ → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)
    (hch : IsChartCover α A ci cj h)
    (hnear : ∀ i, ∃ w, ci w = i ∧ cj w = i ∧ ∃ (S : Finset (Coordinate r L)) (c : Coordinate r L → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K),
      (∀ x, c x ∈ coordinateRing r L (A i)) ∧
        h w = 1 + ∑ x ∈ S, (algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (X x - C (identityValue x))) * c x)
    (hA : ∀ i, _root_.Desingularization.LogRegularModels.IsAffineChart (A i) ∧ _root_.Desingularization.LogRegularModels.spec (A i) ⊆ W) (J : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal W J)
    (Φ : K → MvPowerSeries (Coordinate r L) K)
    (hΦ : ∀ (g : K) (P Q : MvPolynomial (Coordinate r L) K), eval identityValue Q ≠ 0 →
      α g * algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) Q = algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) P →
      Φ g * Desingularization.Functorial.StableCharts.identityExpansion r L K Q = Desingularization.Functorial.StableCharts.identityExpansion r L K P)
    (hst : ∀ R ∈ W, ∀ g ∈ J R, ∀ m, MvPowerSeries.coeff m (Φ g) ∈ J R) :
    ∀ w, ∀ f ∈ globalSections J (A (cj w)),
      α f ∈ _root_.Desingularization.LogRegularModels.spanIn (localizedCoordinateRing r L (A (ci w)) (h w)) (algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) '' globalSections J (A (ci w))) := by
  obtain ⟨hch1, hch2, hch3⟩ := hch
  intro w f hf
  rw [globalSections.eq_1] at hf
  obtain ⟨hfA, hfJ⟩ := hf
  obtain ⟨Si, -, hSiA, -, hSi⟩ := hJ (A (ci w)) (hA (ci w)).1 (hA (ci w)).2
  haveI : IsNoetherianRing (A (ci w)) :=
    (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isNoetherian_isNormal_finiteType_of_isChart (hA (ci w)).1).1
  let 𝔞 : Ideal (A (ci w)) := (Submodule.span (A (ci w)) Si).comap (Algebra.linearMap (A (ci w)) K)
  have h𝔞mem : ∀ a : A (ci w), a ∈ 𝔞 ↔ (a : K) ∈ Submodule.span (A (ci w)) Si := fun a => Iff.rfl
  
  obtain ⟨w0, hci0, hcj0, S0, c0, hc0, hw0⟩ := hnear (ci w)
  have hw0' : h w0 = 1 + ∑ x ∈ S0, Desingularization.Functorial.StableCharts.ofPolynomial r L K (X x - C (identityValue x)) * c0 x := hw0
  obtain ⟨H, m, hH, hHe⟩ := hw0' ▸ Desingularization.Functorial.StableCharts.hasValueAtIdentity_near_one (A (ci w)) S0 c0 hc0
  have hnearDen : ∀ a ∈ A (ci w), Desingularization.Functorial.StableCharts.HasPowerDenominator (A (ci w)) (determinant r L (A (ci w)) * H) (α a) := by
    intro a ha
    have h3 := hch3 w0 a (hcj0 ▸ ha)
    rw [hci0] at h3
    exact Desingularization.Functorial.StableCharts.hasPowerDenominator_of_mem_away (A (ci w)) hH h3
  have hevalDen : eval identityValue (determinant r L (A (ci w)) * H) = 1 := by
    rw [map_mul, Desingularization.Functorial.StableCharts.det_eval_identity, hHe, one_mul]
  
  have hgen : ∀ t ∈ Si, ∀ (p : Ideal (A (ci w))) (hp : p.IsPrime),
      Desingularization.Functorial.StableCharts.IsRegularWithValuesIn (A (ci w)) p 𝔞 (α t) := by
    intro t ht p hp
    have hRspec : _root_.Desingularization.LogRegularModels.localizationAt (A (ci w)) p ∈
        _root_.Desingularization.LogRegularModels.spec (A (ci w)) := by
      rw [_root_.Desingularization.LogRegularModels.spec.eq_1]; exact ⟨p, hp, rfl⟩
    have htA : t ∈ A (ci w) := hSiA ht
    have htJ : t ∈ J (_root_.Desingularization.LogRegularModels.localizationAt (A (ci w)) p) := by
      rw [hSi _ hRspec, _root_.Desingularization.LogRegularModels.spanIn.eq_1]
      exact Submodule.subset_span ht
    refine Desingularization.Functorial.StableCharts.isRegularWithValuesIn_of_taylor α hp 𝔞 (S := Si)
      (fun a ha => (h𝔞mem a).2 ha) (Φ t) (hΦ t) ?_ (s0 := determinant r L (A (ci w)) * H) ?_ (hnearDen t htA)
    · intro n
      have := hst _ ((hA (ci w)).2 hRspec) t htJ n
      rwa [hSi _ hRspec] at this
    · rw [hevalDen]; exact hp.ne_top ∘ (Ideal.eq_top_iff_one p).2
  
  obtain ⟨s, hs0, hsinv, hsden⟩ := Desingularization.Functorial.StableCharts.exists_common_denominator (A (ci w)) (hch1 w)
  have hαf : α f ∈ localizedCoordinateRing r L (A (ci w)) (h w) := hch3 w f hfA
  obtain ⟨P, N, hPN⟩ := hsden _ hαf
  
  have hreg : ∀ (p : Ideal (A (ci w))), p.IsPrime → s ∉ Ideal.map (C : A (ci w) →+* MvPolynomial (Coordinate r L) (A (ci w))) p →
      Desingularization.Functorial.StableCharts.IsRegularWithValuesIn (A (ci w)) p 𝔞 (α f) := by
    intro p hp hsp
    set O := Desingularization.Functorial.StableCharts.regularSubalgebra α (A (ci w)) p hp with hO
    have hOloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra O :=
      Desingularization.Functorial.StableCharts.isLocal_regularSubalgebra α hp
    have hmemO : ∀ u : K, Desingularization.Functorial.StableCharts.IsRegularAt (A (ci w)) p (α u) → u ∈ O :=
      fun u hu => hu
    have hiO : A (ci w) ≤ O := fun a ha =>
      hmemO a (stable_chart_isRegularAt_of_hasPowerDenominator hp
        (stable_chart_not_mem_of_eval (by rw [hevalDen]; exact hp.ne_top ∘ (Ideal.eq_top_iff_one p).2))
        (hnearDen a ha))
    have hjO : A (cj w) ≤ O := fun a ha =>
      hmemO a (stable_chart_isRegularAt_of_hasPowerDenominator hp hsp (hsden _ (hch3 w a ha)))
    obtain ⟨Ri, ⟨hRi, dRi⟩, -⟩ :=
      Desingularization.SemistableReduction.BirationalAlgebra.Localizations.existsUnique_mem_spec_dominates hOloc hiO
    obtain ⟨Rj, ⟨hRj, dRj⟩, -⟩ :=
      Desingularization.SemistableReduction.BirationalAlgebra.Localizations.existsUnique_mem_spec_dominates hOloc hjO
    have hij : Ri = Rj := Desingularization.Functorial.StableCharts.eq_of_dominates hW hOloc
      ((hA (ci w)).2 hRi) ((hA (cj w)).2 hRj) dRi dRj
    have hfRi : f ∈ Submodule.span Ri Si := by
      have := hfJ Rj hRj
      rw [← hij, hSi _ hRi, _root_.Desingularization.LogRegularModels.spanIn.eq_1] at this
      exact this
    have hRiO : Ri ≤ O := dRi.1
    have key : ∀ x ∈ Submodule.span Ri Si,
        Desingularization.Functorial.StableCharts.IsRegularWithValuesIn (A (ci w)) p 𝔞 (α x) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx => exact hgen x hx p hp
      | zero => rw [map_zero]; exact Desingularization.Functorial.StableCharts.isRegularWithValuesIn_zero hp 𝔞
      | add x y _ _ hx hy => rw [map_add]; exact Desingularization.Functorial.StableCharts.isRegularWithValuesIn_add hp hx hy
      | smul a x _ hx =>
        rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
        exact Desingularization.Functorial.StableCharts.isRegularWithValuesIn_mul hp (hRiO a.2) hx
    exact key f hfRi
  
  obtain ⟨M, hM⟩ := Desingularization.Functorial.StableCharts.exists_pow_mul_mem 𝔞 s P (by
    intro p hp hsp
    obtain ⟨P', Q', hQ', hP', e⟩ := hreg p hp hsp
    refine ⟨Q', hQ', ?_⟩
    have hinj := Desingularization.Functorial.StableCharts.toFunctionField_injective (r := r) (L := L) (A (ci w))
    have : Q' * P = P' * s ^ N := by
      apply hinj
      rw [map_mul, map_mul, map_pow, ← hPN, ← e]; ring
    rw [this]
    exact Ideal.mul_mem_right _ _ hP')
  
  have h𝔞T : ∀ a ∈ 𝔞, (a : K) ∈ globalSections J (A (ci w)) := by
    intro a ha
    rw [globalSections.eq_1]
    refine ⟨a.2, fun R hR => ?_⟩
    rw [hSi R hR, _root_.Desingularization.LogRegularModels.spanIn.eq_1]
    exact Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_span_of_le
      (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hR) ((h𝔞mem a).1 ha)
  have hB : ∀ Q, Desingularization.Functorial.StableCharts.toFunctionField r L (A (ci w)) Q ∈ localizedCoordinateRing r L (A (ci w)) (h w) :=
    fun Q => Desingularization.Functorial.StableCharts.mem_away_of_mem (A (ci w)) (h w)
      (Desingularization.Functorial.StableCharts.toFunctionField_mem (A (ci w)) Q)
  have hY := Desingularization.Functorial.StableCharts.toFunctionField_mem_span h𝔞T _ hB hM
  have hb : ((Desingularization.Functorial.StableCharts.toFunctionField r L (A (ci w)) s)⁻¹) ^ (N + M) ∈
      localizedCoordinateRing r L (A (ci w)) (h w) := pow_mem hsinv _
  have heq : α f = ((Desingularization.Functorial.StableCharts.toFunctionField r L (A (ci w)) s)⁻¹) ^ (N + M) *
      Desingularization.Functorial.StableCharts.toFunctionField r L (A (ci w)) (s ^ M * P) := by
    rw [map_mul, map_pow, ← hPN, inv_pow, pow_add]
    field_simp
  rw [_root_.Desingularization.LogRegularModels.spanIn.eq_1, heq]
  have := Submodule.smul_mem _ (⟨_, hb⟩ : localizedCoordinateRing r L (A (ci w)) (h w)) hY
  rwa [Subalgebra.smul_def, smul_eq_mul] at this

end

section

open Desingularization.SemistableReduction.BallPresentations Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.FunctorialResolution.EquivariantResolution

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r L : ℕ}

theorem constantCoeff_translateToIdentity (P : MvPolynomial (Coordinate r L) K) :
    MvPolynomial.constantCoeff (Desingularization.Functorial.StableCharts.translateToIdentity r L K P) = eval identityValue P := by
  have h : (MvPolynomial.constantCoeff : MvPolynomial (Coordinate r L) K →+* K).comp
      (Desingularization.Functorial.StableCharts.translateToIdentity r L K).toRingHom = eval identityValue := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [Desingularization.Functorial.StableCharts.translateToIdentity]
    · intro x
      simp [Desingularization.Functorial.StableCharts.translateToIdentity]
  simpa using RingHom.congr_fun h P

theorem exists_taylor_expansion {ρ : LinearRepresentationData k r L} {α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} (hact : IsRationalAction ρ α) :
    ∃ Φ : K → MvPowerSeries (Coordinate r L) K, ∀ (g : K) (P Q : MvPolynomial (Coordinate r L) K), eval identityValue Q ≠ 0 →
      α g * algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) Q = algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) P →
      Φ g * Desingularization.Functorial.StableCharts.identityExpansion r L K Q = Desingularization.Functorial.StableCharts.identityExpansion r L K P := by
  choose P₀ Q₀ hQ₀ hPQ₀ _ using hact.1
  refine ⟨fun g => Desingularization.Functorial.StableCharts.identityExpansion r L K (P₀ g) *
    (Desingularization.Functorial.StableCharts.identityExpansion r L K (Q₀ g))⁻¹, ?_⟩
  intro g P Q _ hPQ
  have hc : MvPowerSeries.constantCoeff (Desingularization.Functorial.StableCharts.identityExpansion r L K (Q₀ g)) ≠ 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, Desingularization.Functorial.StableCharts.identityExpansion,
      MvPolynomial.coeff_coe]
    have h0 := Desingularization.Functorial.StableCharts.constantCoeff_translateToIdentity (Q₀ g)
    rw [MvPolynomial.constantCoeff_eq] at h0
    rw [h0]
    exact hQ₀ g
  have hpoly : P₀ g * Q = P * Q₀ g := by
    apply IsFractionRing.injective (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)
    rw [map_mul, map_mul, ← hPQ₀ g, ← hPQ]
    ring
  have hexp : Desingularization.Functorial.StableCharts.identityExpansion r L K (P₀ g) *
      Desingularization.Functorial.StableCharts.identityExpansion r L K Q =
      Desingularization.Functorial.StableCharts.identityExpansion r L K P *
      Desingularization.Functorial.StableCharts.identityExpansion r L K (Q₀ g) := by
    simp only [Desingularization.Functorial.StableCharts.identityExpansion, ← MvPolynomial.coe_mul, ← map_mul, hpoly]
  calc Desingularization.Functorial.StableCharts.identityExpansion r L K (P₀ g) *
        (Desingularization.Functorial.StableCharts.identityExpansion r L K (Q₀ g))⁻¹ *
        Desingularization.Functorial.StableCharts.identityExpansion r L K Q
      = Desingularization.Functorial.StableCharts.identityExpansion r L K P *
        (Desingularization.Functorial.StableCharts.identityExpansion r L K (Q₀ g) *
        (Desingularization.Functorial.StableCharts.identityExpansion r L K (Q₀ g))⁻¹) := by
        rw [mul_right_comm, hexp, mul_assoc]
    _ = _ := by rw [MvPowerSeries.mul_inv_cancel _ hc, mul_one]

theorem stable_chart_of_frame {j : ℕ} (F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k K j) (α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)
    {ι Λ : Type} [Fintype Λ] (A : ι → Subalgebra k K) (ci cj : Λ → ι) (h : Λ → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)
    (hch : IsChartCover α A ci cj h)
    (hnear : ∀ i, ∃ w, ci w = i ∧ cj w = i ∧ ∃ (S : Finset (Coordinate r L)) (c : Coordinate r L → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K),
      (∀ x, c x ∈ coordinateRing r L (A i)) ∧
        h w = 1 + ∑ x ∈ S, (algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (X x - C (identityValue x))) * c x)
    (hA : ∀ i, _root_.Desingularization.LogRegularModels.IsAffineChart (A i) ∧ _root_.Desingularization.LogRegularModels.spec (A i) ⊆ F.X) (J : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (hJ : F.IsAdmissibleIdeal F.X J)
    (Φ : K → MvPowerSeries (Coordinate r L) K)
    (hΦ : ∀ (g : K) (P Q : MvPolynomial (Coordinate r L) K), eval identityValue Q ≠ 0 →
      α g * algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) Q = algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) P →
      Φ g * Desingularization.Functorial.StableCharts.identityExpansion r L K Q = Desingularization.Functorial.StableCharts.identityExpansion r L K P)
    (hst : ∀ R ∈ F.X, ∀ g ∈ J R, ∀ m, MvPowerSeries.coeff m (Φ g) ∈ J R) :
    ∀ w, ∀ f ∈ globalSections J (A (cj w)),
      α f ∈ _root_.Desingularization.LogRegularModels.spanIn (localizedCoordinateRing r L (A (ci w)) (h w)) (algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) '' globalSections J (A (ci w))) := by
  exact Desingularization.Functorial.StableCharts.stable_chart α F.X F.4 A ci cj h hch hnear hA J hJ.1 Φ hΦ hst

end

end Desingularization.Functorial.StableCharts
