import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.NullPresentation
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.JacobianPowCoeffs
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisDifferentialDeterminant
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.RatFuncTaylorDegreeBound

section
variable {L : Type*} [CommRing L] {D : ℕ} (O : Subring L) (lam r J : L)

def MemDegreeBound (d : ℕ) (x : L) : Prop := ∃ o ∈ O, x = lam * r ^ (d - 1) * o

def MemDegreeBoundMulJ (d : ℕ) (x : L) : Prop := ∃ o ∈ O, x = lam * r ^ (d - 1) * J * o

def CoeffsBounded (n : ℕ) (w : MvPowerSeries (Fin D) L) : Prop :=
  constantCoeff w ∈ O ∧ ∀ β : Fin D →₀ ℕ, β ≠ 0 → β.degree ≤ n → MemDegreeBound O lam r β.degree (coeff β w)

def VanishingCoeffsBoundedMulJ (n : ℕ) (w : MvPowerSeries (Fin D) L) : Prop :=
  constantCoeff w = 0 ∧ ∀ β : Fin D →₀ ℕ, β ≠ 0 → β.degree ≤ n → MemDegreeBoundMulJ O lam r J β.degree (coeff β w)

variable {O lam r J}

theorem memDegreeBound_zero (d : ℕ) : MemDegreeBound O lam r d 0 := ⟨0, O.zero_mem, by ring⟩

theorem memDegreeBound_add {d : ℕ} {x y : L} (hx : MemDegreeBound O lam r d x) (hy : MemDegreeBound O lam r d y) : MemDegreeBound O lam r d (x + y) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨a + b, O.add_mem ha hb, by ring⟩

theorem memDegreeBound_neg {d : ℕ} {x : L} (hx : MemDegreeBound O lam r d x) : MemDegreeBound O lam r d (-x) := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact ⟨-a, O.neg_mem ha, by ring⟩

theorem memDegreeBound_mul_of_mem {d : ℕ} {x c : L} (hc : c ∈ O) (hx : MemDegreeBound O lam r d x) : MemDegreeBound O lam r d (c * x) := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact ⟨c * a, O.mul_mem hc ha, by ring⟩

theorem memDegreeBound_sum {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → L) (h : ∀ i ∈ s, MemDegreeBound O lam r d (f i)) :
    MemDegreeBound O lam r d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using memDegreeBound_zero (O := O) (lam := lam) (r := r) d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact memDegreeBound_add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem memDegreeBoundMulJ_zero (d : ℕ) : MemDegreeBoundMulJ O lam r J d 0 := ⟨0, O.zero_mem, by ring⟩

theorem memDegreeBoundMulJ_add {d : ℕ} {x y : L} (hx : MemDegreeBoundMulJ O lam r J d x) (hy : MemDegreeBoundMulJ O lam r J d y) : MemDegreeBoundMulJ O lam r J d (x + y) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨a + b, O.add_mem ha hb, by ring⟩

theorem memDegreeBoundMulJ_neg {d : ℕ} {x : L} (hx : MemDegreeBoundMulJ O lam r J d x) : MemDegreeBoundMulJ O lam r J d (-x) := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact ⟨-a, O.neg_mem ha, by ring⟩

theorem memDegreeBoundMulJ_mul_of_mem {d : ℕ} {x c : L} (hc : c ∈ O) (hx : MemDegreeBoundMulJ O lam r J d x) : MemDegreeBoundMulJ O lam r J d (c * x) := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact ⟨c * a, O.mul_mem hc ha, by ring⟩

theorem memDegreeBoundMulJ_sum {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → L) (h : ∀ i ∈ s, MemDegreeBoundMulJ O lam r J d (f i)) :
    MemDegreeBoundMulJ O lam r J d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using memDegreeBoundMulJ_zero (O := O) (lam := lam) (r := r) (J := J) d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact memDegreeBoundMulJ_add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem memDegreeBound_of_memDegreeBoundMulJ (hJ : J ∈ O) {d : ℕ} {x : L} (hx : MemDegreeBoundMulJ O lam r J d x) : MemDegreeBound O lam r d x := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact ⟨J * a, O.mul_mem hJ ha, by ring⟩

theorem memDegreeBoundMulJ_mul_of_memDegreeBound (hrJ : r * J = lam) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {x y : L} (hx : MemDegreeBound O lam r a x)
    (hy : MemDegreeBound O lam r b y) : MemDegreeBoundMulJ O lam r J (a + b) (x * y) := by
  obtain ⟨o, ho, rfl⟩ := hx
  obtain ⟨o', ho', rfl⟩ := hy
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  refine ⟨o * o', O.mul_mem ho ho', ?_⟩
  rw [show a' + 1 + (b' + 1) - 1 = a' + b' + 1 by omega, show a' + 1 - 1 = a' by omega,
    show b' + 1 - 1 = b' by omega, ← hrJ]
  ring

open Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.JacobianPowerCoefficients (degree_add_degree_of_mem_antidiagonal one_le_degree_of_ne_zero)

theorem snd_eq_of_mem_antidiagonal_of_fst_eq_zero {β : Fin D →₀ ℕ} {x : (Fin D →₀ ℕ) × (Fin D →₀ ℕ)} (hx : x ∈ Finset.HasAntidiagonal.antidiagonal β)
    (h : x.1 = 0) : x.2 = β := by
  have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  rw [h, zero_add] at this
  exact this

theorem fst_eq_of_mem_antidiagonal_of_snd_eq_zero {β : Fin D →₀ ℕ} {x : (Fin D →₀ ℕ) × (Fin D →₀ ℕ)} (hx : x ∈ Finset.HasAntidiagonal.antidiagonal β)
    (h : x.2 = 0) : x.1 = β := by
  have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  rw [h, add_zero] at this
  exact this

theorem memDegreeBoundMulJ_coeff_mul_coeff (hJ : J ∈ O) (hrJ : r * J = lam) {n : ℕ} {u v : MvPowerSeries (Fin D) L}
    (hu : ∀ β : Fin D →₀ ℕ, β ≠ 0 → β.degree ≤ n → MemDegreeBound O lam r β.degree (coeff β u))
    (hv : ∀ β : Fin D →₀ ℕ, β ≠ 0 → β.degree ≤ n → MemDegreeBound O lam r β.degree (coeff β v))
    {β : Fin D →₀ ℕ} (hβ : β.degree ≤ n + 1) {x : (Fin D →₀ ℕ) × (Fin D →₀ ℕ)} (hx : x ∈ Finset.HasAntidiagonal.antidiagonal β)
    (h1 : x.1 ≠ 0) (h2 : x.2 ≠ 0) : MemDegreeBoundMulJ O lam r J β.degree (coeff x.1 u * coeff x.2 v) := by
  have hd := degree_add_degree_of_mem_antidiagonal hx
  have a1 := one_le_degree_of_ne_zero h1
  have a2 := one_le_degree_of_ne_zero h2
  rw [← hd]
  exact memDegreeBoundMulJ_mul_of_memDegreeBound hrJ a1 a2 (hu _ h1 (by omega)) (hv _ h2 (by omega))

def coeffsBoundedSubring (hJ : J ∈ O) (hrJ : r * J = lam) (n : ℕ) : Subring (MvPowerSeries (Fin D) L) where
  carrier := {w | CoeffsBounded O lam r n w}
  mul_mem' {u v} hu hv := by
    classical
    refine ⟨by rw [map_mul]; exact O.mul_mem hu.1 hv.1, fun β hβ0 hβ => ?_⟩
    rw [coeff_mul]
    refine memDegreeBound_sum _ _ fun x hx => ?_
    by_cases h1 : x.1 = 0
    · rw [snd_eq_of_mem_antidiagonal_of_fst_eq_zero hx h1, h1, coeff_zero_eq_constantCoeff_apply]; exact memDegreeBound_mul_of_mem hu.1 (hv.2 β hβ0 hβ)
    by_cases h2 : x.2 = 0
    · rw [fst_eq_of_mem_antidiagonal_of_snd_eq_zero hx h2, h2, coeff_zero_eq_constantCoeff_apply, mul_comm]; exact memDegreeBound_mul_of_mem hv.1 (hu.2 β hβ0 hβ)
    exact memDegreeBound_of_memDegreeBoundMulJ hJ (memDegreeBoundMulJ_coeff_mul_coeff hJ hrJ (n := n) (fun β h h' => hu.2 β h h') (fun β h h' => hv.2 β h h')
      (by omega) hx h1 h2)
  one_mem' := by
    classical
    refine ⟨by simpa using O.one_mem, fun β hβ0 _ => ?_⟩
    rw [coeff_one, if_neg hβ0]; exact memDegreeBound_zero _
  add_mem' {u v} hu hv := ⟨by rw [map_add]; exact O.add_mem hu.1 hv.1,
    fun β h h' => by rw [map_add]; exact memDegreeBound_add (hu.2 β h h') (hv.2 β h h')⟩
  zero_mem' := ⟨by simpa using O.zero_mem, fun β _ _ => by simpa using memDegreeBound_zero (O := O) (lam := lam) (r := r) _⟩
  neg_mem' {u} hu := ⟨by rw [map_neg]; exact O.neg_mem hu.1, fun β h h' => by rw [map_neg]; exact memDegreeBound_neg (hu.2 β h h')⟩

theorem coeffsBounded_C (n : ℕ) {x : L} (hx : x ∈ O) : CoeffsBounded O lam r n (C x : MvPowerSeries (Fin D) L) := by
  classical
  refine ⟨by simpa using hx, fun β hβ0 _ => ?_⟩
  rw [coeff_C, if_neg hβ0]
  exact memDegreeBound_zero _

theorem coeffsBounded_succ {n : ℕ} {w : MvPowerSeries (Fin D) L} (hw : CoeffsBounded O lam r n w)
    (h : ∀ β : Fin D →₀ ℕ, β ≠ 0 → β.degree = n + 1 → MemDegreeBound O lam r β.degree (coeff β w)) :
    CoeffsBounded O lam r (n + 1) w := by
  refine ⟨hw.1, fun β h0 hβ => ?_⟩
  rcases Nat.lt_or_ge β.degree (n + 1) with h1 | h1
  · exact hw.2 β h0 (by omega)
  · exact h β h0 (by omega)

theorem coeffsBounded_of_vanishingCoeffsBoundedMulJ (hJ : J ∈ O) {n : ℕ} {w : MvPowerSeries (Fin D) L} (hw : VanishingCoeffsBoundedMulJ O lam r J n w) :
    CoeffsBounded O lam r n w :=
  ⟨by rw [hw.1]; exact O.zero_mem, fun β h h' => memDegreeBound_of_memDegreeBoundMulJ hJ (hw.2 β h h')⟩

theorem vanishingCoeffsBoundedMulJ_zero (n : ℕ) : VanishingCoeffsBoundedMulJ O lam r J n (0 : MvPowerSeries (Fin D) L) :=
  ⟨by simp, fun β _ _ => by simpa using memDegreeBoundMulJ_zero (O := O) (lam := lam) (r := r) (J := J) _⟩

theorem vanishingCoeffsBoundedMulJ_add {n : ℕ} {u v : MvPowerSeries (Fin D) L} (hu : VanishingCoeffsBoundedMulJ O lam r J n u) (hv : VanishingCoeffsBoundedMulJ O lam r J n v) :
    VanishingCoeffsBoundedMulJ O lam r J n (u + v) :=
  ⟨by simp [hu.1, hv.1], fun β h h' => by rw [map_add]; exact memDegreeBoundMulJ_add (hu.2 β h h') (hv.2 β h h')⟩

theorem vanishingCoeffsBoundedMulJ_neg {n : ℕ} {u : MvPowerSeries (Fin D) L} (hu : VanishingCoeffsBoundedMulJ O lam r J n u) : VanishingCoeffsBoundedMulJ O lam r J n (-u) :=
  ⟨by simp [hu.1], fun β h h' => by rw [map_neg]; exact memDegreeBoundMulJ_neg (hu.2 β h h')⟩

theorem vanishingCoeffsBoundedMulJ_mul_of_coeffsBounded (hJ : J ∈ O) (hrJ : r * J = lam) {n : ℕ} {u v : MvPowerSeries (Fin D) L}
    (hu0 : constantCoeff u = 0) (hu : CoeffsBounded O lam r n u) (hv0 : constantCoeff v = 0) (hv : CoeffsBounded O lam r n v) :
    VanishingCoeffsBoundedMulJ O lam r J (n + 1) (u * v) := by
  classical
  refine ⟨by simp [hu0], fun β hβ0 hβ => ?_⟩
  rw [coeff_mul]
  refine memDegreeBoundMulJ_sum _ _ fun x hx => ?_
  by_cases h1 : x.1 = 0
  · rw [h1, coeff_zero_eq_constantCoeff_apply, hu0, zero_mul]; exact memDegreeBoundMulJ_zero _
  by_cases h2 : x.2 = 0
  · rw [h2, coeff_zero_eq_constantCoeff_apply, hv0, mul_zero]; exact memDegreeBoundMulJ_zero _
  exact memDegreeBoundMulJ_coeff_mul_coeff hJ hrJ hu.2 hv.2 hβ hx h1 h2

theorem vanishingCoeffsBoundedMulJ_mul (hJ : J ∈ O) (hrJ : r * J = lam) {n : ℕ} {w v : MvPowerSeries (Fin D) L}
    (hw : VanishingCoeffsBoundedMulJ O lam r J (n + 1) w) (hv : CoeffsBounded O lam r n v) : VanishingCoeffsBoundedMulJ O lam r J (n + 1) (w * v) := by
  classical
  refine ⟨by simp [hw.1], fun β hβ0 hβ => ?_⟩
  rw [coeff_mul]
  refine memDegreeBoundMulJ_sum _ _ fun x hx => ?_
  by_cases h1 : x.1 = 0
  · rw [h1, coeff_zero_eq_constantCoeff_apply, hw.1, zero_mul]; exact memDegreeBoundMulJ_zero _
  by_cases h2 : x.2 = 0
  · rw [fst_eq_of_mem_antidiagonal_of_snd_eq_zero hx h2, h2, coeff_zero_eq_constantCoeff_apply, mul_comm]; exact memDegreeBoundMulJ_mul_of_mem hv.1 (hw.2 β hβ0 hβ)
  have hd := degree_add_degree_of_mem_antidiagonal hx
  have a2 := one_le_degree_of_ne_zero h2
  exact memDegreeBoundMulJ_coeff_mul_coeff hJ hrJ (n := n) (fun γ h h' => memDegreeBound_of_memDegreeBoundMulJ hJ (hw.2 γ h (by omega))) hv.2 hβ hx h1 h2

theorem vanishingCoeffsBoundedMulJ_jet_mul (hJ : J ∈ O) (hrJ : r * J = lam) {n : ℕ} {w w' l l' : MvPowerSeries (Fin D) L} {x x' : L}
    (hx : x ∈ O) (hl0 : constantCoeff l = 0) (hl : CoeffsBounded O lam r n l) (hl0' : constantCoeff l' = 0)
    (hl' : CoeffsBounded O lam r n l') (hw' : CoeffsBounded O lam r n w') (hr : VanishingCoeffsBoundedMulJ O lam r J (n + 1) (w - C x - l))
    (hr' : VanishingCoeffsBoundedMulJ O lam r J (n + 1) (w' - C x' - l')) :
    VanishingCoeffsBoundedMulJ O lam r J (n + 1) (w * w' - C (x * x') - (C x * l' + C x' * l)) := by
  have e : w * w' - C (x * x') - (C x * l' + C x' * l)
      = l * l' + (w' - C x' - l') * (C x + l) + (w - C x - l) * w' := by
    rw [map_mul]; ring
  rw [e]
  refine vanishingCoeffsBoundedMulJ_add (vanishingCoeffsBoundedMulJ_add (vanishingCoeffsBoundedMulJ_mul_of_coeffsBounded hJ hrJ hl0 hl hl0' hl') (vanishingCoeffsBoundedMulJ_mul hJ hrJ hr' ?_)) (vanishingCoeffsBoundedMulJ_mul hJ hrJ hr hw')
  exact (coeffsBoundedSubring hJ hrJ n).add_mem (coeffsBounded_C n hx) hl

end

section
open Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes MvPolynomial
open Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.JacobianPowerCoefficients (det_mem_and_adjugate_mem coeff_coeffDeriv coeffDeriv_add coeffDeriv_C coeffDeriv_mul_X)

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L] {q e D : ℕ}

theorem algebraMap_mem_adjoin_range (θ : Fin q → K) (c : k) : algebraMap k K c ∈ Algebra.adjoin k (Set.range θ) :=
  Subalgebra.algebraMap_mem _ c

theorem aeval_mem_adjoin_range (θ : Fin q → K) (P : MvPolynomial (Fin q) k) : aeval θ P ∈ Algebra.adjoin k (Set.range θ) := by
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨P, rfl⟩

theorem apply_mem_adjoin_range (θ : Fin q → K) (i : Fin q) : θ i ∈ Algebra.adjoin k (Set.range θ) :=
  Algebra.subset_adjoin ⟨i, rfl⟩

theorem jacobianAt_mem_adjoin (δ : Fin e → Derivation ℤ k k) (θ : Fin q → K) {ρ : ℕ} (h : Fin ρ → MvPolynomial (Fin q) k)
    (a : Fin ρ) (c : Fin q ⊕ Fin e) : jacobianAt δ θ h a c ∈ Algebra.adjoin k (Set.range θ) := by
  cases c with
  | inl i => exact aeval_mem_adjoin_range θ _
  | inr m => exact aeval_mem_adjoin_range θ _

noncomputable def thetaIncrement (tay : K →+* MvPowerSeries (Fin D) L) (θ : Fin q → K) (i : Fin q) : MvPowerSeries (Fin D) L :=
  tay (θ i) - MvPowerSeries.C (algebraMap K L (θ i))

noncomputable def groundIncrement (tay : K →+* MvPowerSeries (Fin D) L) (s : Fin e → k) (m : Fin e) : MvPowerSeries (Fin D) L :=
  tay (algebraMap k K (s m)) - MvPowerSeries.C (algebraMap K L (algebraMap k K (s m)))

noncomputable def groundLinearTerm (tay : K →+* MvPowerSeries (Fin D) L) (s : Fin e → k) (δ : Fin e → Derivation ℤ k k) (c : k) :
    MvPowerSeries (Fin D) L :=
  ∑ m, MvPowerSeries.C (algebraMap K L (algebraMap k K (δ m c))) * groundIncrement tay s m

noncomputable def polynomialLinearTerm (tay : K →+* MvPowerSeries (Fin D) L) (s : Fin e → k) (δ : Fin e → Derivation ℤ k k)
    (θ : Fin q → K) (h : MvPolynomial (Fin q) k) : MvPowerSeries (Fin D) L :=
  ∑ i, MvPowerSeries.C (algebraMap K L (aeval θ (pderiv i h))) * thetaIncrement tay θ i +
    ∑ m, MvPowerSeries.C (algebraMap K L (aeval θ (coeffDeriv (δ m) h))) * groundIncrement tay s m

variable {s : Fin e → k} {δ : Fin e → Derivation ℤ k k} {θ : Fin q → K} {tay : K →+* MvPowerSeries (Fin D) L}
  {O : Subring L} {lam r J : L}

theorem coeffsBounded_sub_C_of_mem_adjoin (hJ : J ∈ O) (hrJ : r * J = lam) (hA : ∀ a ∈ Algebra.adjoin k (Set.range θ), algebraMap K L a ∈ O)
    (h0 : ∀ f, constantCoeff (tay f) = algebraMap K L f) {n : ℕ}
    (IH : ∀ f ∈ Algebra.adjoin k (Set.range θ), CoeffsBounded O lam r n (tay f)) {f : K}
    (hf : f ∈ Algebra.adjoin k (Set.range θ)) :
    constantCoeff (tay f - MvPowerSeries.C (algebraMap K L f)) = 0 ∧ CoeffsBounded O lam r n (tay f - MvPowerSeries.C (algebraMap K L f)) :=
  ⟨by simp [h0], (coeffsBoundedSubring hJ hrJ n).sub_mem (IH f hf) (coeffsBounded_C n (hA f hf))⟩

theorem coeffsBounded_groundLinearTerm (hJ : J ∈ O) (hrJ : r * J = lam) (hA : ∀ a ∈ Algebra.adjoin k (Set.range θ), algebraMap K L a ∈ O)
    (h0 : ∀ f, constantCoeff (tay f) = algebraMap K L f) {n : ℕ}
    (IH : ∀ f ∈ Algebra.adjoin k (Set.range θ), CoeffsBounded O lam r n (tay f)) (c : k) :
    constantCoeff (groundLinearTerm tay s δ c) = 0 ∧ CoeffsBounded O lam r n (groundLinearTerm tay s δ c) := by
  refine ⟨by simp [groundLinearTerm, groundIncrement, h0], ?_⟩
  refine (coeffsBoundedSubring hJ hrJ n).sum_mem fun m _ => (coeffsBoundedSubring hJ hrJ n).mul_mem (coeffsBounded_C n (hA _ (algebraMap_mem_adjoin_range θ _))) ?_
  exact (coeffsBounded_sub_C_of_mem_adjoin hJ hrJ hA h0 IH (algebraMap_mem_adjoin_range θ (s m))).2

theorem groundLinearTerm_add (c c' : k) : groundLinearTerm tay s δ (c + c') = groundLinearTerm tay s δ c + groundLinearTerm tay s δ c' := by
  simp [groundLinearTerm, add_mul, Finset.sum_add_distrib]

theorem groundLinearTerm_neg (c : k) : groundLinearTerm tay s δ (-c) = -groundLinearTerm tay s δ c := by
  simp [groundLinearTerm, neg_mul, Finset.sum_neg_distrib]

theorem groundLinearTerm_mul (c c' : k) : groundLinearTerm tay s δ (c * c') =
    MvPowerSeries.C (algebraMap K L (algebraMap k K c)) * groundLinearTerm tay s δ c' + MvPowerSeries.C (algebraMap K L (algebraMap k K c')) * groundLinearTerm tay s δ c := by
  simp only [groundLinearTerm, Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum, mul_assoc]

theorem vanishingCoeffsBoundedMulJ_sub_groundLinearTerm (p : ℕ) [Fact p.Prime] [CharP L p] (hpk : (p : k) = 0) (hJ : J ∈ O) (hrJ : r * J = lam)
    (hA : ∀ a ∈ Algebra.adjoin k (Set.range θ), algebraMap K L a ∈ O)
    (hs : ∀ m m', δ m (s m') = if m = m' then 1 else 0)
    (hspan : ∀ c : k, ∃ a : (Fin e → Fin p) → k, c = ∑ I, (∏ m, s m ^ (I m : ℕ)) * a I ^ p)
    (h0 : ∀ f, constantCoeff (tay f) = algebraMap K L f) {n : ℕ}
    (IH : ∀ f ∈ Algebra.adjoin k (Set.range θ), CoeffsBounded O lam r n (tay f)) (c : k) :
    VanishingCoeffsBoundedMulJ O lam r J (n + 1) (tay (algebraMap k K c) - MvPowerSeries.C (algebraMap K L (algebraMap k K c)) - groundLinearTerm tay s δ c) := by
  have : CharP (MvPowerSeries (Fin D) L) p :=
    charP_of_injective_ringHom (MvPowerSeries.C_injective (σ := Fin D) (R := L)) p
  let S : Subring k :=
    { carrier := {c | VanishingCoeffsBoundedMulJ O lam r J (n + 1)
        (tay (algebraMap k K c) - MvPowerSeries.C (algebraMap K L (algebraMap k K c)) - groundLinearTerm tay s δ c)}
      mul_mem' := by
        intro a b ha hb
        have hl := coeffsBounded_groundLinearTerm (s := s) (δ := δ) hJ hrJ hA h0 IH a
        have hl' := coeffsBounded_groundLinearTerm (s := s) (δ := δ) hJ hrJ hA h0 IH b
        have := vanishingCoeffsBoundedMulJ_jet_mul hJ hrJ (hA _ (algebraMap_mem_adjoin_range θ a)) hl.1 hl.2 hl'.1 hl'.2 (IH _ (algebraMap_mem_adjoin_range θ b)) ha hb
        show VanishingCoeffsBoundedMulJ _ _ _ _ _ _
        have e : tay (algebraMap k K (a * b)) = tay (algebraMap k K a) * tay (algebraMap k K b) := by
          rw [map_mul, map_mul]
        rw [groundLinearTerm_mul, e, (algebraMap k K).map_mul, (algebraMap K L).map_mul]
        exact this
      one_mem' := by
        show VanishingCoeffsBoundedMulJ _ _ _ _ _ _
        have : groundLinearTerm tay s δ (1 : k) = 0 := by simp [groundLinearTerm]
        rw [this, map_one, map_one, map_one, map_one, sub_self, sub_zero]; exact vanishingCoeffsBoundedMulJ_zero _
      add_mem' := by
        intro a b ha hb
        show VanishingCoeffsBoundedMulJ _ _ _ _ _ _
        have e : tay (algebraMap k K (a + b)) - MvPowerSeries.C (algebraMap K L (algebraMap k K (a + b))) - groundLinearTerm tay s δ (a + b) =
            (tay (algebraMap k K a) - MvPowerSeries.C (algebraMap K L (algebraMap k K a)) - groundLinearTerm tay s δ a) +
            (tay (algebraMap k K b) - MvPowerSeries.C (algebraMap K L (algebraMap k K b)) - groundLinearTerm tay s δ b) := by
          rw [groundLinearTerm_add]; simp only [map_add]; ring
        rw [e]; exact vanishingCoeffsBoundedMulJ_add ha hb
      zero_mem' := by
        show VanishingCoeffsBoundedMulJ _ _ _ _ _ _
        have : groundLinearTerm tay s δ (0 : k) = 0 := by simp [groundLinearTerm]
        rw [this]; simpa using vanishingCoeffsBoundedMulJ_zero (O := O) (lam := lam) (r := r) (J := J) (D := D) (n + 1)
      neg_mem' := by
        intro a ha
        show VanishingCoeffsBoundedMulJ _ _ _ _ _ _
        have e : tay (algebraMap k K (-a)) - MvPowerSeries.C (algebraMap K L (algebraMap k K (-a))) - groundLinearTerm tay s δ (-a) =
            -(tay (algebraMap k K a) - MvPowerSeries.C (algebraMap K L (algebraMap k K a)) - groundLinearTerm tay s δ a) := by
          rw [groundLinearTerm_neg]; simp only [map_neg]; ring
        rw [e]; exact vanishingCoeffsBoundedMulJ_neg ha }
  have hsS : ∀ m, s m ∈ S := by
    intro m
    show VanishingCoeffsBoundedMulJ _ _ _ _ _ _
    have : groundLinearTerm tay s δ (s m) = groundIncrement tay s m := by
      simp only [groundLinearTerm, hs]
      simp [Finset.sum_ite_eq']
    rw [this, groundIncrement, sub_self]; exact vanishingCoeffsBoundedMulJ_zero _
  have hpS : ∀ a : k, a ^ p ∈ S := by
    intro a
    show VanishingCoeffsBoundedMulJ _ _ _ _ _ _
    have hd : groundLinearTerm tay s δ (a ^ p) = 0 := by
      simp [groundLinearTerm, Derivation.leibniz_pow, nsmul_eq_mul, hpk]
    set w := tay (algebraMap k K a) - MvPowerSeries.C (algebraMap K L (algebraMap k K a)) with hw
    have e : tay (algebraMap k K (a ^ p)) - MvPowerSeries.C (algebraMap K L (algebraMap k K (a ^ p))) - groundLinearTerm tay s δ (a ^ p) =
        w * w ^ (p - 1) := by
      rw [hd, map_pow, map_pow, map_pow, map_pow, ← pow_succ', Nat.sub_add_cancel (Fact.out : p.Prime).one_le]
      have : tay (algebraMap k K a) = w + MvPowerSeries.C (algebraMap K L (algebraMap k K a)) := by rw [hw]; ring
      rw [this, add_pow_char]; ring
    rw [e]
    have hi := coeffsBounded_sub_C_of_mem_adjoin hJ hrJ hA h0 IH (algebraMap_mem_adjoin_range θ a)
    have hp1 : p - 1 ≠ 0 := by have := (Fact.out : p.Prime).two_le; omega
    exact vanishingCoeffsBoundedMulJ_mul_of_coeffsBounded hJ hrJ hi.1 hi.2 (by rw [map_pow, hi.1, zero_pow hp1]) ((coeffsBoundedSubring hJ hrJ n).pow_mem hi.2 _)
  have hc : c ∈ S := by
    obtain ⟨a, ha⟩ := hspan c
    rw [ha]
    exact S.sum_mem fun I _ => S.mul_mem (S.prod_mem fun m _ => S.pow_mem (hsS m) _) (hpS (a I))
  exact hc

theorem aeval_pderiv_mul_X (h : MvPolynomial (Fin q) k) (i i' : Fin q) :
    MvPolynomial.aeval θ (MvPolynomial.pderiv i' (h * MvPolynomial.X i)) = MvPolynomial.aeval θ (MvPolynomial.pderiv i' h) * θ i + if i' = i then MvPolynomial.aeval θ h else 0 := by
  rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X]
  by_cases hi : i' = i
  · subst hi; simp
  · simp [Pi.single_apply, Ne.symm hi, hi]

theorem polynomialLinearTerm_C (c : k) : polynomialLinearTerm tay s δ θ (MvPolynomial.C c) = groundLinearTerm tay s δ c := by
  simp [polynomialLinearTerm, groundLinearTerm, coeffDeriv_C]

theorem polynomialLinearTerm_add (h h' : MvPolynomial (Fin q) k) : polynomialLinearTerm tay s δ θ (h + h') = polynomialLinearTerm tay s δ θ h + polynomialLinearTerm tay s δ θ h' := by
  simp only [polynomialLinearTerm, map_add, coeffDeriv_add, add_mul, Finset.sum_add_distrib]; ring

theorem polynomialLinearTerm_mul_X (h : MvPolynomial (Fin q) k) (i : Fin q) : polynomialLinearTerm tay s δ θ (h * MvPolynomial.X i) =
    MvPowerSeries.C (algebraMap K L (aeval θ h)) * thetaIncrement tay θ i + MvPowerSeries.C (algebraMap K L (θ i)) * polynomialLinearTerm tay s δ θ h := by
  simp only [polynomialLinearTerm, aeval_pderiv_mul_X, coeffDeriv_mul_X, map_mul, aeval_X, map_add, add_mul, Finset.sum_add_distrib,
    apply_ite (algebraMap K L), apply_ite (MvPowerSeries.C (σ := Fin D) (R := L)), map_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_add, Finset.mul_sum]
  have e1 : ∀ x, MvPowerSeries.C (algebraMap K L (aeval θ (pderiv x h))) * MvPowerSeries.C (algebraMap K L (θ i)) * thetaIncrement tay θ x =
      MvPowerSeries.C (algebraMap K L (θ i)) * (MvPowerSeries.C (algebraMap K L (aeval θ (pderiv x h))) * thetaIncrement tay θ x) := fun x => by ring
  have e2 : ∀ x, MvPowerSeries.C (algebraMap K L (aeval θ (coeffDeriv (δ x) h))) * MvPowerSeries.C (algebraMap K L (θ i)) * groundIncrement tay s x =
      MvPowerSeries.C (algebraMap K L (θ i)) * (MvPowerSeries.C (algebraMap K L (aeval θ (coeffDeriv (δ x) h))) * groundIncrement tay s x) := fun x => by ring
  simp only [e1, e2]; ring

theorem vanishingCoeffsBoundedMulJ_sub_polynomialLinearTerm (p : ℕ) [Fact p.Prime] [CharP L p] (hpk : (p : k) = 0) (hJ : J ∈ O) (hrJ : r * J = lam)
    (hA : ∀ a ∈ Algebra.adjoin k (Set.range θ), algebraMap K L a ∈ O)
    (hs : ∀ m m', δ m (s m') = if m = m' then 1 else 0)
    (hspan : ∀ c : k, ∃ a : (Fin e → Fin p) → k, c = ∑ I, (∏ m, s m ^ (I m : ℕ)) * a I ^ p)
    (h0 : ∀ f, constantCoeff (tay f) = algebraMap K L f) {n : ℕ}
    (IH : ∀ f ∈ Algebra.adjoin k (Set.range θ), CoeffsBounded O lam r n (tay f)) (h : MvPolynomial (Fin q) k) :
    VanishingCoeffsBoundedMulJ O lam r J (n + 1) (tay (aeval θ h) - MvPowerSeries.C (algebraMap K L (aeval θ h)) - polynomialLinearTerm tay s δ θ h) := by
  induction h using MvPolynomial.induction_on with
  | C c =>
    rw [polynomialLinearTerm_C (tay := tay) (s := s) (δ := δ) (θ := θ) c, aeval_C]; exact vanishingCoeffsBoundedMulJ_sub_groundLinearTerm p hpk hJ hrJ hA hs hspan h0 IH c
  | add a b ha hb =>
    have e : tay (aeval θ (a + b)) - MvPowerSeries.C (algebraMap K L (aeval θ (a + b))) - polynomialLinearTerm tay s δ θ (a + b) =
        (tay (aeval θ a) - MvPowerSeries.C (algebraMap K L (aeval θ a)) - polynomialLinearTerm tay s δ θ a) +
        (tay (aeval θ b) - MvPowerSeries.C (algebraMap K L (aeval θ b)) - polynomialLinearTerm tay s δ θ b) := by
      rw [polynomialLinearTerm_add (tay := tay) (s := s) (δ := δ) (θ := θ) a b]; simp only [map_add]; ring
    rw [e]; exact vanishingCoeffsBoundedMulJ_add ha hb
  | mul_X a i ha =>
    have hpl0 : constantCoeff (polynomialLinearTerm tay s δ θ a) = 0 := by simp [polynomialLinearTerm, thetaIncrement, groundIncrement, h0]
    have hplg : CoeffsBounded O lam r n (polynomialLinearTerm tay s δ θ a) := by
      refine (coeffsBoundedSubring hJ hrJ n).add_mem ((coeffsBoundedSubring hJ hrJ n).sum_mem fun x _ => ?_)
        ((coeffsBoundedSubring hJ hrJ n).sum_mem fun x _ => ?_)
      · exact (coeffsBoundedSubring hJ hrJ n).mul_mem (coeffsBounded_C n (hA _ (aeval_mem_adjoin_range θ _)))
          (coeffsBounded_sub_C_of_mem_adjoin hJ hrJ hA h0 IH (apply_mem_adjoin_range θ x)).2
      · exact (coeffsBoundedSubring hJ hrJ n).mul_mem (coeffsBounded_C n (hA _ (aeval_mem_adjoin_range θ _)))
          (coeffsBounded_sub_C_of_mem_adjoin hJ hrJ hA h0 IH (algebraMap_mem_adjoin_range θ (s x))).2
    have hzi := coeffsBounded_sub_C_of_mem_adjoin hJ hrJ hA h0 IH (apply_mem_adjoin_range θ i)
    have hr' : VanishingCoeffsBoundedMulJ O lam r J (n + 1) (tay (θ i) - MvPowerSeries.C (algebraMap K L (θ i)) - thetaIncrement tay θ i) := by
      rw [thetaIncrement, sub_self]; exact vanishingCoeffsBoundedMulJ_zero _
    have := vanishingCoeffsBoundedMulJ_jet_mul hJ hrJ (hA _ (aeval_mem_adjoin_range θ a)) hpl0 hplg hzi.1 hzi.2 (IH _ (apply_mem_adjoin_range θ i)) ha hr'
    rw [polynomialLinearTerm_mul_X (tay := tay) (s := s) (δ := δ) (θ := θ) a i]
    simp only [map_mul, aeval_X, thetaIncrement] at this ⊢
    exact this

end

section
open Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes MvPolynomial
open Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.JacobianPowerCoefficients (det_mem_and_adjugate_mem)

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L] {q e D : ℕ}
variable {s : Fin e → k} {δ : Fin e → Derivation ℤ k k} {θ : Fin q → K} {tay : K →+* MvPowerSeries (Fin D) L}
  {O : Subring L} {lam r J : L}

theorem polynomialLinearTerm_eq_sum_jacobianAt {ρ : ℕ} (h : Fin ρ → MvPolynomial (Fin q) k) (a : Fin ρ) :
    polynomialLinearTerm tay s δ θ (h a) = ∑ c, MvPowerSeries.C (algebraMap K L (jacobianAt δ θ h a c)) * Sum.elim (thetaIncrement tay θ) (groundIncrement tay s) c := by
  simp [polynomialLinearTerm, jacobianAt, Fintype.sum_sum_type]

theorem coeffsBounded_C_mul_X (n : ℕ) (hl : lam ∈ O) (t : Fin D) :
    CoeffsBounded O lam r n (MvPowerSeries.C lam * MvPowerSeries.X t : MvPowerSeries (Fin D) L) := by
  classical
  refine ⟨by simpa using O.zero_mem, fun β hβ0 _ => ?_⟩
  rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X]
  split_ifs with h
  · subst h
    refine ⟨1, O.one_mem, ?_⟩
    simp [Finsupp.degree_single]
  · rw [mul_zero]; exact memDegreeBound_zero _

theorem coeffsBounded_succ_of_mem_adjoin (p : ℕ) [Fact p.Prime] [CharP L p] (hpk : (p : k) = 0) {l : ℕ} (g : Fin l → MvPolynomial (Fin q) k)
    (σv : Fin l ⊕ Fin D ≃ Fin q ⊕ Fin e) (hJ : J ∈ O) (hrJ : r * J = lam) (hl : lam ∈ O) (hJ0 : J ≠ 0)
    (hA : ∀ a ∈ Algebra.adjoin k (Set.range θ), algebraMap K L a ∈ O)
    (hs : ∀ m m', δ m (s m') = if m = m' then 1 else 0)
    (hspan : ∀ c : k, ∃ a : (Fin e → Fin p) → k, c = ∑ I, (∏ m, s m ^ (I m : ℕ)) * a I ^ p)
    (hg : ∀ i, aeval θ (g i) = 0) (h0 : ∀ f, MvPowerSeries.constantCoeff (tay f) = algebraMap K L f)
    (hτ : ∀ t, tay (Sum.elim θ (fun m => algebraMap k K (s m)) (σv (Sum.inr t))) =
      MvPowerSeries.C (algebraMap K L (Sum.elim θ (fun m => algebraMap k K (s m)) (σv (Sum.inr t)))) +
        MvPowerSeries.C lam * MvPowerSeries.X t)
    (hJdef : J = algebraMap K L ((jacobianAt δ θ g).submatrix id (fun i => σv (Sum.inl i))).det)
    (hmin : ∀ C' : Fin l → Fin q ⊕ Fin e, Function.Injective C' →
      algebraMap K L ((jacobianAt δ θ g).submatrix id C').det / J ∈ O) {n : ℕ}
    (IH : ∀ f ∈ Algebra.adjoin k (Set.range θ), CoeffsBounded O lam r n (tay f)) :
    ∀ f ∈ Algebra.adjoin k (Set.range θ), CoeffsBounded O lam r (n + 1) (tay f) := by
  classical
  set W : Fin q ⊕ Fin e → MvPowerSeries (Fin D) L := Sum.elim (thetaIncrement tay θ) (groundIncrement tay s) with hW
  have hWv : ∀ c, W c = tay (Sum.elim θ (fun m => algebraMap k K (s m)) c) -
      MvPowerSeries.C (algebraMap K L (Sum.elim θ (fun m => algebraMap k K (s m)) c)) := by
    intro c; cases c <;> rfl
  have hWτ : ∀ t, W (σv (Sum.inr t)) = MvPowerSeries.C lam * MvPowerSeries.X t := by
    intro t; rw [hWv, hτ, add_sub_cancel_left]
  let R : Fin l → MvPowerSeries (Fin D) L := fun a =>
    tay (aeval θ (g a)) - MvPowerSeries.C (algebraMap K L (aeval θ (g a))) - polynomialLinearTerm tay s δ θ (g a)
  have hR : ∀ a, VanishingCoeffsBoundedMulJ O lam r J (n + 1) (R a) := fun a => vanishingCoeffsBoundedMulJ_sub_polynomialLinearTerm p hpk hJ hrJ hA hs hspan h0 IH _
  have hR0 : ∀ a, R a = -polynomialLinearTerm tay s δ θ (g a) := by
    intro a; simp only [R, hg a, map_zero, sub_zero, zero_sub]
  let Mm : Matrix (Fin l) (Fin l) L := fun a i => algebraMap K L (jacobianAt δ θ g a (σv (Sum.inl i)))
  have hMmdet : Mm.det = J := by
    rw [hJdef, RingHom.map_det]; rfl
  have hMmMemO : ∀ a b, Mm a b ∈ O := fun a b => hA _ (jacobianAt_mem_adjoin δ θ g a _)
  have hda := det_mem_and_adjugate_mem O Mm hMmMemO
  let col : Fin D → Fin l → L := fun t a => algebraMap K L (jacobianAt δ θ g a (σv (Sum.inr t)))
  let ρ : Fin l → Fin D → L := fun i t => algebraMap K L ((jacobianAt δ θ g).submatrix id
    (Function.update (fun i => σv (Sum.inl i)) i (σv (Sum.inr t)))).det / J
  have hρO : ∀ i t, ρ i t ∈ O := by
    intro i t
    refine hmin _ ?_
    intro a b hab
    by_cases ha : a = i <;> by_cases hb : b = i
    · rw [ha, hb]
    · rw [ha, Function.update_self, Function.update_of_ne hb] at hab
      exact absurd (σv.injective hab) (by simp)
    · rw [hb, Function.update_self, Function.update_of_ne ha] at hab
      exact absurd (σv.injective hab) (by simp)
    · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
      exact Sum.inl_injective (σv.injective hab)
  have hcr : ∀ i t, Mm.adjugate.mulVec (col t) i = J * ρ i t := by
    intro i t
    rw [← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply, mul_div_cancel₀ _ hJ0, RingHom.map_det]
    congr 1
    ext a c
    by_cases hc : c = i
    · subst hc; simp [Matrix.updateCol_apply, col]
    · rw [Matrix.updateCol_ne hc]; simp [Function.update_of_ne hc, Mm]
  have key : ∀ β : Fin D →₀ ℕ, β ≠ 0 → β.degree = n + 1 → ∀ i,
      MemDegreeBound O lam r β.degree (MvPowerSeries.coeff β (W (σv (Sum.inl i)))) := by
    intro β hβ0 hβ i
    let x : Fin l → L := fun i => MvPowerSeries.coeff β (W (σv (Sum.inl i)))
    let wt : Fin D → L := fun t => MvPowerSeries.coeff β (W (σv (Sum.inr t)))
    let Rv : Fin l → L := fun a => MvPowerSeries.coeff β (R a)
    have hv : Mm.mulVec x = -Rv - ∑ t, wt t • col t := by
      funext a
      have hlp : MvPowerSeries.coeff β (polynomialLinearTerm tay s δ θ (g a)) = ∑ i, Mm a i * x i + ∑ t, wt t * col t a := by
        rw [polynomialLinearTerm_eq_sum_jacobianAt, map_sum]
        simp only [MvPowerSeries.coeff_C_mul]
        rw [← Equiv.sum_comp σv, Fintype.sum_sum_type]
        exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun t _ => mul_comm _ _)
      have hRa : Rv a = -MvPowerSeries.coeff β (polynomialLinearTerm tay s δ θ (g a)) := by
        simp only [Rv, hR0, map_neg]
      simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      rw [hRa, hlp]; ring
    have hv2 : J • x = Mm.adjugate.mulVec (-Rv - ∑ t, wt t • col t) := by
      rw [← hv, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, hMmdet]
    have hRb : ∀ a, ∃ o ∈ O, Rv a = lam * r ^ n * J * o := by
      intro a
      have := (hR a).2 β hβ0 (by omega)
      rw [hβ] at this
      obtain ⟨o, ho, h⟩ := this
      exact ⟨o, ho, by rw [show n + 1 - 1 = n by omega] at h; exact h⟩
    choose o ho hoeq using hRb
    have hxi := congrFun hv2 i
    rw [Matrix.mulVec_sub, Matrix.mulVec_neg, Matrix.mulVec_sum] at hxi
    simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.neg_apply, Finset.sum_apply,
      hcr] at hxi
    have e1 : Mm.adjugate.mulVec Rv i = J * (lam * r ^ n * ∑ a, Mm.adjugate i a * o a) := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [hoeq a]; ring
    have e2 : ∑ t, wt t * (J * ρ i t) = J * ∑ t, ρ i t * wt t := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
    rw [e1, e2] at hxi
    have hx : x i = lam * r ^ n * (-∑ a, Mm.adjugate i a * o a) + -∑ t, ρ i t * wt t := by
      apply mul_left_cancel₀ hJ0; rw [hxi]; ring
    show MemDegreeBound O lam r β.degree (x i)
    rw [hx]
    refine memDegreeBound_add ⟨_, O.neg_mem (O.sum_mem fun a _ => O.mul_mem (hda.2 i a) (ho a)), by rw [hβ, Nat.add_sub_cancel]⟩ ?_
    refine memDegreeBound_neg (memDegreeBound_sum _ _ fun t _ => memDegreeBound_mul_of_mem (hρO i t) ?_)
    have := (coeffsBounded_C_mul_X (r := r) (n + 1) hl t).2 β hβ0 (by omega)
    simpa only [wt, hWτ] using this
  have hWg : ∀ c, CoeffsBounded O lam r (n + 1) (W c) := by
    intro c
    obtain ⟨x, rfl⟩ := σv.surjective c
    cases x with
    | inr t => rw [hWτ]; exact coeffsBounded_C_mul_X _ hl t
    | inl i =>
      refine coeffsBounded_succ ?_ (fun β h0' hβ => key β h0' hβ i)
      rcases hc : σv (Sum.inl i) with i' | m
      · exact (coeffsBounded_sub_C_of_mem_adjoin hJ hrJ hA h0 IH (apply_mem_adjoin_range θ i')).2
      · exact (coeffsBounded_sub_C_of_mem_adjoin hJ hrJ hA h0 IH (algebraMap_mem_adjoin_range θ (s m))).2
  have hk : ∀ c : k, CoeffsBounded O lam r (n + 1) (tay (algebraMap k K c)) := by
    intro c
    have e : tay (algebraMap k K c) = MvPowerSeries.C (algebraMap K L (algebraMap k K c)) + groundLinearTerm tay s δ c +
        (tay (algebraMap k K c) - MvPowerSeries.C (algebraMap K L (algebraMap k K c)) - groundLinearTerm tay s δ c) := by ring
    rw [e]
    refine (coeffsBoundedSubring hJ hrJ (n + 1)).add_mem ((coeffsBoundedSubring hJ hrJ (n + 1)).add_mem (coeffsBounded_C _ (hA _ (algebraMap_mem_adjoin_range θ c))) ?_)
      (coeffsBounded_of_vanishingCoeffsBoundedMulJ hJ (vanishingCoeffsBoundedMulJ_sub_groundLinearTerm p hpk hJ hrJ hA hs hspan h0 IH c))
    exact (coeffsBoundedSubring hJ hrJ (n + 1)).sum_mem fun m _ =>
      (coeffsBoundedSubring hJ hrJ (n + 1)).mul_mem (coeffsBounded_C _ (hA _ (algebraMap_mem_adjoin_range θ _))) (hWg (Sum.inr m))
  have hθ : ∀ i, CoeffsBounded O lam r (n + 1) (tay (θ i)) := by
    intro i
    have e : tay (θ i) = MvPowerSeries.C (algebraMap K L (θ i)) + W (Sum.inl i) := by simp [hW, thetaIncrement]
    rw [e]; exact (coeffsBoundedSubring hJ hrJ (n + 1)).add_mem (coeffsBounded_C _ (hA _ (apply_mem_adjoin_range θ i))) (hWg _)
  have hP : ∀ P : MvPolynomial (Fin q) k, CoeffsBounded O lam r (n + 1) (tay (aeval θ P)) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c => rw [aeval_C]; exact hk c
    | add a b ha hb => rw [map_add, map_add]; exact (coeffsBoundedSubring hJ hrJ (n + 1)).add_mem ha hb
    | mul_X a i ha => rw [map_mul, aeval_X, map_mul]; exact (coeffsBoundedSubring hJ hrJ (n + 1)).mul_mem ha (hθ i)
  intro f hf
  have hf' : f ∈ (aeval θ : MvPolynomial (Fin q) k →ₐ[k] K).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]; exact hf
  obtain ⟨P, rfl⟩ := hf'
  exact hP P

end

section
open Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes MvPolynomial
open Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.JacobianPowerCoefficients (coeffDeriv_C coeffDeriv_mul_X coeffDeriv_add)

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {q e : ℕ}
variable {s : Fin e → k} {δ : Fin e → Derivation ℤ k k} {θ : Fin q → K}

theorem derivation_algebraMap_eq_sum_pBasis (p : ℕ) [Fact p.Prime] [CharP k p] [CharP K p] (Dc : Derivation ℤ K K)
    (hs : ∀ m m', δ m (s m') = if m = m' then 1 else 0)
    (hspan : ∀ c : k, ∃ a : (Fin e → Fin p) → k, c = ∑ I, (∏ m, s m ^ (I m : ℕ)) * a I ^ p) (c : k) :
    Dc (algebraMap k K c) = ∑ m, algebraMap k K (δ m c) * Dc (algebraMap k K (s m)) := by
  let S : Subring k :=
    { carrier := {c | Dc (algebraMap k K c) = ∑ m, algebraMap k K (δ m c) * Dc (algebraMap k K (s m))}
      mul_mem' := by
        intro a b ha hb
        simp only [Set.mem_setOf_eq] at ha hb ⊢
        rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ha, hb]
        simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib,
          Finset.mul_sum, mul_assoc, add_comm]
      one_mem' := by simp
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_setOf_eq] at ha hb ⊢
        rw [map_add, map_add, ha, hb]; simp only [map_add, add_mul, Finset.sum_add_distrib]
      zero_mem' := by simp
      neg_mem' := by
        intro a ha
        simp only [Set.mem_setOf_eq] at ha ⊢
        rw [map_neg, map_neg, ha]; simp only [map_neg, neg_mul, Finset.sum_neg_distrib] }
  have hsS : ∀ m, s m ∈ S := by
    intro m
    show Dc _ = _
    simp [hs, Finset.sum_ite_eq']
  have hpS : ∀ a : k, a ^ p ∈ S := by
    intro a
    show Dc _ = _
    simp [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero]
  obtain ⟨a, ha⟩ := hspan c
  have hc : c ∈ S := by
    rw [ha]
    exact S.sum_mem fun I _ => S.mul_mem (S.prod_mem fun m _ => S.pow_mem (hsS m) _) (hpS (a I))
  exact hc

theorem derivation_aeval_eq_sum (p : ℕ) [Fact p.Prime] [CharP k p] [CharP K p] (Dc : Derivation ℤ K K)
    (hs : ∀ m m', δ m (s m') = if m = m' then 1 else 0)
    (hspan : ∀ c : k, ∃ a : (Fin e → Fin p) → k, c = ∑ I, (∏ m, s m ^ (I m : ℕ)) * a I ^ p)
    (h : MvPolynomial (Fin q) k) :
    Dc (aeval θ h) = ∑ i, aeval θ (pderiv i h) * Dc (θ i) +
      ∑ m, aeval θ (coeffDeriv (δ m) h) * Dc (algebraMap k K (s m)) := by
  induction h using MvPolynomial.induction_on with
  | C c =>
    simp only [aeval_C, MvPolynomial.pderiv_C, map_zero, zero_mul, Finset.sum_const_zero, zero_add, coeffDeriv_C]
    exact derivation_algebraMap_eq_sum_pBasis p Dc hs hspan c
  | add a b ha hb =>
    simp only [map_add, ha, hb, coeffDeriv_add, add_mul, Finset.sum_add_distrib]; ring
  | mul_X a i ha =>
    have e1 : ∑ i', aeval θ (pderiv i' (a * MvPolynomial.X i)) * Dc (θ i') =
        θ i * ∑ i', aeval θ (pderiv i' a) * Dc (θ i') + aeval θ a * Dc (θ i) := by
      simp only [aeval_pderiv_mul_X, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun x _ => by ring
    have e2 : ∑ m, aeval θ (coeffDeriv (δ m) (a * MvPolynomial.X i)) * Dc (algebraMap k K (s m)) =
        θ i * ∑ m, aeval θ (coeffDeriv (δ m) a) * Dc (algebraMap k K (s m)) := by
      simp only [coeffDeriv_mul_X, map_mul, aeval_X, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [e1, e2, map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ha]; ring

end

section
open Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes MvPolynomial

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {q e : ℕ}
variable {s : Fin e → k} {δ : Fin e → Derivation ℤ k k} {θ : Fin q → K}

theorem isPBasis_of_jacobianAt_det_ne_zero (p : ℕ) [Fact p.Prime] [CharP k p] {l D : ℕ} (g : Fin l → MvPolynomial (Fin q) k)
    (σv : Fin l ⊕ Fin D ≃ Fin q ⊕ Fin e) (hG : IsPBasisWithDualDerivations K s δ D)
    (hspan : ∀ c : k, ∃ a : (Fin e → Fin p) → k, c = ∑ I, (∏ m, s m ^ (I m : ℕ)) * a I ^ p)
    (hg : ∀ i, aeval θ (g i) = 0) (hchart : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart (Algebra.adjoin k (Set.range θ)))
    (hj0 : ((jacobianAt δ θ g).submatrix id (fun i => σv (Sum.inl i))).det ≠ 0) :
    Desingularization.LogResolution.ThickLocalUniformization.IsPBasis (ringExpChar K) (fun i => Sum.elim θ (fun m => algebraMap k K (s m)) (σv (Sum.inr i))) := by
  classical
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  haveI : ExpChar K p := ExpChar.prime (Fact.out)
  have hpd := hG.pdeg
  rw [ringExpChar.eq K p] at hpd ⊢
  obtain ⟨t, ht⟩ := hpd
  have ht' : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p t := ht
  set v : Fin q ⊕ Fin e → K := Sum.elim θ (fun m => algebraMap k K (s m)) with hv
  set τ : Fin D → K := fun i => v (σv (Sum.inr i)) with hτdef
  let d : Fin D → Derivation ℤ K K := fun j => Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.KaehlerDifferentialPBasis.dualDerivation ht' j
  have hdt : ∀ i j, d j (t i) = if i = j then 1 else 0 := fun i j => Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.KaehlerDifferentialPBasis.dualDerivation_apply_basis ht' i j
  have hdet : (Matrix.of fun i j => d j (τ i)).det ≠ 0 := by
    intro h0
    obtain ⟨c, hc0, hcv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    let Dc : Derivation ℤ K K := ∑ j, c j • d j
    have hDc : ∀ x, Dc x = ∑ j, c j * d j x := by
      intro x
      have := congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℤ) (A := K) (M := K)) (fun j => c j • d j)
        Finset.univ) x
      simp only [Derivation.coeFnAddMonoidHom_apply, Finset.sum_apply] at this
      rw [this]; exact Finset.sum_congr rfl fun j _ => by rw [Derivation.smul_apply, smul_eq_mul]
    have hDτ : ∀ t', Dc (τ t') = 0 := by
      intro t'
      rw [hDc]
      have := congrFun hcv t'
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
      rw [← this]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hrow : ∀ r, ∑ c', jacobianAt δ θ g r c' * Dc (v c') = 0 := by
      intro r
      have := derivation_aeval_eq_sum p Dc hG.deriv hspan (θ := θ) (g r)
      rw [hg r, map_zero] at this
      rw [this, Fintype.sum_sum_type]
      simp [jacobianAt, hv]
    let y : Fin l → K := fun i => Dc (v (σv (Sum.inl i)))
    have hMy : Matrix.mulVec ((jacobianAt δ θ g).submatrix id (fun i => σv (Sum.inl i))) y = 0 := by
      funext r
      have := hrow r
      rw [← Equiv.sum_comp σv, Fintype.sum_sum_type] at this
      have h2 : ∑ t', jacobianAt δ θ g r (σv (Sum.inr t')) * Dc (v (σv (Sum.inr t'))) = 0 :=
        Finset.sum_eq_zero fun t' _ => by rw [show Dc (v (σv (Sum.inr t'))) = 0 from hDτ t', mul_zero]
      rw [h2, add_zero] at this
      simpa only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id, Pi.zero_apply, y] using this
    have hy := Matrix.eq_zero_of_mulVec_eq_zero hj0 hMy
    have hDv : ∀ w, Dc (v w) = 0 := by
      intro w
      obtain ⟨x, rfl⟩ := σv.surjective w
      cases x with
      | inl i => exact congrFun hy i
      | inr t' => exact hDτ t'
    have hDA : ∀ h : MvPolynomial (Fin q) k, Dc (aeval θ h) = 0 := by
      intro h
      rw [derivation_aeval_eq_sum p Dc hG.deriv hspan h]
      have h1 : ∀ i, Dc (θ i) = 0 := fun i => hDv (Sum.inl i)
      have h2 : ∀ m, Dc (algebraMap k K (s m)) = 0 := fun m => hDv (Sum.inr m)
      simp [h1, h2]
    have hmem : ∀ a ∈ Algebra.adjoin k (Set.range θ), ∃ P : MvPolynomial (Fin q) k, aeval θ P = a := by
      intro a ha; rw [Algebra.adjoin_range_eq_range_aeval] at ha; exact ha
    have hDK : ∀ x : K, Dc x = 0 := by
      intro x
      obtain ⟨a, ha, b, hb, hb0, hx⟩ := hchart.2.1 x
      obtain ⟨Pa, hPa⟩ := hmem a ha
      obtain ⟨Pb, hPb⟩ := hmem b hb
      have e : x * b = a := by rw [hx, div_mul_cancel₀ _ hb0]
      have := congrArg Dc e
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, ← hPa, ← hPb, hDA, hDA, mul_zero, zero_add] at this
      exact (mul_eq_zero.1 this).resolve_left (hPb ▸ hb0)
    apply hc0
    funext i
    have := hDK (t i)
    rw [hDc] at this
    simpa [hdt] using this
  letI : Algebra (ZMod p) K := ZMod.algebra K p
  have hW : Desingularization.LogResolution.PBasisDerivation.IsPBasisPowUnique p τ :=
    Desingularization.LogResolution.PBasisDerivation.isPBasisPowUnique_of_isUnit_det (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.KaehlerDifferentialPBasis.isPBasisPowUnique_of_isPBasis (Equiv.refl _) t ht')
      (fun j => Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.KaehlerDifferentialPBasis.derivationZModOfInt (d j)) (fun i j => hdt i j) (isUnit_iff_ne_zero.2 hdet)
  exact Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.KaehlerDifferentialPBasis.isPBasis_of_isPBasisPowUnique (Equiv.refl _) τ hW

end

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.RatFuncTaylorDegreeBound

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes

open MvPowerSeries

variable (k : Type u) [Field k]

def TaylorCoeffBoundOfCharPrime : Prop := (ringExpChar k).Prime → ∀ (K L : Type u) [Field K] [Algebra k K] [Field L] [Algebra K L]
    (e q l D : ℕ) (s : Fin e → k)
    (δ : Fin e → Derivation ℤ k k) (θ : Fin q → K) (g : Fin l → MvPolynomial (Fin q) k)
    (σv : Fin l ⊕ Fin D ≃ Fin q ⊕ Fin e) (lam : L) (O : Subring L) (N : L →+* MvPowerSeries (Fin D) L),
  IsPBasisWithDualDerivations K s δ D → l + D = q + e → (∀ i, MvPolynomial.aeval θ (g i) = 0) →
  let v : Fin q ⊕ Fin e → K := Sum.elim θ (fun m => algebraMap k K (s m))
  let τ : Fin D → K := fun i => v (σv (Sum.inr i))
  let j : K := ((jacobianAt δ θ g).submatrix id (fun i => σv (Sum.inl i))).det
  j ≠ 0 →
  (∀ a ∈ Algebra.adjoin k (Set.range θ), algebraMap K L a ∈ O) → lam ∈ O → lam / algebraMap K L j ∈ O →
  (∀ C' : Fin l → Fin q ⊕ Fin e, Function.Injective C' →
    algebraMap K L ((jacobianAt δ θ g).submatrix id C').det / algebraMap K L j ∈ O) →
  (∀ f, constantCoeff (N f) = f) → (∀ i, N (algebraMap K L (τ i)) = C (algebraMap K L (τ i)) + C lam * X i) →
  N lam = C lam →
    ∀ f ∈ Algebra.adjoin k (Set.range θ), ∀ β : Fin D →₀ ℕ, β ≠ 0 →
      ∃ o ∈ O, coeff β (N (algebraMap K L f)) = lam * (lam / algebraMap K L j) ^ (β.degree - 1) * o

theorem charP_of_ringExpChar_prime (hp : (ringExpChar k).Prime) : CharP k (ringExpChar k) := by
  have hch : ringChar k = ringExpChar k := by
    rcases Nat.eq_zero_or_pos (ringChar k) with h | h
    · exfalso
      have : ringExpChar k = 1 := by unfold ringExpChar; rw [h]; rfl
      exact Nat.not_prime_one (this ▸ hp)
    · unfold ringExpChar; exact (max_eq_left h).symm
  exact hch ▸ ringChar.charP k

theorem taylorCoeffBoundOfCharPrime : TaylorCoeffBoundOfCharPrime k := by
  intro hp K L _ _ _ _ e q l D s δ θ g σv lam O N hG _hdim hg v τ j hj0 hA hl hr hmin h0 hτ _hlam f hf β hβ
  haveI : Fact (ringExpChar k).Prime := ⟨hp⟩
  haveI : CharP k (ringExpChar k) := charP_of_ringExpChar_prime k hp
  haveI : CharP L (ringExpChar k) :=
    charP_of_injective_ringHom ((algebraMap K L).comp (algebraMap k K)).injective (ringExpChar k)
  have hpk : ((ringExpChar k : ℕ) : k) = 0 := CharP.cast_eq_zero k _
  set J := algebraMap K L j with hJdef
  have hJ0 : J ≠ 0 := (map_ne_zero (algebraMap K L)).2 hj0
  have hjA : j ∈ Algebra.adjoin k (Set.range θ) :=
    (Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.JacobianPowerCoefficients.det_mem_and_adjugate_mem (Algebra.adjoin k (Set.range θ)).toSubring _
      (fun a b => RatFuncTaylorDegreeBound.jacobianAt_mem_adjoin δ θ g a _)).1
  have hJ : J ∈ O := hA j hjA
  have hrJ : lam / J * J = lam := div_mul_cancel₀ lam hJ0
  have hspan : ∀ c : k, ∃ a : (Fin e → Fin (ringExpChar k)) → k,
      c = ∑ I, (∏ m, s m ^ (I m : ℕ)) * a I ^ (ringExpChar k) := fun c => (hG.basis c).exists
  let tay : K →+* MvPowerSeries (Fin D) L := N.comp (algebraMap K L)
  have h0' : ∀ f, constantCoeff (tay f) = algebraMap K L f := fun f => h0 _
  have hall : ∀ n, ∀ f ∈ Algebra.adjoin k (Set.range θ), RatFuncTaylorDegreeBound.CoeffsBounded O lam (lam / J) n (tay f) := by
    intro n
    induction n with
    | zero =>
      intro f hf
      refine ⟨by rw [h0']; exact hA f hf, fun β hβ0 hβ => ?_⟩
      exact absurd ((Finsupp.degree_eq_zero_iff β).1 (by omega)) hβ0
    | succ n ih =>
      exact RatFuncTaylorDegreeBound.coeffsBounded_succ_of_mem_adjoin (ringExpChar k) hpk g σv hJ hrJ hl hJ0 hA hG.deriv hspan hg h0' (fun t => hτ t) rfl
        hmin ih
  exact (hall β.degree f hf).2 β hβ le_rfl

theorem pBasisAndCoeffBoundOfMinorNeZero : PBasisAndCoeffBoundOfMinorNeZero k := by
  intro hp K L _ _ _ _ e q l D s δ θ g σv lam O N hG hdim hg hchart v τ j hj0 hA hl hr hmin h0 hτ hlam
  refine ⟨?_, taylorCoeffBoundOfCharPrime k hp K L e q l D s δ θ g σv lam O N hG hdim hg hj0 hA hl hr hmin h0 hτ hlam⟩
  haveI : Fact (ringExpChar k).Prime := ⟨hp⟩
  haveI : CharP k (ringExpChar k) := charP_of_ringExpChar_prime k hp
  exact RatFuncTaylorDegreeBound.isPBasis_of_jacobianAt_det_ne_zero (ringExpChar k) g σv hG (fun c => (hG.basis c).exists) hg hchart hj0

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes
