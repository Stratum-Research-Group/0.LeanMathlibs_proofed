import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.AdditivityFromReduction
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.SeminormAtPrime
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.FieldTheory.IsPerfectClosure
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions NNReal IsDiscreteValuationRing

universe u w

namespace PerfectionSeminormExtension

variable (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (N : ℕ)

noncomputable abbrev mapToPerfectClosure : MvPolynomial (Fin N) κ →+* MvPolynomial (Fin N) (PerfectClosure κ p) :=
  MvPolynomial.map (PerfectClosure.of κ p)

variable {p κ N}

lemma mapToPerfectClosure_injective : Function.Injective (mapToPerfectClosure p κ N) :=
  MvPolynomial.map_injective _ (PerfectClosure.of κ p).injective

lemma exists_mapToPerfectClosure_eq_pow (g : MvPolynomial (Fin N) (PerfectClosure κ p)) :
    ∃ (n : ℕ) (h : MvPolynomial (Fin N) κ), mapToPerfectClosure p κ N h = g ^ p ^ n := by
  induction g using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨n, y, hy⟩ := IsPRadical.pow_mem (PerfectClosure.of κ p) p a
    exact ⟨n, MvPolynomial.C y, by rw [MvPolynomial.map_C, hy, map_pow]⟩
  | add g₁ g₂ h₁ h₂ =>
    obtain ⟨n₁, a₁, e₁⟩ := h₁
    obtain ⟨n₂, a₂, e₂⟩ := h₂
    refine ⟨n₁ + n₂, a₁ ^ p ^ n₂ + a₂ ^ p ^ n₁, ?_⟩
    have k₁ : (g₁ ^ p ^ n₁) ^ p ^ n₂ = g₁ ^ p ^ (n₁ + n₂) := by rw [← pow_mul, ← pow_add]
    have k₂ : (g₂ ^ p ^ n₂) ^ p ^ n₁ = g₂ ^ p ^ (n₁ + n₂) := by rw [← pow_mul, ← pow_add, add_comm n₂]
    rw [map_add, map_pow, map_pow, e₁, e₂, k₁, k₂, add_pow_char_pow]
  | mul_X g i hg =>
    obtain ⟨n, a, e⟩ := hg
    exact ⟨n, a * MvPolynomial.X i ^ p ^ n, by rw [map_mul, map_pow, e, MvPolynomial.map_X, mul_pow]⟩

lemma prime_pow_ne_zero (n : ℕ) : p ^ n ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero

noncomputable def extendToPerfection (w : MvPolynomial (Fin N) κ → ℝ≥0) (g : MvPolynomial (Fin N) (PerfectClosure κ p)) : ℝ≥0 :=
  w (Classical.choose (Classical.choose_spec (exists_mapToPerfectClosure_eq_pow g))) ^ (((p ^ Classical.choose (exists_mapToPerfectClosure_eq_pow g) : ℕ) : ℝ)⁻¹)

lemma map_pow_of_isMulUltrametricSeminorm {R : Type*} [CommRing R] {w : R → ℝ≥0} (hw : IsMulUltrametricSeminorm w) (x : R) (k : ℕ) : w (x ^ k) = w x ^ k := by
  induction k with
  | zero => simp [hw.2.1]
  | succ k ih => rw [pow_succ, hw.2.2.1, ih, pow_succ]

lemma extendToPerfection_pow_eq {w : MvPolynomial (Fin N) κ → ℝ≥0} (hw : IsMulUltrametricSeminorm w) {g : MvPolynomial (Fin N) (PerfectClosure κ p)}
    {n : ℕ} {h : MvPolynomial (Fin N) κ} (e : mapToPerfectClosure p κ N h = g ^ p ^ n) : extendToPerfection w g ^ p ^ n = w h := by
  set n₀ := Classical.choose (exists_mapToPerfectClosure_eq_pow g) with hn₀
  set h₀ := Classical.choose (Classical.choose_spec (exists_mapToPerfectClosure_eq_pow g)) with hh₀
  have e₀ : mapToPerfectClosure p κ N h₀ = g ^ p ^ n₀ := Classical.choose_spec (Classical.choose_spec (exists_mapToPerfectClosure_eq_pow g))
  have r₀ : extendToPerfection w g ^ p ^ n₀ = w h₀ := by
    have := NNReal.rpow_inv_natCast_pow (w h₀) (prime_pow_ne_zero (p := p) n₀)
    simpa [extendToPerfection, ← hn₀, ← hh₀] using this
  have hh : h₀ ^ p ^ n = h ^ p ^ n₀ := by
    apply mapToPerfectClosure_injective
    rw [map_pow, map_pow, e₀, e, ← pow_mul, ← pow_mul, mul_comm]
  have hv : w h₀ ^ p ^ n = w h ^ p ^ n₀ := by rw [← map_pow_of_isMulUltrametricSeminorm hw, ← map_pow_of_isMulUltrametricSeminorm hw, hh]
  refine (pow_left_inj₀ zero_le zero_le (prime_pow_ne_zero (p := p) n₀)).1 ?_
  rw [← hv, ← r₀, ← pow_mul, ← pow_mul, mul_comm]

lemma isMulUltrametricSeminorm_extendToPerfection {w : MvPolynomial (Fin N) κ → ℝ≥0} (hw : IsMulUltrametricSeminorm w) : IsMulUltrametricSeminorm (extendToPerfection (p := p) w) := by
  refine ⟨?_, ?_, fun x y => ?_, fun x y => ?_⟩
  · have := extendToPerfection_pow_eq hw (g := 0) (n := 0) (h := 0) (by simp)
    rwa [pow_zero, pow_one, hw.1] at this
  · have := extendToPerfection_pow_eq hw (g := 1) (n := 0) (h := 1) (by simp)
    rwa [pow_zero, pow_one, hw.2.1] at this
  · obtain ⟨n₁, a₁, e₁⟩ := exists_mapToPerfectClosure_eq_pow x
    obtain ⟨n₂, a₂, e₂⟩ := exists_mapToPerfectClosure_eq_pow y
    have e : mapToPerfectClosure p κ N (a₁ ^ p ^ n₂ * a₂ ^ p ^ n₁) = (x * y) ^ p ^ (n₁ + n₂) := by
      rw [map_mul, map_pow, map_pow, e₁, e₂, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, add_comm n₂, mul_pow]
    refine (pow_left_inj₀ zero_le zero_le (prime_pow_ne_zero (p := p) (n₁ + n₂))).1 ?_
    rw [extendToPerfection_pow_eq hw e, hw.2.2.1, map_pow_of_isMulUltrametricSeminorm hw, map_pow_of_isMulUltrametricSeminorm hw, ← extendToPerfection_pow_eq hw e₁, ← extendToPerfection_pow_eq hw e₂, ← pow_mul, ← pow_mul,
      ← pow_add, ← pow_add, add_comm n₂, mul_pow]
  · obtain ⟨n₁, a₁, e₁⟩ := exists_mapToPerfectClosure_eq_pow x
    obtain ⟨n₂, a₂, e₂⟩ := exists_mapToPerfectClosure_eq_pow y
    have e : mapToPerfectClosure p κ N (a₁ ^ p ^ n₂ + a₂ ^ p ^ n₁) = (x + y) ^ p ^ (n₁ + n₂) := by
      have k₁ : (x ^ p ^ n₁) ^ p ^ n₂ = x ^ p ^ (n₁ + n₂) := by rw [← pow_mul, ← pow_add]
      have k₂ : (y ^ p ^ n₂) ^ p ^ n₁ = y ^ p ^ (n₁ + n₂) := by rw [← pow_mul, ← pow_add, add_comm n₂]
      rw [map_add, map_pow, map_pow, e₁, e₂, k₁, k₂, add_pow_char_pow]
    have k₁ : w (a₁ ^ p ^ n₂) = extendToPerfection (p := p) w x ^ p ^ (n₁ + n₂) := by
      rw [map_pow_of_isMulUltrametricSeminorm hw, ← extendToPerfection_pow_eq hw e₁, ← pow_mul, ← pow_add]
    have k₂ : w (a₂ ^ p ^ n₁) = extendToPerfection (p := p) w y ^ p ^ (n₁ + n₂) := by
      rw [map_pow_of_isMulUltrametricSeminorm hw, ← extendToPerfection_pow_eq hw e₂, ← pow_mul, ← pow_add, add_comm n₂]
    refine (pow_le_pow_iff_left₀ zero_le zero_le (prime_pow_ne_zero (p := p) (n₁ + n₂))).1 ?_
    rw [extendToPerfection_pow_eq hw e]
    refine le_trans (hw.2.2.2 _ _) (max_le ?_ ?_)
    · rw [k₁]; exact pow_le_pow_left₀ zero_le (le_max_left _ _) _
    · rw [k₂]; exact pow_le_pow_left₀ zero_le (le_max_right _ _) _

lemma extendToPerfection_le_one {w : MvPolynomial (Fin N) κ → ℝ≥0} (hw : IsMulUltrametricSeminorm w) (hw1 : ∀ g, w g ≤ 1)
    (g : MvPolynomial (Fin N) (PerfectClosure κ p)) : extendToPerfection (p := p) w g ≤ 1 := by
  obtain ⟨n, a, e⟩ := exists_mapToPerfectClosure_eq_pow g
  exact (pow_le_one_iff_of_nonneg zero_le (prime_pow_ne_zero (p := p) n)).1 (by rw [extendToPerfection_pow_eq hw e]; exact hw1 a)

lemma extendToPerfection_mapToPerfectClosure {w : MvPolynomial (Fin N) κ → ℝ≥0} (hw : IsMulUltrametricSeminorm w) (h : MvPolynomial (Fin N) κ) :
    extendToPerfection (p := p) w (mapToPerfectClosure p κ N h) = w h := by
  simpa using extendToPerfection_pow_eq hw (g := mapToPerfectClosure p κ N h) (n := 0) (h := h) (by simp)

theorem exists_ringHom_seminorm_eq_of_le_one {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {V : PerfectCompleteValuation p O}
    (hF : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks V κ) (N : ℕ) (w : MvPolynomial (Fin N) κ → ℝ≥0) (hw : IsMulUltrametricSeminorm w) (hw1 : ∀ g, w g ≤ 1) :
    ∃ φ : MvPolynomial (Fin N) κ →+* O, ∀ g, w g = V.v (φ g) := by
  obtain ⟨f, hf⟩ := hF N (extendToPerfection (p := p) w) (isMulUltrametricSeminorm_extendToPerfection hw) (extendToPerfection_le_one hw hw1)
  exact ⟨f.comp (mapToPerfectClosure p κ N), fun g => by rw [RingHom.comp_apply, ← hf, extendToPerfection_mapToPerfectClosure hw]⟩

end PerfectionSeminormExtension

theorem existsPointOfDvrLocalization {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.ExistsPointOfDvrLocalization.{u, w} V κ := by
  classical
  intro hF C _ _ _ _ q _ hdvr f hfq hfnz
  let σ := Algebra.EssFiniteType.finset κ C
  let N := σ.card
  let x : Fin N → C := fun i => (σ.equivFin.symm i : C)
  let ψ := MvPolynomial.aeval (R := κ) x
  let A := Algebra.EssFiniteType.subalgebra κ C
  have hx : Set.range x = (σ : Set C) := by
    ext c; constructor
    · rintro ⟨i, rfl⟩; exact (σ.equivFin.symm i).2
    · intro hc; exact ⟨σ.equivFin ⟨c, hc⟩, by simp [x]⟩
  have hrange : ∀ a ∈ A, ∃ P, ψ P = a := by
    intro a ha
    have : a ∈ (MvPolynomial.aeval (R := κ) x).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval, hx]; exact ha
    exact this
  let w : MvPolynomial (Fin N) κ → ℝ≥0 := fun P => SeminormAtPrime.seminormAtPrime q (ψ P)
  have hsemi : IsMulUltrametricSeminorm w := by
    refine ⟨by simp [w, SeminormAtPrime.seminormAtPrime_zero], by simp [w, SeminormAtPrime.seminormAtPrime_one],
      fun a b => by simp [w, SeminormAtPrime.seminormAtPrime_mul], fun a b => by simpa [w] using SeminormAtPrime.seminormAtPrime_add_le q _ _⟩
  obtain ⟨φ₀, hτ⟩ := PerfectionSeminormExtension.exists_ringHom_seminorm_eq_of_le_one hF N w hsemi fun P => SeminormAtPrime.seminormAtPrime_le_one q _
  have hφ₀ : ∀ P, V.v (φ₀ P) = SeminormAtPrime.seminormAtPrime q (ψ P) := fun P => (hτ P).symm
  have hker : ∀ P Q, ψ P = ψ Q → φ₀ P = φ₀ Q := by
    intro P Q h
    have h0 : V.v (φ₀ (P - Q)) = 0 := by
      rw [hφ₀, map_sub, h, sub_self, SeminormAtPrime.seminormAtPrime_zero]
    have := V.eq_zero _ h0
    rwa [map_sub, sub_eq_zero] at this
  let pre : A → MvPolynomial (Fin N) κ := fun a => Classical.choose (hrange a.1 a.2)
  have hpre : ∀ a : A, ψ (pre a) = a.1 := fun a => Classical.choose_spec (hrange a.1 a.2)
  have hkey : ∀ (a : A) P, ψ P = a.1 → φ₀ (pre a) = φ₀ P := fun a P h => hker _ _ ((hpre a).trans h.symm)
  let α : A →+* O :=
    { toFun := fun a => φ₀ (pre a)
      map_one' := by rw [hkey 1 1 (by simp), map_one]
      map_mul' := fun a b => by
        rw [hkey (a * b) (pre a * pre b) (by simp [hpre]), map_mul]
      map_zero' := by rw [hkey 0 0 (by simp), map_zero]
      map_add' := fun a b => by
        rw [hkey (a + b) (pre a + pre b) (by simp [hpre]), map_add] }
  have hα : ∀ a : A, V.v (α a) = SeminormAtPrime.seminormAtPrime q a.1 := fun a => by
    show V.v (φ₀ (pre a)) = _
    rw [hφ₀, hpre]
  have hunit : ∀ m : Algebra.EssFiniteType.submonoid κ C, IsUnit (α m) := by
    intro m
    have hm : IsUnit ((m : A) : C) := m.2
    have h1 : V.v (α m) = 1 := by rw [hα, SeminormAtPrime.seminormAtPrime_of_isUnit q hm]
    exact isUnit_of_dvd_one (V.dvd_of_le 1 (α m) (by rw [h1, map_one]))
  let φ : C →+* O := IsLocalization.lift (M := Algebra.EssFiniteType.submonoid κ C) (S := C) hunit
  have hφ : ∀ c, V.v (φ c) = SeminormAtPrime.seminormAtPrime q c := by
    intro c
    obtain ⟨⟨a, m⟩, h⟩ := IsLocalization.surj (Algebra.EssFiniteType.submonoid κ C) c
    have hm : IsUnit ((m : A) : C) := m.2
    have h2 := congrArg φ h
    rw [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at h2
    have h3 := congrArg V.v h2
    rw [map_mul, hα, hα, SeminormAtPrime.seminormAtPrime_of_isUnit q hm, mul_one] at h3
    rw [h3]
    have h4 : ((a : A) : C) = c * ((m : A) : C) := h.symm
    rw [h4, SeminormAtPrime.seminormAtPrime_mul, SeminormAtPrime.seminormAtPrime_of_isUnit q hm, mul_one]
  have hf0 : f ≠ 0 := nonZeroDivisors.ne_zero hfnz
  refine ⟨φ, fun h => ?_, ?_, fun d => ?_⟩
  · have := hφ f
    rw [h, map_zero, eq_comm, SeminormAtPrime.seminormAtPrime_eq_zero_iff] at this
    exact hf0 this
  · rw [hφ]; exact SeminormAtPrime.seminormAtPrime_lt_one_of_mem q hfq
  · rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton, ← SeminormAtPrime.seminormAtPrime_le_iff_dvd, ← hφ, ← hφ]
    constructor
    · exact fun h => V.dvd_of_le _ _ h
    · rintro ⟨y, hy⟩
      rw [hy, map_mul]
      exact mul_le_of_le_one_right zero_le (V.le_one y)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
