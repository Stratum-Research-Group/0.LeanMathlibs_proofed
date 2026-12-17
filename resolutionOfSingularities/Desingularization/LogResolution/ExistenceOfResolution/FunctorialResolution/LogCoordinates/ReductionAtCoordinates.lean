import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.DualDerivations
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.UnramifiedRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.ZMod
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.ReductionAtCoordinates
open MvPolynomial

universe u w

section

variable {n n' : ℕ} {S S' : Type w} [CommRing S] [CommRing S']

section

variable (p : ℕ) [hp : Fact p.Prime] (l : Fin n')

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.evalCoordinateZero : MvPolynomial (Fin n') ℤ →+* MvPolynomial (Fin n') ℤ :=
  eval₂Hom C (fun k => if k = l then 0 else X k)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.reduceAtCoordinate : MvPolynomial (Fin n') ℤ →+* MvPolynomial (Fin n') (ZMod p) :=
  eval₂Hom (Int.castRingHom _) (fun k => if k = l then 0 else X k)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.sub_evalCoordinateZero_mem_span (f : MvPolynomial (Fin n') ℤ) : f - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.evalCoordinateZero l f ∈ Ideal.span {(X l : MvPolynomial (Fin n') ℤ)} := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.evalCoordinateZero]
  | add f g hf hg =>
    have : f + g - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.evalCoordinateZero l (f + g) = (f - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.evalCoordinateZero l f) + (g - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.evalCoordinateZero l g) := by rw [map_add]; ring
    rw [this]; exact Ideal.add_mem _ hf hg
  | mul_X f k hf =>
    have : f * X k - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.evalCoordinateZero l (f * X k) = (f - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.evalCoordinateZero l f) * X k + _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.evalCoordinateZero l f * (X k - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.evalCoordinateZero l (X k)) := by
      rw [map_mul]; ring
    rw [this]
    refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hf) (Ideal.mul_mem_left _ _ ?_)
    by_cases hk : k = l
    · subst hk; simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.evalCoordinateZero, Ideal.mem_span_singleton_self]
    · simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.evalCoordinateZero, hk]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.reduceAtCoordinate_eq : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.reduceAtCoordinate p l = (MvPolynomial.map (Int.castRingHom (ZMod p))).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.evalCoordinateZero l) := by
  apply MvPolynomial.ringHom_ext
  · intro a; simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.reduceAtCoordinate, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.evalCoordinateZero]
  · intro k; by_cases hk : k = l <;> simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.reduceAtCoordinate, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.evalCoordinateZero, hk]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.ker_reduceAtCoordinate_le_comap (τ : MvPolynomial (Fin n') ℤ →+* S') (q : Ideal S') (hpq : ((p : ℕ) : S') ∈ q)
    (hlq : τ (X l) ∈ q) : RingHom.ker (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.reduceAtCoordinate p l) ≤ q.comap τ := by
  intro f hf
  have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.evalCoordinateZero l f ∈ RingHom.ker (MvPolynomial.map (Int.castRingHom (ZMod p)) : MvPolynomial (Fin n') ℤ →+* _) := by
    rw [RingHom.mem_ker, ← RingHom.comp_apply, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.reduceAtCoordinate_eq]; exact hf
  rw [MvPolynomial.ker_map, ZMod.ker_intCastRingHom, Ideal.map_span, Set.image_singleton] at h1
  have h2 : Ideal.span {(C (p : ℤ) : MvPolynomial (Fin n') ℤ)} ≤ q.comap τ := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
    simpa using hpq
  have h3 : Ideal.span {(X l : MvPolynomial (Fin n') ℤ)} ≤ q.comap τ := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]; exact hlq
  have : f = (f - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.evalCoordinateZero l f) + _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.evalCoordinateZero l f := by ring
  rw [this]
  exact Ideal.add_mem _ (h3 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.sub_evalCoordinateZero_mem_span l f)) (h2 h1)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.reduceAtCoordinate_X_eq_zero_iff (k : Fin n') : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.reduceAtCoordinate p l (X k) = 0 ↔ k = l := by
  by_cases hk : k = l
  · simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.reduceAtCoordinate, hk]
  · simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.reduceAtCoordinate, hk, X_ne_zero]

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.exists_exponent_ne_zero_of_mem_prime (p : ℕ) [Fact p.Prime] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S') (Φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C') (q : Ideal S')
    [hq : q.IsPrime] (hpq : ((p : ℕ) : S') ∈ q) (l : Fin n') (hl : l ∈ C'.xs) (hlq : C'.coord l ∈ q) :
    ∃ i ∈ C.xs, Φ.a i l ≠ 0 := by
  classical
  letI := C'.τ.toAlgebra
  haveI : Algebra.FormallyEtale (MvPolynomial (Fin n') ℤ) S' := C'.etale
  haveI : Algebra.EssFiniteType (MvPolynomial (Fin n') ℤ) S' := C'.eft
  haveI : Module.Flat (MvPolynomial (Fin n') ℤ) S' := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.flat_of_formallySmooth_of_essFiniteType _ _
  haveI : (RingHom.ker (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.reduceAtCoordinate p l)).IsPrime := RingHom.ker_isPrime _
  haveI : (q.comap C'.τ).IsPrime := Ideal.comap_isPrime _ _
  haveI : q.LiesOver (q.comap C'.τ) := ⟨rfl⟩
  obtain ⟨q0, -, hq0p, hq0o⟩ := Ideal.exists_ideal_le_liesOver_of_le q (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.ker_reduceAtCoordinate_le_comap p l C'.τ q hpq hlq)
  have hmem : ∀ k, C'.coord k ∈ q0 ↔ k = l := by
    intro k
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.reduceAtCoordinate_X_eq_zero_iff p l k, ← RingHom.mem_ker, hq0o.over, Ideal.under, Ideal.mem_comap]
    rfl
  by_contra hne
  push_neg at hne
  have hL : Φ.Φ (∏ i, C.coord i ^ C.α i) ∉ q0 := by
    rw [map_prod]
    intro hm
    obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hq0p)).1 hm
    rw [map_pow] at hi
    by_cases hix : i ∈ C.xs
    · have h1 := hq0p.mem_of_pow_mem _ hi
      rw [Φ.hx i hix] at h1
      rcases hq0p.mem_or_mem h1 with h2 | h2
      · obtain ⟨k, -, hk⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hq0p)).1 h2
        by_cases ha : Φ.a i k = 0
        · rw [ha, pow_zero] at hk
          exact hq0p.ne_top ((Ideal.eq_top_iff_one _).2 hk)
        · have hk' := (hmem k).1 (hq0p.mem_of_pow_mem _ hk)
          subst hk'
          exact ha (hne i hix)
      · exact hq0p.ne_top (Ideal.eq_top_of_isUnit_mem _ h2 (Φ.u_unit i))
    · rw [C.α_zero i hix, pow_zero] at hi
      exact hq0p.ne_top ((Ideal.eq_top_iff_one _).2 hi)
  apply hL
  rw [Φ.hπ]
  apply Ideal.mul_mem_right
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun k => C'.coord k ^ C'.α k) (Finset.mem_univ l)
  rw [hc]
  apply Ideal.mul_mem_right
  exact Ideal.pow_mem_of_mem _ ((hmem l).2 rfl) _ (C'.α_pos l hl)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.derivation_eq_zero_of_mul_dvd {K : Type*} [Field K] (r : S' →+* K) (E : S' → K)
    (hmul : ∀ x y, E (x * y) = r x * E y + r y * E x) (x y s : S') (hx : r x = 0) (hy : r y = 0)
    (hd : x * y ∣ s) : E s = 0 := by
  obtain ⟨z, rfl⟩ := hd
  rw [hmul, hmul, map_mul]
  simp [hx, hy]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.exponent_eq_one_of_derivation (p : ℕ) (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S') (Φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C') {K : Type*} [Field K]
    (r : S' →+* K) (E : S' → K) (hmul : ∀ x y, E (x * y) = r x * E y + r y * E x) (i : Fin n) (hi : i ∈ C.xs)
    (hE : E (Φ.Φ (C.coord i)) = 1) (l : Fin n') (hl : r (C'.coord l) = 0) (hal : Φ.a i l ≠ 0) :
    Φ.a i l = 1 ∧ ∀ l', l' ≠ l → r (C'.coord l') = 0 → Φ.a i l' = 0 := by
  classical
  have key : ∀ x y, r x = 0 → r y = 0 → x * y ∣ ∏ k, C'.coord k ^ Φ.a i k → False := by
    intro x y hx hy hd
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.derivation_eq_zero_of_mul_dvd r E hmul x y _ hx hy (dvd_mul_of_dvd_left hd (Φ.u i))
    rw [← Φ.hx i hi, hE] at this
    exact one_ne_zero this
  constructor
  · by_contra h2
    have h2' : 2 ≤ Φ.a i l := by omega
    apply key _ _ hl hl
    rw [← pow_two]
    exact (pow_dvd_pow _ h2').trans (Finset.dvd_prod_of_mem (fun k => C'.coord k ^ Φ.a i k) (Finset.mem_univ l))
  · intro l' hne hl'
    by_contra h3
    apply key _ _ hl hl'
    have : ∏ k ∈ {l, l'}, C'.coord k ^ Φ.a i k ∣ ∏ k, C'.coord k ^ Φ.a i k :=
      Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
    rw [Finset.prod_pair hne.symm] at this
    exact (mul_dvd_mul (dvd_pow_self _ hal) (dvd_pow_self _ h3)).trans this

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.ReductionAtCoordinates
