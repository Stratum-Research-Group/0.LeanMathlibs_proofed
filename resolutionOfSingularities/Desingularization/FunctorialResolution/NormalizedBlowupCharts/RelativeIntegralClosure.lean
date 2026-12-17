import Mathlib
universe u

namespace Desingularization.FunctorialResolution.NormalizedBlowupCharts

open Polynomial

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

lemma isIntegral_of_ringHom_compatible {S₁ S₂ : Type*} [CommRing S₁] [CommRing S₂] [Algebra S₁ K] [Algebra S₂ K]
    (φ : S₁ →+* S₂) (hφ : ∀ s, algebraMap S₂ K (φ s) = algebraMap S₁ K s) {x : K} (hx : IsIntegral S₁ x) :
    IsIntegral S₂ x := by
  obtain ⟨p, hpm, hpx⟩ := hx
  refine ⟨p.map φ, hpm.map φ, ?_⟩
  have hcomp : (algebraMap S₂ K).comp φ = algebraMap S₁ K := RingHom.ext hφ
  rw [eval₂_map, hcomp]
  exact hpx

def inclusionOfSubset {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] [Algebra R₁ K] [Algebra R₂ K] (E : Subalgebra R₁ K)
    (F : Subalgebra R₂ K) (h : (E : Set K) ⊆ F) : E →+* F where
  toFun s := ⟨s.1, h s.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma isIntegral_of_subset {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] [Algebra R₁ K] [Algebra R₂ K]
    {E : Subalgebra R₁ K} {F : Subalgebra R₂ K} (h : (E : Set K) ⊆ F) {x : K} (hx : IsIntegral E x) :
    IsIntegral F x := by
  exact isIntegral_of_ringHom_compatible (inclusionOfSubset E F h) (fun _ => rfl) hx

abbrev relIntegralClosure (D : Subalgebra A K) : Subalgebra A K := (integralClosure D K).restrictScalars A

lemma mem_relIntegralClosure {D : Subalgebra A K} {x : K} : x ∈ relIntegralClosure D ↔ IsIntegral D x := by
  exact Iff.rfl

lemma le_relIntegralClosure (D : Subalgebra A K) : D ≤ relIntegralClosure D := by
  intro x hx
  exact mem_relIntegralClosure.2 (isIntegral_algebraMap (x := (⟨x, hx⟩ : D)))

lemma mem_relIntegralClosure_of_isIntegral {D : Subalgebra A K} {R' : Type*} [CommRing R'] [Algebra R' K] {E : Subalgebra R' K}
    (hE : (E : Set K) ⊆ relIntegralClosure D) {x : K} (hx : IsIntegral E x) : x ∈ relIntegralClosure D := by
  rw [mem_relIntegralClosure]
  have h' : IsIntegral (integralClosure D K) x := isIntegral_of_subset (F := integralClosure D K) hE hx
  let C := integralClosure D K
  letI aRC : Algebra D C := C.algebra
  letI aCG : Algebra C K := C.toAlgebra
  letI aRG : Algebra D K := D.toAlgebra
  letI : @IsScalarTower D C K aRC.toSMul aCG.toSMul aRG.toSMul :=
    @IsScalarTower.of_algebraMap_eq D C K D.toCommSemiring C.toCommSemiring inferInstance
      aRC aCG aRG (fun _ => rfl)
  exact isIntegral_trans (A := C) x h'

def awaySubalgebra (R₀ : Subalgebra A K) {d : K} (hd : d ∈ R₀) : Subalgebra A K where
  carrier := {y | ∃ n : ℕ, d ^ n * y ∈ R₀}
  mul_mem' := by
    rintro y y' ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    have := R₀.mul_mem hn hm
    convert this using 1
    ring
  one_mem' := ⟨0, by simpa using R₀.one_mem⟩
  add_mem' := by
    rintro y y' ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    have := R₀.add_mem (R₀.mul_mem (R₀.pow_mem hd m) hn) (R₀.mul_mem (R₀.pow_mem hd n) hm)
    convert this using 1
    ring
  zero_mem' := ⟨0, by simpa using R₀.zero_mem⟩
  algebraMap_mem' r := ⟨0, by simpa using R₀.algebraMap_mem r⟩

lemma mem_awaySubalgebra {R₀ : Subalgebra A K} {d : K} (hd : d ∈ R₀) {y : K} :
    y ∈ awaySubalgebra R₀ hd ↔ ∃ n : ℕ, d ^ n * y ∈ R₀ := by
  exact Iff.rfl

lemma le_awaySubalgebra (R₀ : Subalgebra A K) {d : K} (hd : d ∈ R₀) : R₀ ≤ awaySubalgebra R₀ hd := by
  intro y hy
  exact (mem_awaySubalgebra hd).2 ⟨0, by simpa using hy⟩

lemma awaySubalgebra_le_of_mul (R₀ : Subalgebra A K) {d d' : K} (hd : d ∈ R₀) (hd' : d' ∈ R₀) :
    awaySubalgebra R₀ hd ≤ awaySubalgebra R₀ (R₀.mul_mem hd hd') := by
  intro y hy
  obtain ⟨n, hn⟩ := (mem_awaySubalgebra hd).1 hy
  refine (mem_awaySubalgebra _).2 ⟨n, ?_⟩
  have h := R₀.mul_mem (R₀.pow_mem hd' n) hn
  convert h using 1
  ring

lemma exists_pow_mul_isIntegral (R₀ E : Subalgebra A K) {u : K} (hu : u ∈ R₀)
    (hE : ∀ y ∈ E, ∃ n : ℕ, u ^ n * y ∈ R₀) {x : K} (hx : IsIntegral E x) :
    ∃ N : ℕ, IsIntegral R₀ (u ^ N * x) := by
  obtain ⟨p, hpm, hpx⟩ := hx
  set P : K[X] := p.map (algebraMap E K) with hP
  have hPm : P.Monic := hpm.map _
  have hPx : P.eval x = 0 := by rw [hP, eval_map]; exact hpx
  have hc : ∀ i, ∃ n : ℕ, u ^ n * P.coeff i ∈ R₀ := fun i => by
    rw [hP, coeff_map]; exact hE _ (p.coeff i).2
  choose f hf using hc
  refine ⟨∑ i ∈ Finset.range (P.natDegree + 1), f i, ?_⟩
  set n := ∑ i ∈ Finset.range (P.natDegree + 1), f i with hn
  have hcoef : ∀ i, u ^ n * P.coeff i ∈ R₀ := by
    intro i
    by_cases hi : i ≤ P.natDegree
    · have hle : f i ≤ n := Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
      have h := R₀.mul_mem (R₀.pow_mem hu (n - f i)) (hf i)
      convert h using 1
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hi), mul_zero]
      exact R₀.zero_mem
  have hQ : ∀ i, (P.scaleRoots (u ^ n)).coeff i ∈ Set.range (algebraMap R₀ K) := by
    intro i
    rw [coeff_scaleRoots]
    have hmem : P.coeff i * (u ^ n) ^ (P.natDegree - i) ∈ R₀ := by
      rcases lt_trichotomy i P.natDegree with h | h | h
      · obtain ⟨k, hk⟩ : ∃ k, P.natDegree - i = k + 1 := ⟨P.natDegree - i - 1, by omega⟩
        rw [hk, pow_succ]
        have h' := R₀.mul_mem (hcoef i) (R₀.pow_mem (R₀.pow_mem hu n) k)
        convert h' using 1
        ring
      · subst h
        rw [Nat.sub_self, pow_zero, mul_one, coeff_natDegree, hPm.leadingCoeff]
        exact R₀.one_mem
      · rw [coeff_eq_zero_of_natDegree_lt h, zero_mul]
        exact R₀.zero_mem
    exact ⟨⟨_, hmem⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_natDegree_eq_and_monic ((lifts_iff_coeff_lifts _).2 hQ)
    ((monic_scaleRoots_iff _).2 hPm)
  refine ⟨q, hqm, ?_⟩
  rw [eval₂_eq_eval_map, hq, scaleRoots_eval_mul, hPx, mul_zero]

lemma relIntegralClosure_le_awaySubalgebra (R₀ D : Subalgebra A K) {d : K} (hd : d ∈ R₀)
    (hR₀ : ∀ x : K, IsIntegral R₀ x → x ∈ R₀) (hD : D ≤ awaySubalgebra R₀ hd) : relIntegralClosure D ≤ awaySubalgebra R₀ hd := by
  intro x hx
  obtain ⟨N, hN⟩ := exists_pow_mul_isIntegral R₀ D hd
    (fun y hy => (mem_awaySubalgebra hd).1 (hD hy)) (mem_relIntegralClosure.1 hx)
  exact (mem_awaySubalgebra hd).2 ⟨N, hR₀ _ hN⟩

lemma pow_mul_ratio_mem (R₀ : Subalgebra A K) {d z y q : K} (hd : d ∈ R₀) (hzq : z * q = y) (a b : ℕ)
    (hz : d ^ a * z ∈ R₀) (hy : d ^ b * y ∈ R₀) : (d * (d ^ a * z)) ^ (b + 1) * q ∈ R₀ := by
  have h := R₀.mul_mem (R₀.mul_mem (R₀.pow_mem hz b) (R₀.pow_mem hd (a + 1))) hy
  convert h using 1
  rw [← hzq]
  ring

end Desingularization.FunctorialResolution.NormalizedBlowupCharts
