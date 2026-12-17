import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GRingsOfFiniteType.AdicCompletionEquiv
open IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GRingBaseChange.LocalCompletionIdentification

variable {R D : Type u} [CommRing R] [IsLocalRing R] [CommRing D] [Algebra R D]

abbrev maximalIdealPowMap (R D : Type u) [CommRing R] [IsLocalRing R] [CommRing D] [Algebra R D] (n : ℕ) : Ideal D :=
  (maximalIdeal R ^ n).map (algebraMap R D)

abbrev maximalIdealMap (R D : Type u) [CommRing R] [IsLocalRing R] [CommRing D] [Algebra R D] : Ideal D :=
  (maximalIdeal R).map (algebraMap R D)

theorem maximalIdealPowMap_one : maximalIdealPowMap R D 1 = maximalIdealMap R D := by simp [maximalIdealPowMap, maximalIdealMap]

theorem maximalIdealPowMap_succ_le_maximalIdealMap (n : ℕ) : maximalIdealPowMap R D (n + 1) ≤ maximalIdealMap R D :=
  Ideal.map_mono (Ideal.pow_le_self (Nat.succ_ne_zero n))

variable (hF1 : ∀ (n : ℕ) (t : D), ∃ r : R, t - algebraMap R D r ∈ maximalIdealPowMap R D n)
  (hF2 : ∀ (n : ℕ) (r : R), algebraMap R D r ∈ maximalIdealPowMap R D n → r ∈ maximalIdeal R ^ n)

include hF2 in
theorem comap_maximalIdealMap : (maximalIdealMap R D).comap (algebraMap R D) = maximalIdeal R := by
  refine le_antisymm (fun x hx => ?_) Ideal.le_comap_map
  have h := hF2 1 x (by rw [maximalIdealPowMap_one]; exact hx)
  simpa using h

include hF1 hF2 in
theorem isPrime_maximalIdealMap : (maximalIdealMap R D).IsPrime := by
  refine ⟨fun h => ?_, fun {a b} hab => ?_⟩
  · have h1 : algebraMap R D 1 ∈ maximalIdealMap R D := by rw [h]; trivial
    have h2 := (comap_maximalIdealMap hF2).le h1
    exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr h2)
  obtain ⟨ra, ha⟩ := hF1 1 a
  obtain ⟨rb, hb⟩ := hF1 1 b
  rw [maximalIdealPowMap_one] at ha hb
  have hg : algebraMap R D (ra * rb) ∈ maximalIdealMap R D := by
    have e : algebraMap R D (ra * rb) =
        a * b - ((a - algebraMap R D ra) * b + algebraMap R D ra * (b - algebraMap R D rb)) := by
      rw [map_mul]; ring
    rw [e]
    exact (maximalIdealMap R D).sub_mem hab
      ((maximalIdealMap R D).add_mem ((maximalIdealMap R D).mul_mem_right _ ha) ((maximalIdealMap R D).mul_mem_left _ hb))
  have hm : ra * rb ∈ maximalIdeal R := (comap_maximalIdealMap hF2).le hg
  rcases (maximalIdeal.isMaximal R).isPrime.mem_or_mem hm with h | h
  · left
    have e : a = (a - algebraMap R D ra) + algebraMap R D ra := by ring
    rw [e]
    exact (maximalIdealMap R D).add_mem ha (Ideal.mem_map_of_mem _ h)
  · right
    have e : b = (b - algebraMap R D rb) + algebraMap R D rb := by ring
    rw [e]
    exact (maximalIdealMap R D).add_mem hb (Ideal.mem_map_of_mem _ h)

include hF1 hF2 in
theorem exists_isUnit_sub_algebraMap_mem (n : ℕ) (s : D) (hs : s ∉ maximalIdealMap R D) :
    ∃ r : R, IsUnit r ∧ s - algebraMap R D r ∈ maximalIdealPowMap R D n := by
  rcases n with _ | n
  · exact ⟨1, isUnit_one, by simp [maximalIdealPowMap, Ideal.map_top]⟩
  obtain ⟨r, hr⟩ := hF1 (n + 1) s
  refine ⟨r, ?_, hr⟩
  by_contra hu
  have hrm : r ∈ maximalIdeal R := (mem_maximalIdeal r).mpr hu
  apply hs
  have e : s = (s - algebraMap R D r) + algebraMap R D r := by ring
  rw [e]
  exact (maximalIdealMap R D).add_mem (maximalIdealPowMap_succ_le_maximalIdealMap n hr) (Ideal.mem_map_of_mem _ hrm)

theorem maximalIdeal_localization_pow_eq_map [(maximalIdealMap R D).IsPrime] (n : ℕ) :
    maximalIdeal (Localization.AtPrime (maximalIdealMap R D)) ^ n =
      (maximalIdealPowMap R D n).map (algebraMap D (Localization.AtPrime (maximalIdealMap R D))) := by
  show _ = Ideal.map _ (Ideal.map _ (maximalIdeal R ^ n))
  rw [Ideal.map_pow (algebraMap R D), ← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]

include hF1 hF2 in
theorem mem_maximalIdeal_pow_of_algebraMap_mem_map [(maximalIdealMap R D).IsPrime] (n : ℕ) (r : R)
    (h : algebraMap D (Localization.AtPrime (maximalIdealMap R D)) (algebraMap R D r) ∈
      (maximalIdealPowMap R D n).map (algebraMap D (Localization.AtPrime (maximalIdealMap R D)))) : r ∈ maximalIdeal R ^ n := by
  obtain ⟨⟨k, s⟩, hks⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (maximalIdealMap R D).primeCompl (Localization.AtPrime (maximalIdealMap R D))).mp h
  rw [← map_mul] at hks
  obtain ⟨c, hc⟩ :=
    (IsLocalization.eq_iff_exists (maximalIdealMap R D).primeCompl (Localization.AtPrime (maximalIdealMap R D))).mp hks
  have hu : ((c : D) * (s : D)) ∉ maximalIdealMap R D := fun h => (c * s).2 h
  obtain ⟨r0, hr0, h0⟩ := exists_isUnit_sub_algebraMap_mem hF1 hF2 n _ hu
  have hmem : algebraMap R D (r0 * r) ∈ maximalIdealPowMap R D n := by
    have e : algebraMap R D (r0 * r) =
        (c : D) * (k : D) - ((c : D) * (s : D) - algebraMap R D r0) * algebraMap R D r := by
      rw [map_mul, ← hc]; ring
    rw [e]
    exact sub_mem (Ideal.mul_mem_left _ _ k.2) (Ideal.mul_mem_right _ _ h0)
  obtain ⟨u, rfl⟩ := hr0
  have h3 := Ideal.mul_mem_left _ ((u⁻¹ : Rˣ) : R) (hF2 n _ hmem)
  rwa [← mul_assoc, Units.inv_mul, one_mul] at h3

include hF1 hF2 in
theorem exists_sub_algebraMap_mem_map [(maximalIdealMap R D).IsPrime] (n : ℕ) (z : Localization.AtPrime (maximalIdealMap R D)) :
    ∃ r : R, z - algebraMap D (Localization.AtPrime (maximalIdealMap R D)) (algebraMap R D r) ∈
      (maximalIdealPowMap R D n).map (algebraMap D (Localization.AtPrime (maximalIdealMap R D))) := by
  obtain ⟨⟨d, s⟩, rfl⟩ := IsLocalization.mk'_surjective (maximalIdealMap R D).primeCompl z
  obtain ⟨r0, ⟨u, rfl⟩, h0⟩ := exists_isUnit_sub_algebraMap_mem hF1 hF2 n (s : D) s.2
  obtain ⟨r1, h1⟩ := hF1 n d
  refine ⟨r1 * ((u⁻¹ : Rˣ) : R), ?_⟩
  rw [IsLocalization.mem_map_algebraMap_iff (maximalIdealMap R D).primeCompl (Localization.AtPrime (maximalIdealMap R D))]
  refine ⟨⟨⟨d - algebraMap R D (r1 * ((u⁻¹ : Rˣ) : R)) * (s : D), ?_⟩, s⟩, ?_⟩
  · have hX : algebraMap R D (r1 * ((u⁻¹ : Rˣ) : R)) * algebraMap R D (u : R) =
        algebraMap R D r1 := by
      rw [← map_mul, mul_assoc, Units.inv_mul, mul_one]
    have e : d - algebraMap R D (r1 * ((u⁻¹ : Rˣ) : R)) * (s : D) = (d - algebraMap R D r1) +
        algebraMap R D (r1 * ((u⁻¹ : Rˣ) : R)) * (algebraMap R D (u : R) - (s : D)) := by
      linear_combination (-1 : D) * hX
    rw [e]
    exact add_mem h1 (Ideal.mul_mem_left _ _ (by rw [← neg_sub]; exact neg_mem h0))
  · dsimp only
    rw [sub_mul, IsLocalization.mk'_spec]
    simp only [map_sub, map_mul]

include hF1 hF2 in
theorem exists_ringEquiv_localCompletion : ∃ (Q' : Ideal D) (_ : Q'.IsPrime), Q'.comap (algebraMap R D) = maximalIdeal R ∧
    ∃ e : CohenStructureAndGRings.LocalCompletion R ≃+* CohenStructureAndGRings.LocalCompletion (Localization.AtPrime Q'), ∀ r : R,
      e (algebraMap R (CohenStructureAndGRings.LocalCompletion R) r) = algebraMap (Localization.AtPrime Q') (CohenStructureAndGRings.LocalCompletion (Localization.AtPrime Q'))
        (algebraMap D (Localization.AtPrime Q') (algebraMap R D r)) := by
  have hQ := isPrime_maximalIdealMap hF1 hF2
  refine ⟨maximalIdealMap R D, hQ, comap_maximalIdealMap hF2, ?_⟩
  let f : R →+* Localization.AtPrime (maximalIdealMap R D) :=
    (algebraMap D (Localization.AtPrime (maximalIdealMap R D))).comp (algebraMap R D)
  have hf : ∀ n, maximalIdeal R ^ n ≤ (maximalIdeal (Localization.AtPrime (maximalIdealMap R D)) ^ n).comap f :=
    fun n x hx => by
      show algebraMap D (Localization.AtPrime (maximalIdealMap R D)) (algebraMap R D x) ∈
        maximalIdeal (Localization.AtPrime (maximalIdealMap R D)) ^ n
      rw [maximalIdeal_localization_pow_eq_map]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hx)
  have hb : ∀ n, Function.Bijective
      (Ideal.quotientMap (maximalIdeal (Localization.AtPrime (maximalIdealMap R D)) ^ n) f (hf n)) := by
    intro n
    refine ⟨Ideal.quotientMap_injective' (fun x hx => mem_maximalIdeal_pow_of_algebraMap_mem_map hF1 hF2 n x ?_), fun y => ?_⟩
    · have hx' : f x ∈ maximalIdeal (Localization.AtPrime (maximalIdealMap R D)) ^ n := hx
      rwa [maximalIdeal_localization_pow_eq_map] at hx'
    · obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨r, hr⟩ := exists_sub_algebraMap_mem_map hF1 hF2 n z
      refine ⟨Ideal.Quotient.mk _ r, ?_⟩
      rw [Ideal.quotientMap_mk, Ideal.Quotient.eq, maximalIdeal_localization_pow_eq_map, ← neg_sub]
      exact neg_mem hr
  obtain ⟨e, he⟩ := AdicCompletionIdentification.exists_ringEquiv_adicCompletion (maximalIdeal R)
    (maximalIdeal (Localization.AtPrime (maximalIdealMap R D))) f hf hb
  exact ⟨e, he⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GRingBaseChange.LocalCompletionIdentification
