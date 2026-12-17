import Foliation.AllRanks.Local.LieAlgebroid.GeometricObjects

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

open IsLocalRing Curves.Local.Derivations Statement.RationalCharts Slicing LieAlgebroid

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

theorem isUnitIn_iff {S : Subalgebra k E} {z : E} (hz : z ∈ S) : IsUnitIn S z ↔ IsUnit (⟨z, hz⟩ : S) := by
  constructor
  · rintro ⟨-, hne, hinv⟩
    exact ⟨⟨⟨z, hz⟩, ⟨z⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ hne), Subtype.ext (inv_mul_cancel₀ hne)⟩, rfl⟩
  · intro hu
    obtain ⟨w, hw⟩ := hu.exists_right_inv
    have hw' : z * (w : E) = 1 := congrArg Subtype.val hw
    have hne : z ≠ 0 := by rintro rfl; simp at hw'
    refine ⟨hz, hne, ?_⟩
    have : (w : E) = z⁻¹ := eq_inv_of_mul_eq_one_right hw'
    rw [← this]; exact w.2

theorem isInMaximalIdeal_iff {S : Subalgebra k E} [IsLocalRing S] {z : E} (hz : z ∈ S) :
    IsInMaximalIdeal S z ↔ (⟨z, hz⟩ : S) ∈ maximalIdeal S := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← isUnitIn_iff hz]
  exact ⟨fun h => h.2, fun h => ⟨hz, h⟩⟩

theorem isInMaximalIdeal_zero (S : Subalgebra k E) : IsInMaximalIdeal S 0 := ⟨S.zero_mem, fun h => h.2.1 rfl⟩

theorem isInMaximalIdeal_add {S : Subalgebra k E} [IsLocalRing S] {z z' : E} (h : IsInMaximalIdeal S z) (h' : IsInMaximalIdeal S z') :
    IsInMaximalIdeal S (z + z') := by
  have := add_mem ((isInMaximalIdeal_iff h.1).1 h) ((isInMaximalIdeal_iff h'.1).1 h')
  exact (isInMaximalIdeal_iff (S.add_mem h.1 h'.1)).2 this

theorem isInMaximalIdeal_mul_left {S : Subalgebra k E} [IsLocalRing S] {c z : E} (hc : c ∈ S) (h : IsInMaximalIdeal S z) :
    IsInMaximalIdeal S (c * z) := by
  have := (maximalIdeal S).mul_mem_left (⟨c, hc⟩ : S) ((isInMaximalIdeal_iff h.1).1 h)
  exact (isInMaximalIdeal_iff (S.mul_mem hc h.1)).2 this

theorem isInMaximalIdeal_mul_right {S : Subalgebra k E} [IsLocalRing S] {c z : E} (hc : c ∈ S) (h : IsInMaximalIdeal S z) :
    IsInMaximalIdeal S (z * c) := by
  rw [mul_comm]; exact isInMaximalIdeal_mul_left hc h

theorem isInMaximalIdeal_neg {S : Subalgebra k E} [IsLocalRing S] {z : E} (h : IsInMaximalIdeal S z) : IsInMaximalIdeal S (-z) := by
  have := neg_mem ((isInMaximalIdeal_iff h.1).1 h)
  exact (isInMaximalIdeal_iff (S.neg_mem h.1)).2 this

theorem isInMaximalIdeal_sub {S : Subalgebra k E} [IsLocalRing S] {z z' : E} (h : IsInMaximalIdeal S z) (h' : IsInMaximalIdeal S z') :
    IsInMaximalIdeal S (z - z') := by
  rw [sub_eq_add_neg]; exact isInMaximalIdeal_add h (isInMaximalIdeal_neg h')

theorem isInMaximalIdeal_sum {S : Subalgebra k E} [IsLocalRing S] {ι : Type*} (s : Finset ι) (f : ι → E)
    (h : ∀ i ∈ s, IsInMaximalIdeal S (f i)) : IsInMaximalIdeal S (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isInMaximalIdeal_zero S
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isInMaximalIdeal_add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isUnitIn_add_of_isInMaximalIdeal {S : Subalgebra k E} [IsLocalRing S] {u m : E} (hu : IsUnitIn S u)
    (hm : IsInMaximalIdeal S m) : IsUnitIn S (u + m) := by
  have hu' := (isUnitIn_iff hu.1).1 hu
  have hm' := (isInMaximalIdeal_iff hm.1).1 hm
  have : IsUnit ((⟨u, hu.1⟩ : S) + ⟨m, hm.1⟩) := by
    by_contra hc
    have h1 : ((⟨u, hu.1⟩ : S) + ⟨m, hm.1⟩) ∈ maximalIdeal S := (IsLocalRing.mem_maximalIdeal _).2 hc
    have h2 := sub_mem h1 hm'
    simp only [add_sub_cancel_right] at h2
    exact (IsLocalRing.mem_maximalIdeal _).1 h2 hu'
  exact (isUnitIn_iff (S.add_mem hu.1 hm.1)).2 this

variable {D : UniformizationData k Ω E}

theorem one_notMem_supportPrime (hp : D.supportPrime.IsPrime) : (1 : D.A) ∉ D.supportPrime :=
  fun h => hp.ne_top ((Ideal.eq_top_iff_one _).2 h)

theorem coe_ne_zero_of_notMem_supportPrime {b : D.A} (hb : b ∉ D.supportPrime) : (b : E) ≠ 0 := by
  intro h
  apply hb
  have : b = 0 := Subtype.ext h
  rw [this]; exact D.supportPrime.zero_mem

theorem rho_ne_zero_of_notMem_supportPrime {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ) {b : D.A} (hb : b ∉ D.supportPrime) : D.ρ b ≠ 0 := by
  intro h
  apply hb
  rw [← hv.ker_ρ]
  exact h

theorem mem_supportPrime_of_rho_eq_zero {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ) {a : D.A} (ha : D.ρ a = 0) : a ∈ D.supportPrime := by
  rw [← hv.ker_ρ]; exact ha

theorem exists_fraction_of_mem_O (hp : D.supportPrime.IsPrime) {o : E} (ho : o ∈ D.localRing) :
    ∃ a b : D.A, b ∉ D.supportPrime ∧ o = (a : E) / (b : E) := by
  unfold UniformizationData.localRing at ho
  induction ho using Algebra.adjoin_induction with
  | mem x hx => exact hx
  | algebraMap r =>
    refine ⟨⟨algebraMap k E r, D.A.algebraMap_mem r⟩, 1, one_notMem_supportPrime hp, ?_⟩
    simp
  | add x y _ _ hx hy =>
    obtain ⟨a, b, hb, rfl⟩ := hx
    obtain ⟨a', b', hb', rfl⟩ := hy
    refine ⟨a * b' + a' * b, b * b', fun h => (hp.mem_or_mem h).elim hb hb', ?_⟩
    have h1 := coe_ne_zero_of_notMem_supportPrime hb
    have h2 := coe_ne_zero_of_notMem_supportPrime hb'
    push_cast
    field_simp
  | mul x y _ _ hx hy =>
    obtain ⟨a, b, hb, rfl⟩ := hx
    obtain ⟨a', b', hb', rfl⟩ := hy
    refine ⟨a * a', b * b', fun h => (hp.mem_or_mem h).elim hb hb', ?_⟩
    push_cast
    rw [div_mul_div_comm]

theorem fraction_mem_O {a b : D.A} (hb : b ∉ D.supportPrime) : (a : E) / (b : E) ∈ D.localRing :=
  Algebra.subset_adjoin ⟨a, b, hb, rfl⟩

theorem mem_K_of_mem_O {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ) {o : E} (ho : o ∈ D.localRing) : o ∈ D.K := by
  obtain ⟨a, b, -, rfl⟩ := exists_fraction_of_mem_O hv.supportPrime_isPrime ho
  exact div_mem (hv.A_subset_K a.2) (hv.A_subset_K b.2)

theorem mem_boundaryNormalization_of_mem_O {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ) {o : E} (ho : o ∈ D.localRing) : o ∈ D.boundaryNormalization := by
  have hK : o ∈ D.K := mem_K_of_mem_O hv ho
  refine Algebra.mem_inf.2 ⟨?_, ?_⟩
  · show o ∈ integralClosure D.localRing E
    exact isIntegral_algebraMap (R := D.localRing) (x := (⟨o, ho⟩ : D.localRing))
  · have h : o ∈ D.adjoinBoundary := by
      unfold UniformizationData.adjoinBoundary
      rw [IntermediateField.mem_restrictScalars]
      exact IntermediateField.algebraMap_mem (IntermediateField.adjoin D.K (Set.range D.n)) (⟨o, hK⟩ : D.K)
    exact h

theorem coe_A_mem_O (hp : D.supportPrime.IsPrime) (a : D.A) : (a : E) ∈ D.localRing := by
  have := fraction_mem_O (D := D) (a := a) (one_notMem_supportPrime hp)
  simpa using this

theorem coe_A_mem_boundaryNormalization {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ) (a : D.A) : (a : E) ∈ D.boundaryNormalization :=
  mem_boundaryNormalization_of_mem_O hv (coe_A_mem_O hv.supportPrime_isPrime a)

theorem isUnitIn_boundaryNormalization_fraction_of_notMem {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ) {a b : D.A} (ha : a ∉ D.supportPrime) (hb : b ∉ D.supportPrime) :
    IsUnitIn D.boundaryNormalization ((a : E) / (b : E)) := by
  refine ⟨mem_boundaryNormalization_of_mem_O hv (fraction_mem_O hb), div_ne_zero (coe_ne_zero_of_notMem_supportPrime ha) (coe_ne_zero_of_notMem_supportPrime hb), ?_⟩
  rw [inv_div]
  exact mem_boundaryNormalization_of_mem_O hv (fraction_mem_O ha)

theorem inv_mem_of_isIntegral_inv {S : Subalgebra k E} {x : E} (hx : x ∈ S) (hne : x ≠ 0)
    (hi : IsIntegral S x⁻¹) : x⁻¹ ∈ S := by
  obtain ⟨p, hm, hp⟩ := hi
  set N := p.natDegree with hN
  have hN0 : N ≠ 0 := by
    intro h0
    have : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hm h0
    rw [this] at hp; simp at hp
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, ← hN] at hp
  have hc : p.coeff N = 1 := hm.coeff_natDegree
  rw [hc, map_one, one_mul] at hp

  have key : x⁻¹ = -∑ i ∈ Finset.range N, (algebraMap S E (p.coeff i)) * x ^ (N - 1 - i) := by
    have h2 := congrArg (fun t => t * x ^ (N - 1)) hp
    simp only [zero_mul, add_mul, Finset.sum_mul] at h2
    have hxN : x⁻¹ ^ N * x ^ (N - 1) = x⁻¹ := by
      obtain ⟨M, hM⟩ := Nat.exists_eq_succ_of_ne_zero hN0
      rw [hM, Nat.succ_sub_one, inv_pow, pow_succ]
      field_simp
    have hterm : ∀ i ∈ Finset.range N, (algebraMap S E (p.coeff i)) * x⁻¹ ^ i * x ^ (N - 1) =
        (algebraMap S E (p.coeff i)) * x ^ (N - 1 - i) := by
      intro i hi
      have hi' : i ≤ N - 1 := by
        have := Finset.mem_range.1 hi; omega
      rw [mul_assoc]
      congr 1
      conv_lhs => rw [show N - 1 = (N - 1 - i) + i by omega]
      rw [pow_add, inv_pow]
      field_simp
    rw [Finset.sum_congr rfl hterm, hxN] at h2
    linear_combination h2
  rw [key]
  refine S.neg_mem (S.sum_mem fun i _ => S.mul_mem (p.coeff i).2 (S.pow_mem hx _))

theorem not_isUnitIn_boundaryNormalization_fraction_of_mem_supportPrime {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ) {a b : D.A} (ha : a ∈ D.supportPrime) (hb : b ∉ D.supportPrime) :
    ¬ IsUnitIn D.boundaryNormalization ((a : E) / (b : E)) := by
  rintro ⟨-, hne, hinv⟩
  have hxO : (a : E) / (b : E) ∈ D.localRing := fraction_mem_O hb
  have hint : IsIntegral D.localRing ((a : E) / (b : E))⁻¹ := (Algebra.mem_inf.1 hinv).1
  have hyO := inv_mem_of_isIntegral_inv hxO hne hint
  obtain ⟨a', b', hb', he⟩ := exists_fraction_of_mem_O hv.supportPrime_isPrime hyO
  have hb0 := coe_ne_zero_of_notMem_supportPrime hb
  have hb0' := coe_ne_zero_of_notMem_supportPrime hb'
  have ha0 : (a : E) ≠ 0 := fun h => hne (by rw [h, zero_div])
  have hE : ((a * a' : D.A) : E) = ((b * b' : D.A) : E) := by
    push_cast
    rw [inv_div] at he
    field_simp at he
    linear_combination -he
  have hA : a * a' = b * b' := Subtype.ext hE
  have : b * b' ∈ D.supportPrime := hA ▸ D.supportPrime.mul_mem_right a' ha
  exact (hv.supportPrime_isPrime.mem_or_mem this).elim hb hb'

theorem isLocalRing_boundaryNormalization {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ) : IsLocalRing D.boundaryNormalization := hv.isNormalized.1

theorem mem_boundaryNormalization_of_isResidue {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ) {z : E} {w : Ω} (h : IsResidue D z w) : z ∈ D.boundaryNormalization := by
  obtain ⟨a, b, hb, hm, -⟩ := h
  have := D.boundaryNormalization.add_mem hm.1 (mem_boundaryNormalization_of_mem_O hv (fraction_mem_O (a := a) hb))
  simpa using this

theorem exists_isResidue {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ) {z : E} (hz : z ∈ D.boundaryNormalization) : ∃ w, IsResidue D z w := by
  have := isLocalRing_boundaryNormalization hv
  obtain ⟨o, hoO, hmax⟩ := hv.isNormalized.2 ⟨z, hz⟩
  obtain ⟨a, b, hb, ho⟩ := exists_fraction_of_mem_O hv.supportPrime_isPrime hoO
  refine ⟨D.ρ a / D.ρ b, a, b, hb, ?_, rfl⟩
  rw [← ho]
  exact (isInMaximalIdeal_iff (D.boundaryNormalization.sub_mem hz o.2)).2 hmax

theorem isResidue_unique {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ) {z : E} {w w' : Ω} (h : IsResidue D z w)
    (h' : IsResidue D z w') : w = w' := by
  have := isLocalRing_boundaryNormalization hv
  obtain ⟨a, b, hb, hm, rfl⟩ := h
  obtain ⟨a', b', hb', hm', rfl⟩ := h'
  have hd := isInMaximalIdeal_sub hm' hm
  have hd' : z - (a' : E) / b' - (z - (a : E) / b) = ((a * b' - a' * b : D.A) : E) / ((b * b' : D.A) : E) := by
    have h1 := coe_ne_zero_of_notMem_supportPrime hb
    have h2 := coe_ne_zero_of_notMem_supportPrime hb'
    push_cast
    field_simp
    ring
  rw [hd'] at hd
  have hbb : b * b' ∉ D.supportPrime := fun h => (hv.supportPrime_isPrime.mem_or_mem h).elim hb hb'
  by_cases hc : a * b' - a' * b ∈ D.supportPrime
  · have := rho_ne_zero_of_notMem_supportPrime hv hb
    have := rho_ne_zero_of_notMem_supportPrime hv hb'
    have h0 : D.ρ (a * b' - a' * b) = 0 := by rw [← RingHom.mem_ker, hv.ker_ρ]; exact hc
    rw [map_sub, map_mul, map_mul, sub_eq_zero] at h0
    field_simp
    linear_combination h0
  · exact absurd (isUnitIn_boundaryNormalization_fraction_of_notMem hv hc hbb) hd.2

theorem isResidue_mem_KT {z : E} {w : Ω} (h : IsResidue D z w) : w ∈ D.residueField := by
  obtain ⟨a, b, -, -, rfl⟩ := h
  exact div_mem (IntermediateField.subset_adjoin k _ ⟨a, rfl⟩) (IntermediateField.subset_adjoin k _ ⟨b, rfl⟩)

theorem isResidue_coe_A {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ) (a : D.A) : IsResidue D (a : E) (D.ρ a) :=
  ⟨a, 1, one_notMem_supportPrime hv.supportPrime_isPrime, by simpa using isInMaximalIdeal_zero D.boundaryNormalization, by simp⟩

theorem isResidue_zero {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ) : IsResidue D 0 0 := by
  simpa using isResidue_coe_A hv 0

theorem isResidue_one {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ) : IsResidue D 1 1 := by
  simpa using isResidue_coe_A hv 1

theorem isResidue_add {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ) {z z' : E} {w w' : Ω} (h : IsResidue D z w)
    (h' : IsResidue D z' w') : IsResidue D (z + z') (w + w') := by
  have := isLocalRing_boundaryNormalization hv
  obtain ⟨a, b, hb, hm, rfl⟩ := h
  obtain ⟨a', b', hb', hm', rfl⟩ := h'
  refine ⟨a * b' + a' * b, b * b', fun h => (hv.supportPrime_isPrime.mem_or_mem h).elim hb hb', ?_, ?_⟩
  · have e : z + z' - ((a * b' + a' * b : D.A) : E) / ((b * b' : D.A) : E) =
        (z - (a : E) / b) + (z' - (a' : E) / b') := by
      have h1 := coe_ne_zero_of_notMem_supportPrime hb
      have h2 := coe_ne_zero_of_notMem_supportPrime hb'
      push_cast
      field_simp
      ring
    rw [e]; exact isInMaximalIdeal_add hm hm'
  · have := rho_ne_zero_of_notMem_supportPrime hv hb
    have := rho_ne_zero_of_notMem_supportPrime hv hb'
    simp only [map_add, map_mul]
    field_simp

theorem isResidue_mul {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ) {z z' : E} {w w' : Ω} (h : IsResidue D z w)
    (h' : IsResidue D z' w') : IsResidue D (z * z') (w * w') := by
  have := isLocalRing_boundaryNormalization hv
  have hz' := mem_boundaryNormalization_of_isResidue hv h'
  obtain ⟨a, b, hb, hm, rfl⟩ := h
  obtain ⟨a', b', hb', hm', rfl⟩ := h'
  refine ⟨a * a', b * b', fun h => (hv.supportPrime_isPrime.mem_or_mem h).elim hb hb', ?_, ?_⟩
  · have e : z * z' - ((a * a' : D.A) : E) / ((b * b' : D.A) : E) =
        (z - (a : E) / b) * z' + ((a : E) / b) * (z' - (a' : E) / b') := by
      push_cast
      rw [← div_mul_div_comm]
      ring
    rw [e]
    exact isInMaximalIdeal_add (isInMaximalIdeal_mul_right hz' hm) (isInMaximalIdeal_mul_left (mem_boundaryNormalization_of_mem_O hv (fraction_mem_O hb)) hm')
  · simp only [map_mul]
    rw [div_mul_div_comm]

theorem isResidue_neg {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ) {z : E} {w : Ω} (h : IsResidue D z w) : IsResidue D (-z) (-w) := by
  have := isResidue_mul hv (isResidue_coe_A hv (-1)) h
  simpa using this

theorem isResidue_sub {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ) {z z' : E} {w w' : Ω} (h : IsResidue D z w)
    (h' : IsResidue D z' w') : IsResidue D (z - z') (w - w') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact isResidue_add hv h (isResidue_neg hv h')

theorem isResidue_sum {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ) {ι : Type*} (s : Finset ι) (f : ι → E) (g : ι → Ω)
    (h : ∀ i ∈ s, IsResidue D (f i) (g i)) : IsResidue D (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isResidue_zero hv
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact isResidue_add hv (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isResidue_zero_iff_isInMaximalIdeal {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ) {z : E} (hz : z ∈ D.boundaryNormalization) :
    IsResidue D z 0 ↔ IsInMaximalIdeal D.boundaryNormalization z := by
  have := isLocalRing_boundaryNormalization hv
  constructor
  · rintro ⟨a, b, hb, hm, h0⟩
    have hρb := rho_ne_zero_of_notMem_supportPrime hv hb
    have ha : a ∈ D.supportPrime := mem_supportPrime_of_rho_eq_zero hv (by
      rcases div_eq_zero_iff.1 h0.symm with h | h
      · exact h
      · exact absurd h hρb)
    have hfrac : IsInMaximalIdeal D.boundaryNormalization ((a : E) / b) := ⟨mem_boundaryNormalization_of_mem_O hv (fraction_mem_O hb), not_isUnitIn_boundaryNormalization_fraction_of_mem_supportPrime hv ha hb⟩
    have := isInMaximalIdeal_add hm hfrac
    simpa using this
  · intro h
    refine ⟨0, 1, one_notMem_supportPrime hv.supportPrime_isPrime, by simpa using h, by simp⟩

theorem isInMaximalIdeal_of_isResidue_zero {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ) {z : E} (h : IsResidue D z 0) : IsInMaximalIdeal D.boundaryNormalization z :=
  (isResidue_zero_iff_isInMaximalIdeal hv (mem_boundaryNormalization_of_isResidue hv h)).1 h

theorem eq_zero_of_isResidue_of_isInMaximalIdeal {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ) {z : E} {w : Ω} (h : IsResidue D z w)
    (hm : IsInMaximalIdeal D.boundaryNormalization z) : w = 0 :=
  isResidue_unique hv h ((isResidue_zero_iff_isInMaximalIdeal hv hm.1).2 hm)

theorem inv_coe_A_mem_boundaryNormalization {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ) {b : D.A} (hb : b ∉ D.supportPrime) :
    ((b : E))⁻¹ ∈ D.boundaryNormalization := by
  have := mem_boundaryNormalization_of_mem_O hv (fraction_mem_O (D := D) (a := 1) hb)
  simpa using this

end Foliation.AllRanks.Local.LieAlgebroid
