import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.IntegralityConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.IdempotentDomainFactors
open DirectSum

universe u

section

section
variable {A : Type u} [CommRing A] [IsReduced A] (𝒜 : ℤ → AddSubgroup A) [GradedRing 𝒜]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.idempotent_highest_component_eq_zero {e : A} (he : e * e = e) {d : ℤ} (hd : ∀ i, (decompose 𝒜 e i : A) ≠ 0 → i ≤ d) (hd0 : 0 < d) :
    (decompose 𝒜 e d : A) = 0 := by
  classical
  have hsum : (decompose 𝒜 (e * e) (d + d) : A) = (decompose 𝒜 e d : A) * (decompose 𝒜 e d : A) := by
    have he' : e * e = (∑ i ∈ (decompose 𝒜 e).support, (decompose 𝒜 e i : A)) * e := by
      rw [DirectSum.sum_support_decompose]
    rw [he', Finset.sum_mul, DirectSum.decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
    rw [Finset.sum_eq_single d]
    · have := DirectSum.coe_decompose_mul_add_of_left_mem 𝒜 (a := (decompose 𝒜 e d : A)) (b := e)
        (i := d) (j := d) (SetLike.coe_mem _)
      exact this
    · intro i _ hid
      by_cases hi : (decompose 𝒜 e i : A) = 0
      · rw [hi, zero_mul, decompose_zero]; rfl
      · have hle := hd i hi
        have hlt : i < d := lt_of_le_of_ne hle hid
        have h2 := DirectSum.coe_decompose_mul_add_of_left_mem 𝒜 (a := (decompose 𝒜 e i : A)) (b := e)
          (i := i) (j := d + d - i) (SetLike.coe_mem _)
        rw [show i + (d + d - i) = d + d by ring] at h2
        rw [h2]
        have h3 : (decompose 𝒜 e (d + d - i) : A) = 0 := by
          by_contra h4
          have := hd _ h4
          omega
        rw [h3, mul_zero]
    · intro hd'
      rw [DFinsupp.notMem_support_iff] at hd'
      simp [hd']
  have h2d : (decompose 𝒜 e (d + d) : A) = 0 := by
    by_contra h
    have := hd _ h
    omega
  rw [he, h2d] at hsum
  have h0 : (decompose 𝒜 e d : A) ^ 2 = 0 := by rw [pow_two]; exact hsum.symm
  exact IsReduced.eq_zero _ ⟨2, h0⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.idempotent_lowest_component_eq_zero {e : A} (he : e * e = e) {d : ℤ} (hd : ∀ i, (decompose 𝒜 e i : A) ≠ 0 → d ≤ i) (hd0 : d < 0) :
    (decompose 𝒜 e d : A) = 0 := by
  classical
  have hsum : (decompose 𝒜 (e * e) (d + d) : A) = (decompose 𝒜 e d : A) * (decompose 𝒜 e d : A) := by
    have he' : e * e = (∑ i ∈ (decompose 𝒜 e).support, (decompose 𝒜 e i : A)) * e := by
      rw [DirectSum.sum_support_decompose]
    rw [he', Finset.sum_mul, DirectSum.decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
    rw [Finset.sum_eq_single d]
    · exact DirectSum.coe_decompose_mul_add_of_left_mem 𝒜 (a := (decompose 𝒜 e d : A)) (b := e)
        (i := d) (j := d) (SetLike.coe_mem _)
    · intro i _ hid
      by_cases hi : (decompose 𝒜 e i : A) = 0
      · rw [hi, zero_mul, decompose_zero]; rfl
      · have hle := hd i hi
        have hlt : d < i := lt_of_le_of_ne hle (Ne.symm hid)
        have h2 := DirectSum.coe_decompose_mul_add_of_left_mem 𝒜 (a := (decompose 𝒜 e i : A)) (b := e)
          (i := i) (j := d + d - i) (SetLike.coe_mem _)
        rw [show i + (d + d - i) = d + d by ring] at h2
        rw [h2]
        have h3 : (decompose 𝒜 e (d + d - i) : A) = 0 := by
          by_contra h4
          have := hd _ h4
          omega
        rw [h3, mul_zero]
    · intro hd'
      rw [DFinsupp.notMem_support_iff] at hd'
      simp [hd']
  have h2d : (decompose 𝒜 e (d + d) : A) = 0 := by
    by_contra h
    have := hd _ h
    omega
  rw [he, h2d] at hsum
  have h0 : (decompose 𝒜 e d : A) ^ 2 = 0 := by rw [pow_two]; exact hsum.symm
  exact IsReduced.eq_zero _ ⟨2, h0⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.idempotent_mem_degree_zero {e : A} (he : e * e = e) : e ∈ 𝒜 0 := by
  classical
  set s := (decompose 𝒜 e).support
  have hmem : ∀ i, (decompose 𝒜 e i : A) ≠ 0 → i ∈ s := by
    intro i hi
    rw [DFinsupp.mem_support_iff]
    intro h0; apply hi; rw [h0]; rfl
  have hz : ∀ i, (decompose 𝒜 e i : A) ≠ 0 → i = 0 := by
    intro i hi
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hne' : s.Nonempty := ⟨i, hmem i hi⟩
      set d := s.min' hne'
      have hd : ∀ j, (decompose 𝒜 e j : A) ≠ 0 → d ≤ j := fun j hj => s.min'_le j (hmem j hj)
      have hdi : d ≤ i := hd i hi
      have h0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.idempotent_lowest_component_eq_zero 𝒜 he hd (by omega)
      have hds : d ∈ s := s.min'_mem hne'
      rw [DFinsupp.mem_support_iff] at hds
      exact hds (by ext; exact h0)
    · have hne' : s.Nonempty := ⟨i, hmem i hi⟩
      set d := s.max' hne'
      have hd : ∀ j, (decompose 𝒜 e j : A) ≠ 0 → j ≤ d := fun j hj => s.le_max' j (hmem j hj)
      have hdi : i ≤ d := hd i hi
      have h0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.idempotent_highest_component_eq_zero 𝒜 he hd (by omega)
      have hds : d ∈ s := s.max'_mem hne'
      rw [DFinsupp.mem_support_iff] at hds
      exact hds (by ext; exact h0)
  have : e = (decompose 𝒜 e 0 : A) := by
    conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 e]
    rw [Finset.sum_eq_single 0]
    · intro i _ hi
      by_contra h
      exact hi (hz i h)
    · intro h0
      rw [DFinsupp.notMem_support_iff] at h0
      rw [h0]; rfl
  rw [this]; exact SetLike.coe_mem _

end

section
variable {A : Type u} [CommRing A]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.minimal_prime_eq_ker {q P K : Ideal A} (hq : q ∈ minimalPrimes A) (hqP : q ≤ P) (hKp : K.IsPrime)
    (hK : ∀ x, x ∈ K ↔ ∃ s ∉ P, s * x = 0) : q = K := by
  have hqp : q.IsPrime := hq.1.1
  have hKq : K ≤ q := by
    intro x hx
    obtain ⟨s, hs, hsx⟩ := (hK x).mp hx
    have : s * x ∈ q := by rw [hsx]; exact q.zero_mem
    rcases hqp.mem_or_mem this with h | h
    · exact absurd (hqP h) hs
    · exact h
  exact le_antisymm (hq.2 ⟨hKp, bot_le⟩ hKq) hKq

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.exists_idempotent_domain_factor [IsNoetherianRing A] [IsReduced A]
    (hloc : ∀ P : Ideal A, P.IsPrime → ∃ K : Ideal A, K.IsPrime ∧ ∀ x, x ∈ K ↔ ∃ s ∉ P, s * x = 0)
    (P0 : Ideal A) [hP0 : P0.IsPrime] :
    ∃ e : A, e * e = e ∧ e ∉ P0 ∧ ∃ q : Ideal A, q.IsPrime ∧ ∀ x, x * e = 0 ↔ x ∈ q := by
  classical
  obtain ⟨q, hq, hqP⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := P0) bot_le
  have hfin : (minimalPrimes A).Finite := minimalPrimes.finite_of_isNoetherianRing A
  let T := hfin.toFinset.erase q
  let I : Ideal A := T.inf id
  have hsup : q ⊔ I = ⊤ := by
    by_contra h
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h
    have hIM : I ≤ M := le_sup_right.trans hle
    obtain ⟨q', hq'T, hq'M⟩ := (hM.isPrime.inf_le').mp hIM
    have hq'ne : q' ≠ q := (Finset.mem_erase.mp hq'T).1
    have hq'min : q' ∈ minimalPrimes A := hfin.mem_toFinset.mp (Finset.mem_erase.mp hq'T).2
    obtain ⟨K, hK, hKiff⟩ := hloc M hM.isPrime
    have e1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.minimal_prime_eq_ker hq (le_sup_left.trans hle) hK hKiff
    have e2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.minimal_prime_eq_ker hq'min hq'M hK hKiff
    exact hq'ne (e2.trans e1.symm)
  have hinf : ∀ x, x ∈ q → x ∈ I → x = 0 := by
    intro x hxq hxI
    have hx : x ∈ sInf (minimalPrimes A) := by
      rw [Ideal.mem_sInf]
      intro q' hq'
      by_cases h : q' = q
      · rw [h]; exact hxq
      · exact (Finset.inf_le (f := id) (Finset.mem_erase.mpr ⟨h, hfin.mem_toFinset.mpr hq'⟩)) hxI
    rw [minimalPrimes, Ideal.sInf_minimalPrimes] at hx
    obtain ⟨n, hn⟩ := hx
    exact IsReduced.eq_zero x ⟨n, by simpa using hn⟩
  have h1 : (1 : A) ∈ q ⊔ I := by rw [hsup]; trivial
  obtain ⟨a, ha, e, heI, hae⟩ := Submodule.mem_sup.mp h1
  have hprod : e * a = 0 := hinf _ (q.mul_mem_left e ha) (I.mul_mem_right a heI)
  have heP : e ∉ P0 := fun h => hP0.ne_top ((Ideal.eq_top_iff_one _).mpr (by
    rw [← hae]; exact P0.add_mem (hqP ha) h))
  refine ⟨e, ?_, heP, q, hq.1.1, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have ha' : a = 1 - e := by rw [← hae]; ring
    rw [ha', mul_sub, mul_one] at hprod
    exact (sub_eq_zero.mp hprod).symm
  · have hmem : x * e ∈ q := by rw [hx]; exact q.zero_mem
    rcases hq.1.1.mem_or_mem hmem with h | h
    · exact h
    · exact absurd (hqP h) heP
  · exact hinf _ (q.mul_mem_right e hx) (I.mul_mem_left x heI)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.isDomain_away_idempotent {e : A} (he : e * e = e) {q : Ideal A} (hq : q.IsPrime) (hker : ∀ x, x * e = 0 ↔ x ∈ q)
    (S : Type u) [CommRing S] [Algebra A S] [IsLocalization.Away e S] : IsDomain S := by
  have hu : IsUnit (algebraMap A S e) := IsLocalization.Away.algebraMap_isUnit e
  have h1 : algebraMap A S e = 1 := by
    have hm : algebraMap A S e * algebraMap A S e = algebraMap A S e * 1 := by rw [← map_mul, he, mul_one]
    exact hu.mul_left_cancel hm
  have hpow : ∀ n : ℕ, e ^ (n + 1) = e := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ih, he]
  have hsurj : Function.Surjective (algebraMap A S) := by
    intro s
    obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers e) s
    refine ⟨a, ?_⟩
    rw [IsLocalization.eq_mk'_iff_mul_eq]
    simp [h1]
  have hkerq : RingHom.ker (algebraMap A S) = q := by
    ext x
    rw [RingHom.mem_ker, IsLocalization.map_eq_zero_iff (Submonoid.powers e) S, ← hker]
    constructor
    · rintro ⟨⟨_, n, rfl⟩, hn⟩
      cases n with
      | zero => simp only [pow_zero, one_mul] at hn; simp [hn]
      | succ n => simp only [hpow n] at hn; rw [mul_comm]; exact hn
    · intro hx; exact ⟨⟨e, 1, pow_one e⟩, by rw [mul_comm]; exact hx⟩
  have eq := (Ideal.quotEquivOfEq hkerq).symm.trans (RingHom.quotientKerEquivOfSurjective hsurj)
  haveI := Ideal.Quotient.isDomain q
  exact eq.symm.toMulEquiv.isDomain
end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.IdempotentDomainFactors
