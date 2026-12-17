import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.RegularSystemAdjoinCoords
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularSystemExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing
universe u

theorem exists_eq_pow_mul_not_dvd {T : Type*} [CommRing T] [IsLocalRing T] [IsNoetherianRing T] {p : T}
    (hp : p ∈ maximalIdeal T) {y : T} (hy : y ≠ 0) : ∃ (k : ℕ) (y' : T), y = p ^ k * y' ∧ ¬ p ∣ y' := by
  classical
  have hK : ∃ k, ¬ p ^ k ∣ y := by
    by_contra h
    push Not at h
    apply hy
    have hne : Ideal.span {p} ≠ ⊤ := by
      rw [Ne, Ideal.span_singleton_eq_top]; exact (mem_maximalIdeal p).1 hp
    have : y ∈ ⨅ i : ℕ, (Ideal.span {p}) ^ i := by
      rw [Submodule.mem_iInf]
      intro i
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact h i
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ hne] at this
    exact this
  obtain ⟨k', hk'⟩ : ∃ k', Nat.find hK = k' + 1 := by
    refine Nat.exists_eq_add_one_of_ne_zero fun h0 => ?_
    have := Nat.find_spec hK
    rw [h0, pow_zero] at this
    exact this (one_dvd y)
  have hk := Nat.find_spec hK
  rw [hk'] at hk
  obtain ⟨y', hy'⟩ : p ^ k' ∣ y := by
    by_contra hc
    have := Nat.find_min' hK hc
    omega
  refine ⟨k', y', hy', fun ⟨z, hz⟩ => hk ⟨z, ?_⟩⟩
  rw [hy', hz, pow_succ]; ring

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

theorem exists_not_dvd_mul_eq_mul_of_radicalIn_eq (R : Subalgebra Λ K) [IsLocalRing R] [IsNoetherianRing R] (hpt : IsChartPoint R) {r : ℕ} (x : Fin r → R)
    (hp : ∀ i, Prime (x i)) (α : Fin r → ℕ) (hα : ∀ i, 1 ≤ α i) (g : K)
    (hrad : radicalIn R (spanIn R {g}) = radicalIn R {((∏ i, x i ^ α i : R) : K)}) (i : Fin r) :
    ∃ c : R, ¬ x i ∣ c ∧ ∃ t : R, (c : K) * g = (x i : K) * t := by
  obtain ⟨A, hA, hRA⟩ := hpt
  have hAR : A ≤ R := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.le_of_mem_spec hRA
  obtain ⟨a, ha, b, hb, hb0, hg⟩ := hA.2.1 g
  have hxm : x i ∈ maximalIdeal R := (mem_maximalIdeal _).2 (hp i).not_isUnit
  have hx0 : (x i : K) ≠ 0 := fun h => (hp i).ne_zero (Subtype.ext h)
  by_cases ha0 : a = 0
  · refine ⟨1, fun h => (hp i).not_isUnit (isUnit_of_dvd_one h), 0, ?_⟩
    rw [hg, ha0]; simp
  let bR : R := ⟨a, hAR ha⟩
  let cR : R := ⟨b, hAR hb⟩
  have hbR0 : bR ≠ 0 := fun h => ha0 (congrArg Subtype.val h)
  have hcR0 : cR ≠ 0 := fun h => hb0 (congrArg Subtype.val h)
  obtain ⟨j, b', hbj, hb'⟩ := exists_eq_pow_mul_not_dvd hxm hbR0
  obtain ⟨k, c', hck, hc'⟩ := exists_eq_pow_mul_not_dvd hxm hcR0
  have hgK : g = ((x i : K) ^ j * b') / ((x i : K) ^ k * c') := by
    rw [hg]
    have e1 : a = ((x i ^ j * b' : R) : K) := congrArg Subtype.val hbj
    have e2 : b = ((x i ^ k * c' : R) : K) := congrArg Subtype.val hck
    rw [e1, e2]; push_cast; rfl
  have hc'0 : (c' : K) ≠ 0 := fun h => by
    apply hcR0; rw [hck, show c' = 0 from Subtype.ext h, mul_zero]
  by_cases hjk : j ≤ k
  · exfalso
    have hb'g : (b' : K) = ((x i ^ (k - j) * c' : R) : K) * g := by
      rw [hgK]
      push_cast
      have hk : (x i : K) ^ k = (x i : K) ^ (k - j) * (x i : K) ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hjk]
      rw [hk]
      field_simp
    have hmem : (b' : K) ∈ radicalIn R (spanIn R {g}) :=
      ⟨b'.2, 1, by rw [pow_one]; exact Submodule.subset_span (SncPrincipalIffRegularMonomial.mem_spanIn_singleton.2 ⟨_, hb'g⟩)⟩
    rw [hrad] at hmem
    obtain ⟨-, n, hn⟩ := hmem
    rw [SncPrincipalIffRegularMonomial.mem_spanIn_singleton] at hn
    obtain ⟨t, ht⟩ := hn
    have hR : b' ^ n = t * ∏ l, x l ^ α l := Subtype.ext (by push_cast at ht ⊢; exact ht)
    have hdvd : x i ∣ b' ^ n := by
      rw [hR]
      exact Dvd.dvd.mul_left (dvd_trans (dvd_pow_self _ (by have := hα i; omega))
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))) t
    exact hb' ((hp i).dvd_of_dvd_pow hdvd)
  · push Not at hjk
    refine ⟨c', hc', x i ^ (j - k - 1) * b', ?_⟩
    rw [hgK]
    push_cast
    have hj : (x i : K) ^ j = (x i : K) ^ k * ((x i : K) * (x i : K) ^ (j - k - 1)) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    rw [hj]
    field_simp

end

section
variable {Λ K K₁ : Type u} [CommRing Λ] [Field K] [Field K₁] [Algebra Λ K] [Algebra K K₁] [Algebra Λ K₁]
  [IsScalarTower Λ K K₁] [FaithfulSMul Λ K₁] {M : ℕ}

theorem algebraMap_ne_mul_of_not_dvd (R : Subalgebra Λ K) [IsLocalRing R] (w : Fin M → K₁) (hw : AlgebraicIndependent K w)
    (P : Ideal (JouanolouTrick.adjoinCoords R w)) [hP : P.IsPrime]
    (hPm : ∀ (a : K) (ha : a ∈ R), (⟨algebraMap K K₁ a, algebraMap_mem_adjoinCoords R w ha⟩ : JouanolouTrick.adjoinCoords R w) ∈ P ↔
      (⟨a, ha⟩ : R) ∈ maximalIdeal R)
    (xi c : R) (hxp : Prime xi) (hc : ¬ xi ∣ c) (t : K₁) (ht : t ∈ localizationAt (JouanolouTrick.adjoinCoords R w) P) :
    algebraMap K K₁ c ≠ algebraMap K K₁ xi * t := by
  intro hct
  obtain ⟨u, v, hv, huv⟩ := (NormalizedBlowupLocalization.mem_localizationAt_iff hP).1 ht
  have hv0 : (v : K₁) ≠ 0 := NormalizedBlowupLocalization.coe_ne_zero_of_not_mem hv
  have hxm : xi ∈ maximalIdeal R := (mem_maximalIdeal _).2 hxp.not_isUnit
  let E := JouanolouTrick.mvPolynomialEquivAdjoin R w hw
  have hEC : ∀ a : R, E (MvPolynomial.C a) = ⟨algebraMap K K₁ a, algebraMap_mem_adjoinCoords R w a.2⟩ := fun a =>
    Subtype.ext (JouanolouTrick.evalCoords_C R w a)
  have key : E (MvPolynomial.C c * E.symm v) = E (MvPolynomial.C xi * E.symm u) := by
    apply Subtype.ext
    rw [map_mul, map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, hEC, hEC]
    simp only [Subalgebra.coe_mul]
    rw [hct, huv]
    field_simp
  have key' := E.injective key
  let f := Ideal.Quotient.mk (Ideal.span {xi})
  have : (Ideal.span {xi}).IsPrime := (Ideal.span_singleton_prime hxp.ne_zero).2 hxp
  have hm := congrArg (MvPolynomial.map (σ := Fin M) f) key'
  simp only [map_mul, MvPolynomial.map_C] at hm
  have hfx : f xi = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self xi)
  rw [hfx, map_zero, zero_mul] at hm
  have hfc : MvPolynomial.C (f c) ≠ (0 : MvPolynomial (Fin M) (R ⧸ Ideal.span {xi})) := by
    rw [Ne, MvPolynomial.C_eq_zero, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]; exact hc
  have hV := (mul_eq_zero.1 hm).resolve_left hfc
  have hVker : E.symm v ∈ RingHom.ker (MvPolynomial.map (σ := Fin M) f) := hV
  rw [MvPolynomial.ker_map, Ideal.mk_ker] at hVker
  have hle : Ideal.map (MvPolynomial.C : R →+* MvPolynomial (Fin M) R) (Ideal.span {xi}) ≤ P.comap E := by
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le, Set.singleton_subset_iff]
    show E (MvPolynomial.C xi) ∈ P
    rw [hEC]; exact (hPm xi xi.2).2 hxm
  apply hv
  have := hle hVker
  rwa [Ideal.mem_comap, RingEquiv.apply_symm_apply] at this

end
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularSystemExtension
