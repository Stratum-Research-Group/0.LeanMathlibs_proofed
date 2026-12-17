import Desingularization.FunctorialResolution.IntegralClosurePowers.NormalSchemesAndIntegralEquations
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
open Polynomial

universe u

namespace Desingularization.FunctorialResolution.DivisibilityOnBlowups

variable {A : Type u} [CommRing A]

private theorem mul_pow_le_aux (I K L : Ideal A) (a b : ℕ) (hIL : I ≤ L) (hb : b ≤ a + 1) :
    I * (K * L ^ a) ≤ K * L ^ b :=
  calc I * (K * L ^ a) = K * (I * L ^ a) := mul_left_comm _ _ _
    _ ≤ K * (L * L ^ a) := Ideal.mul_mono_right (Ideal.mul_mono_left hIL)
    _ = K * L ^ (a + 1) := by rw [← pow_succ']
    _ ≤ K * L ^ b := Ideal.mul_mono_right (Ideal.pow_le_pow_right hb)

theorem sup_pow_le (I I' : Ideal A) : ∀ k i j : ℕ, i + j ≤ k + 1 →
    (I ⊔ I') ^ k ≤ I ^ i * (I ⊔ I') ^ (k - i) ⊔ I' ^ j * (I ⊔ I') ^ (k - j) := by
  intro k
  induction k with
  | zero =>
    intro i j h
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · obtain rfl : j = 0 := by omega
      simp
  | succ k ih =>
    intro i j h
    rcases i with _ | i
    · simp
    rcases j with _ | j
    · simp
    have hS : (I ⊔ I') ^ (k + 1) = I * (I ⊔ I') ^ k ⊔ I' * (I ⊔ I') ^ k := by
      rw [pow_succ', Ideal.sup_mul]
    rw [hS]
    apply sup_le
    · refine (Ideal.mul_mono_right (ih i (j + 1) (by omega))).trans ?_
      rw [Ideal.mul_sup]
      apply sup_le_sup
      · rw [← mul_assoc, ← pow_succ', show k + 1 - (i + 1) = k - i by omega]
      · exact mul_pow_le_aux I _ _ _ _ le_sup_left (by omega)
    · refine (Ideal.mul_mono_right (ih (i + 1) j (by omega))).trans ?_
      rw [Ideal.mul_sup]
      apply sup_le_sup
      · exact mul_pow_le_aux I' _ _ _ _ le_sup_right (by omega)
      · rw [← mul_assoc, ← pow_succ', show k + 1 - (j + 1) = k - j by omega]

theorem span_mul_pow_le_of_forall (t x : A) (F : Finset A) (n : ℕ)
    (hF : ∀ g ∈ F, Ideal.span {x} * Ideal.span {g} ^ (n + 1) ≤
      Ideal.span {t} * Ideal.span (F : Set A) ^ (n + 1)) :
    Ideal.span {x} * Ideal.span (F : Set A) ^ (F.card * n + 1) ≤
      Ideal.span {t} * Ideal.span (F : Set A) ^ (F.card * n + 1) := by
  classical
  suffices key : ∀ G : Finset A, G ⊆ F →
      Ideal.span {x} * Ideal.span (G : Set A) ^ (G.card * n + 1) ≤
        Ideal.span {t} * Ideal.span (F : Set A) ^ (G.card * n + 1) from key F le_rfl
  intro G
  induction G using Finset.induction_on with
  | empty => intro _; simp
  | insert a G ha ih =>
    intro hG
    have hGF : G ⊆ F := (Finset.subset_insert a G).trans hG
    have haF : a ∈ F := hG (Finset.mem_insert_self a G)
    have hSJ : Ideal.span {a} ⊔ Ideal.span (G : Set A) ≤ Ideal.span (F : Set A) :=
      sup_le (Ideal.span_mono (Set.singleton_subset_iff.mpr haF))
        (Ideal.span_mono (Finset.coe_subset.mpr hGF))
    rw [Finset.card_insert_of_notMem ha, Finset.coe_insert, Ideal.span_insert]
    have hK : (G.card + 1) * n + 1 = G.card * n + n + 1 := by ring
    rw [hK]
    have hle := sup_pow_le (Ideal.span {a}) (Ideal.span (G : Set A)) (G.card * n + n + 1)
      (n + 1) (G.card * n + 1) (by omega)
    refine (Ideal.mul_mono_right hle).trans ?_
    rw [Ideal.mul_sup, ← mul_assoc, ← mul_assoc]
    apply sup_le
    · refine (Ideal.mul_mono (hF a haF) (Ideal.pow_right_mono hSJ _)).trans (le_of_eq ?_)
      rw [mul_assoc, ← pow_add, show n + 1 + (G.card * n + n + 1 - (n + 1)) = G.card * n + n + 1 by omega]
    · refine (Ideal.mul_mono (ih hGF) (Ideal.pow_right_mono hSJ _)).trans (le_of_eq ?_)
      rw [mul_assoc, ← pow_add,
        show G.card * n + 1 + (G.card * n + n + 1 - (G.card * n + 1)) = G.card * n + n + 1 by omega]

theorem exists_integral_equation_of_span_mul_pow_le [IsNoetherianRing A] (t x : A) (J : Ideal A) (c : ℕ)
    (h : Ideal.span {x} * J ^ c ≤ Ideal.span {t} * J ^ c) :
    ∃ (m : ℕ) (b : ℕ → A), ∀ y ∈ J ^ c,
      (x ^ m + ∑ i ∈ Finset.range m, b (m - i) * t ^ (1 * (m - i)) * x ^ i) * y = 0 := by
  classical
  have hrange : LinearMap.range (algebraMap A (Module.End A ↥(J ^ c)) x) ≤
      Ideal.span {t} • (⊤ : Submodule A ↥(J ^ c)) := by
    rintro _ ⟨y, rfl⟩
    have hy : x * (y : A) ∈ Ideal.span {t} * J ^ c :=
      h (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self x) y.2)
    obtain ⟨z, hz, hzx⟩ := Ideal.mem_span_singleton_mul.mp hy
    have hyz : (algebraMap A (Module.End A ↥(J ^ c)) x) y = t • (⟨z, hz⟩ : ↥(J ^ c)) := by
      ext
      simp [Module.algebraMap_end_apply, hzx]
    rw [hyz]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self t) Submodule.mem_top
  obtain ⟨p, hmon, -, hcoeff, hp⟩ :=
    LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero A _
      (Ideal.span {t}) hrange
  have hc : ∀ i, ∃ a : A, p.coeff i = a * t ^ (p.natDegree - i) := fun i => by
    have hi := hcoeff i
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hi
    obtain ⟨a, ha⟩ := hi
    exact ⟨a, ha.symm⟩
  choose a ha using hc
  refine ⟨p.natDegree, fun d => a (p.natDegree - d), ?_⟩
  intro y hy
  rw [Polynomial.aeval_algebraMap_apply] at hp
  have hev : Polynomial.aeval x p * y = 0 := by
    have h0 := congrArg (fun g : Module.End A ↥(J ^ c) => ((g ⟨y, hy⟩ : ↥(J ^ c)) : A)) hp
    simpa [Module.algebraMap_end_apply] using h0
  have heq : x ^ p.natDegree + ∑ i ∈ Finset.range p.natDegree,
      a (p.natDegree - (p.natDegree - i)) * t ^ (1 * (p.natDegree - i)) * x ^ i =
      Polynomial.aeval x p := by
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hmon.coeff_natDegree, one_smul,
      add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [one_mul, show p.natDegree - (p.natDegree - i) = i by omega, ha i, smul_eq_mul]
  rw [heq]
  exact hev

private theorem mem_span_of_isIntegral_mk'_aux
    (hloc : ∀ (m : Ideal A) [m.IsMaximal],
      IsDomain (Localization.AtPrime m) ∧ IsIntegrallyClosed (Localization.AtPrime m))
    (a : A) (s : nonZeroDivisors A)
    (hint : IsIntegral A (IsLocalization.mk' (FractionRing A) a s)) :
    a ∈ Ideal.span {(s : A)} := by
  classical
  by_contra hna
  let Q : Ideal A := (Ideal.span {(s : A)}).colon {a}
  have hQ : Q ≠ ⊤ := by
    intro hQt
    apply hna
    have h1 : (1 : A) ∈ Q := hQt ▸ Submodule.mem_top
    rw [Submodule.mem_colon_singleton, one_smul] at h1
    exact h1
  obtain ⟨P, hP, hQP⟩ := Ideal.exists_le_maximal Q hQ
  obtain ⟨hdom, hic⟩ := hloc P
  let R := Localization.AtPrime P
  let L := FractionRing R
  have hne : ∀ y ∈ nonZeroDivisors A, algebraMap A R y ≠ 0 := by
    intro y hy h0
    obtain ⟨c, hc⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl R y).mp h0
    have hc0 : (c : A) = 0 := (mem_nonZeroDivisors_iff.mp hy).1 c (by rw [mul_comm]; exact hc)
    exact (Ideal.mem_primeCompl_iff.mp c.2) (hc0 ▸ P.zero_mem)
  let g : A →+* L := (algebraMap R L).comp (algebraMap A R)
  have hg : ∀ y : nonZeroDivisors A, IsUnit (g y) := by
    intro y
    refine IsUnit.mk0 _ ?_
    intro h0
    apply hne y y.2
    apply IsFractionRing.injective R L
    simpa [g] using h0
  let ψ : FractionRing A →+* L := IsLocalization.lift hg
  have hint' : IsIntegral R (ψ (IsLocalization.mk' (FractionRing A) a s)) :=
    IsIntegral.map_of_comp_eq (algebraMap A R) ψ (IsLocalization.lift_comp hg).symm hint
  obtain ⟨w, hw⟩ := (IsIntegrallyClosed.isIntegral_iff (R := R) (K := L)).mp hint'
  have h1 := (IsLocalization.lift_mk'_spec (M := nonZeroDivisors A) (S := FractionRing A)
    (hg := hg) a (algebraMap R L w) s).mp hw.symm
  have h2 : algebraMap A R a = algebraMap A R s * w := by
    apply IsFractionRing.injective R L
    simpa [g, map_mul] using h1
  obtain ⟨⟨b, u⟩, hbu⟩ := IsLocalization.surj P.primeCompl w
  have h3 : algebraMap A R (a * u) = algebraMap A R (s * b) := by
    rw [map_mul, map_mul, h2, mul_assoc, hbu]
  obtain ⟨v, hv⟩ := (IsLocalization.eq_iff_exists P.primeCompl R).mp h3
  have hmem : (v : A) * u ∈ Q := by
    rw [Submodule.mem_colon_singleton, smul_eq_mul]
    have hva : (v : A) * u * a = (s : A) * (v * b) := by
      calc (v : A) * u * a = v * (a * u) := by ring
        _ = v * (s * b) := hv
        _ = (s : A) * (v * b) := by ring
    rw [hva]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  rcases hP.isPrime.mem_or_mem (hQP hmem) with h | h
  · exact (Ideal.mem_primeCompl_iff.mp v.2) h
  · exact (Ideal.mem_primeCompl_iff.mp u.2) h

theorem dvd_of_dvd_on_charts [IsNoetherianRing A]
    (hloc : ∀ (m : Ideal A) [m.IsMaximal],
      IsDomain (Localization.AtPrime m) ∧ IsIntegrallyClosed (Localization.AtPrime m))
    (t x : A) (ht : t ∈ nonZeroDivisors A) (F : Finset A)
    (hF : ∀ g ∈ F, ∃ n, ∃ r ∈ Ideal.span (F : Set A) ^ n, g ^ n * x = t * r)
    (hfaith : ∀ e : A, (∀ g ∈ F, ∃ k, g ^ k * e = 0) → e = 0) : ∃ y, t * y = x := by
  classical
  choose! nf rf hrf hgx using hF
  set N := F.sup nf with hNdef
  have hN : ∀ g ∈ F, Ideal.span {x} * Ideal.span {g} ^ (N + 1) ≤
      Ideal.span {t} * Ideal.span (F : Set A) ^ (N + 1) := by
    intro g hg
    have hle : nf g ≤ N := Finset.le_sup (f := nf) hg
    have hgJ : g ∈ Ideal.span (F : Set A) := Ideal.subset_span hg
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton, Ideal.span_le,
      Set.singleton_subset_iff, SetLike.mem_coe]
    have hx : x * g ^ (N + 1) = t * (g ^ (N + 1 - nf g) * rf g) := by
      calc x * g ^ (N + 1) = g ^ (N + 1 - nf g) * (g ^ nf g * x) := by
            rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega), mul_comm]
        _ = t * (g ^ (N + 1 - nf g) * rf g) := by rw [hgx g hg]; ring
    rw [hx]
    apply Ideal.mul_mem_mul (Ideal.mem_span_singleton_self t)
    have hm := Ideal.mul_mem_mul (Ideal.pow_mem_pow hgJ (N + 1 - nf g)) (hrf g hg)
    rwa [← pow_add, Nat.sub_add_cancel (by omega)] at hm
  have h2 := span_mul_pow_le_of_forall t x F N hN
  obtain ⟨m, b, hb⟩ :=
    exists_integral_equation_of_span_mul_pow_le t x (Ideal.span (F : Set A)) (F.card * N + 1) h2
  set e := x ^ m + ∑ i ∈ Finset.range m, b (m - i) * t ^ (1 * (m - i)) * x ^ i with he
  have he0 : e = 0 := by
    apply hfaith
    intro g hg
    refine ⟨F.card * N + 1, ?_⟩
    rw [mul_comm]
    exact hb _ (Ideal.pow_mem_pow (Ideal.subset_span hg) _)
  let K := FractionRing A
  let z : K := IsLocalization.mk' K x (⟨t, ht⟩ : nonZeroDivisors A)
  have hzt : algebraMap A K t * z = algebraMap A K x :=
    IsLocalization.mk'_spec' K x (⟨t, ht⟩ : nonZeroDivisors A)
  have hu : IsUnit (algebraMap A K t) := IsLocalization.map_units K (⟨t, ht⟩ : nonZeroDivisors A)
  have hint : IsIntegral A z := by
    refine ⟨Polynomial.X ^ m + ∑ i ∈ Finset.range m, Polynomial.C (b (m - i)) * Polynomial.X ^ i,
      ?_, ?_⟩
    · apply Polynomial.monic_X_pow_add
      rw [Polynomial.degree_lt_iff_coeff_zero]
      intro j hj
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
    · have key : algebraMap A K t ^ m * Polynomial.eval₂ (algebraMap A K) z
          (Polynomial.X ^ m + ∑ i ∈ Finset.range m, Polynomial.C (b (m - i)) * Polynomial.X ^ i) =
          algebraMap A K e := by
        rw [he]
        simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
          Polynomial.eval₂_mul, Polynomial.eval₂_C, map_add, map_sum, map_mul, map_pow, one_mul,
          mul_add, Finset.mul_sum]
        rw [← hzt]
        congr 1
        · rw [mul_pow]
        · refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_range] at hi
          have hm : algebraMap A K t ^ m = algebraMap A K t ^ (m - i) * algebraMap A K t ^ i := by
            rw [← pow_add, Nat.sub_add_cancel hi.le]
          rw [hm]
          ring
      rw [he0, map_zero] at key
      exact (hu.pow m).mul_left_cancel (key.trans (mul_zero _).symm)
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp
    (mem_span_of_isIntegral_mk'_aux hloc x (⟨t, ht⟩ : nonZeroDivisors A) hint)
  exact ⟨y, by rw [mul_comm]; exact hy⟩

theorem algebraMap_integralClosure_surjective
    (hloc : ∀ (m : Ideal A) [m.IsMaximal],
      IsDomain (Localization.AtPrime m) ∧ IsIntegrallyClosed (Localization.AtPrime m)) :
    Function.Surjective (algebraMap A (integralClosure A (FractionRing A))) := by
  intro z
  obtain ⟨⟨a, s⟩, hz⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) (z : FractionRing A)
  have hz' : IsLocalization.mk' (FractionRing A) a s = (z : FractionRing A) := hz
  have hint : IsIntegral A (IsLocalization.mk' (FractionRing A) a s) := by rw [hz']; exact z.2
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (mem_span_of_isIntegral_mk'_aux hloc a s hint)
  refine ⟨b, Subtype.ext ?_⟩
  change algebraMap A (FractionRing A) b = (z : FractionRing A)
  rw [← hz', ← hb, IsLocalization.mk'_mul_cancel_right]

end Desingularization.FunctorialResolution.DivisibilityOnBlowups
