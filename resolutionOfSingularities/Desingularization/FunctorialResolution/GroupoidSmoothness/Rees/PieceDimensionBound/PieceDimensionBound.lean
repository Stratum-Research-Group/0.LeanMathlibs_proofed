import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceDimensionBoundCondition
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.DifferentialRank.DifferentialRank
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.PieceRelativeDimension
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceDimensionBound

open Polynomial Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees AddMonoidAlgebra DifferentialRank PieceRelativeDimension

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

lemma pow_mul_idempotent_eq {e y δ : K} (h : y * e = δ * e) (k : ℕ) : y ^ k * e = δ ^ k * e := by
  induction k with
  | zero => simp
  | succ n ih =>
    calc y ^ (n + 1) * e = y * (y ^ n * e) := by ring
      _ = y * (δ ^ n * e) := by rw [ih]
      _ = δ ^ n * (y * e) := by ring
      _ = δ ^ (n + 1) * e := by rw [h]; ring

lemma exists_pow_sub_mul_idempotent_eq_zero {P 𝔡 : Ideal A} {d : A} {L : ℕ} (hL : 1 ≤ L) (hd : d ∈ 𝔡) {e y : K}
    (h : IsIntegralOverIdeal (P * 𝔡 ^ L) y) (hy : y * e = algebraMap A K (d ^ L) * e) :
    ∃ L', 1 ≤ L' ∧ ∃ z ∈ P * 𝔡 ^ L', algebraMap A K (d ^ L' - z) * e = 0 := by
  obtain ⟨n, a, ha, heq⟩ := h
  refine ⟨L * (n + 1), Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (Nat.succ_ne_zero n)),
    -∑ i ∈ Finset.range (n + 1), a (i + 1) * d ^ (L * (n - i)), ?_, ?_⟩
  · refine (Submodule.neg_mem_iff _).mpr (Submodule.sum_mem _ fun i hi => ?_)
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 : a (i + 1) ∈ P * 𝔡 ^ (L * (i + 1)) := by
      have := ha (i + 1)
      rw [mul_pow, ← pow_mul] at this
      exact Ideal.mul_mono_left (Ideal.pow_le_self (Nat.succ_ne_zero i)) this
    have h2 : d ^ (L * (n - i)) ∈ 𝔡 ^ (L * (n - i)) := Ideal.pow_mem_pow hd _
    have hsplit : L * (n + 1) = L * (i + 1) + L * (n - i) := by rw [← mul_add]; congr 1; omega
    rw [hsplit, pow_add, ← mul_assoc]
    exact Ideal.mul_mem_mul h1 h2
  · have key : ∀ j : ℕ, y ^ j * e = algebraMap A K (d ^ L) ^ j * e := pow_mul_idempotent_eq hy
    have h0 := congrArg (· * e) heq
    simp only [zero_mul, add_mul, Finset.sum_mul] at h0
    rw [key] at h0
    have hterm : ∀ i ∈ Finset.range (n + 1), algebraMap A K (a (i + 1)) * y ^ (n - i) * e =
        algebraMap A K (a (i + 1) * d ^ (L * (n - i))) * e := by
      intro i _
      rw [mul_assoc, key, map_mul, map_pow, map_pow, ← pow_mul]
      ring
    rw [Finset.sum_congr rfl hterm] at h0
    rw [sub_neg_eq_add, map_add, add_mul, pow_mul, map_pow, map_sum, Finset.sum_mul]
    exact h0

end

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

lemma exists_pow_of_isUnit_coordinate (Q : BigradedData A K) {𝔠 IS : Ideal A} (hQ : IsReesData Q 𝔠 IS) {e : K} (he0 : e ∈ Q.piece 0)
    (he : IsIdempotentElem e) {c c' : A} (hc : algebraMap A K c ∈ Q.piece (0 + 1, 0))
    (hc' : algebraMap A K c' ∈ Q.piece (0, 0 + 1)) (hcc : c ∈ 𝔠) (hcc' : c' ∈ 𝔠 * IS)
    (hT : IsUnit (Q.chartParameter (mul_mem_of_mem_degree_zero Q hc he0) (mul_mem_of_mem_degree_zero Q hc' he0))) :
    ∃ L, 1 ≤ L ∧ ∃ z ∈ IS * (𝔠 * (𝔠 * IS)) ^ L, algebraMap A K ((c * c') ^ L - z) * e = 0 := by
  classical
  obtain ⟨U, hU⟩ := hT.exists_right_inv
  set g := Q.generator (mul_mem_of_mem_degree_zero Q hc he0) * Q.generator (mul_mem_of_mem_degree_zero Q hc' he0)
    with hg
  obtain ⟨⟨s, ⟨_, M, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers g) U
  unfold BigradedData.chartParameter at hU
  rw [IsLocalization.Away.invSelf, mul_assoc, ← IsLocalization.mk'_mul, one_mul,
    IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_eq_iff_eq_mul, one_mul,
    IsLocalization.eq_iff_exists (Submonoid.powers g)] at hU
  obtain ⟨⟨_, j, rfl⟩, hj⟩ := hU
  simp only [Submonoid.coe_mul] at hj
  set num := Q.generator (Q.piece_step 0 0 (mul_mem_of_mem_degree_zero Q hc' he0)) *
    Q.generator (mul_mem_of_mem_degree_zero Q hc he0) with hnum
  have E : g ^ j * (num * (s * g)) = g ^ (j + M + 2) := by
    have hj' : g ^ j * (num * s) = g ^ j * (g * g ^ M) := hj
    rw [show j + M + 2 = j + (M + 1) + 1 by omega, pow_succ, pow_add, pow_succ']
    linear_combination g * hj'
  set u := algebraMap A K c
  set v := algebraMap A K c'
  have hgv : ((g : Q.bigradedAlgebra) : AddMonoidAlgebra K (ℕ × ℕ)) = AddMonoidAlgebra.single (1, 1) (u * e * (v * e)) := by
    simp only [hg, Subalgebra.coe_mul, BigradedData.generator, bigradedMonomial, AddMonoidAlgebra.single_mul_single]
    rfl
  have hnumv : ((num : Q.bigradedAlgebra) : AddMonoidAlgebra K (ℕ × ℕ)) = AddMonoidAlgebra.single (2, 0) (v * e * (u * e)) := by
    simp only [hnum, Subalgebra.coe_mul, BigradedData.generator, bigradedMonomial, AddMonoidAlgebra.single_mul_single]
    rfl
  have ht := Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.DifferentialRank.coeff_mem_piece Q (s * g) (M, M + 2)
  generalize s * g = sg at E ht
  have E' := congrArg (fun r : Q.bigradedAlgebra => (r : AddMonoidAlgebra K (ℕ × ℕ)).coeff (j + M + 2, j + M + 2)) E
  simp only [Subalgebra.coe_mul, SubmonoidClass.coe_pow, hgv, hnumv, AddMonoidAlgebra.single_pow] at E'
  rw [← mul_assoc, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (M, M + 2) (fun m' _ => by
      obtain ⟨m1, m2⟩ := m'
      simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.ext_iff]; omega)] at E'
  simp only [Prod.smul_mk, smul_eq_mul, mul_one, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_true] at E'
  set t := (sg : AddMonoidAlgebra K (ℕ × ℕ)).coeff (M, M + 2)
  have hee : e * e = e := he
  have huv : u * e * (v * e) = u * v * e := by linear_combination (u * v) * hee
  have hvu : v * e * (u * e) = u * v * e := by linear_combination (u * v) * hee
  rw [huv, hvu, ← pow_succ, show j + M + 2 = (j + M + 1) + 1 by omega] at E'
  simp only [mul_pow, he.pow_succ_eq] at E'
  
  have huvmem : u * v ∈ Q.piece ((0 + 1, 0) + (0, 0 + 1)) := Q.mul_mem_piece _ _ _ _ hc hc'
  have hpow : ∀ (n : ℕ) {ν : ℕ × ℕ} {x : K}, x ∈ Q.piece ν → x ^ n ∈ Q.piece (n • ν) := by
    intro n ν x hx
    induction n with
    | zero => simpa using Q.one_mem_piece
    | succ n ih => rw [pow_succ, succ_nsmul]; exact Q.mul_mem_piece _ _ _ _ ih hx
  have hy := Q.mul_mem_piece _ _ _ _ (hpow (j + 1) huvmem) ht
  have hint := (Set.ext_iff.mp (hQ.2 _) ((u * v) ^ (j + 1) * t)).mp hy
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk] at hint
  replace hint : IsIntegralOverIdeal (IS * (𝔠 * (𝔠 * IS)) ^ (j + M + 2)) ((u * v) ^ (j + 1) * t) := by
    have key : ∀ I J : Ideal A, I = J → IsIntegralOverIdeal I ((u * v) ^ (j + 1) * t) →
        IsIntegralOverIdeal J ((u * v) ^ (j + 1) * t) := fun I J h hx => h ▸ hx
    exact key _ _ (by ring) hint
  refine exists_pow_sub_mul_idempotent_eq_zero (by omega) (Ideal.mul_mem_mul hcc hcc') hint ?_
  rw [map_pow, map_mul]
  linear_combination E'

end

section

open scoped Pointwise

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

noncomputable def idempotentKernel (A : Type u) [CommRing A] [Algebra A K] (e : K) : Ideal A :=
  RingHom.ker ((algebraMap K (Localization.Away e)).comp (algebraMap A K))

lemma mem_idempotentKernel {e : K} (he : IsIdempotentElem e) {a : A} : a ∈ idempotentKernel A e ↔ algebraMap A K a * e = 0 := by
  rw [idempotentKernel, RingHom.mem_ker, RingHom.comp_apply]
  constructor
  · intro h
    rw [mul_comm]
    exact mul_eq_zero_of_algebraMap_away_eq_zero he h
  · intro h
    have h' := congrArg (algebraMap K (Localization.Away e)) h
    rwa [map_mul, algebraMap_away_idempotent he, mul_one, map_zero] at h'

lemma jetGenerator_not_mem {k : Type u} [Field k] [Algebra k A] {Q : BigradedData A K} {q m : ℕ}
    {κ : powerSubalgebra k Q.baseIdeal q →ₐ[k] A ⧸ Q.baseIdeal ^ m} {J : JetPresentation (powerSubalgebra k Q.baseIdeal q)} {w : Fin J.rank → K}
    (hJ : Q.IsJetBasis q m κ J w) (hIS : Q.baseIdeal ≠ ⊤) (i : Fin J.rank) :
    w i ∉ Q.baseIdeal ^ m • Q.piece (J.degree i) := by
  intro hmem
  obtain ⟨h1, h2, -⟩ := hJ
  have hν := J.degree_le i
  obtain ⟨c, -, huniq⟩ := h2 (J.degree i) hν (w i) (h1 i)
  have hmk : ∀ y : A ⧸ Q.baseIdeal ^ m, Ideal.Quotient.mk _ (quotientLift (Q.baseIdeal ^ m) y) = y :=
    fun y => Function.surjInv_eq _ y
  have mem_of : ∀ (b : A) (x : K), Ideal.Quotient.mk (Q.baseIdeal ^ m) b = 0 → x ∈ Q.piece (J.degree i) →
      b • x ∈ Q.baseIdeal ^ m • Q.piece (J.degree i) :=
    fun b x hb hx => Submodule.smul_mem_smul (Ideal.Quotient.eq_zero_iff_mem.mp hb) hx
  have hw : ∀ j : {j : Fin J.rank // J.degree j = J.degree i}, w j ∈ Q.piece (J.degree i) :=
    fun j => by have := h1 j.1; rwa [j.2] at this
  have e0 := huniq 0 (Submodule.sub_mem _ hmem (Submodule.sum_mem _ fun j _ =>
    mem_of _ _ (by rw [hmk, Pi.zero_apply, map_zero]) (hw j)))
  classical
  let i₀ : {j : Fin J.rank // J.degree j = J.degree i} := ⟨i, rfl⟩
  let c₁ : {j : Fin J.rank // J.degree j = J.degree i} → powerSubalgebra k Q.baseIdeal q :=
    fun j => if j = i₀ then 1 else 0
  have e1 := huniq c₁ (by
    beta_reduce
    have hsum : w i = ∑ j : {j : Fin J.rank // J.degree j = J.degree i}, (if j = i₀ then w i else 0) := by
      rw [Finset.sum_ite_eq' Finset.univ i₀]; simp
    rw [hsum, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hj : j = i₀
    · subst hj
      simp only [c₁, if_true, map_one]
      have : w i - quotientLift (Q.baseIdeal ^ m) 1 • w i = (1 - quotientLift (Q.baseIdeal ^ m) 1) • w i := by
        rw [sub_smul, one_smul]
      rw [this]
      exact mem_of _ _ (by rw [map_sub, hmk, map_one, sub_self]) (h1 i)
    · simp only [c₁, hj, if_false, map_zero, zero_sub]
      exact Submodule.neg_mem _ (mem_of _ _ (by rw [hmk]) (hw j)))
  have h10 : c₁ = 0 := e1.trans e0.symm
  have hone := congrFun h10 i₀
  simp only [c₁, if_true, Pi.zero_apply] at hone
  haveI : Nontrivial (A ⧸ Q.baseIdeal) := Ideal.Quotient.nontrivial_iff.mpr hIS
  have := congrArg Subtype.val hone
  simp at this

lemma sup_idempotentKernel_ne_top {k : Type u} [Field k] [Algebra k A] {Q : BigradedData A K} {q m : ℕ}
    {κ : powerSubalgebra k Q.baseIdeal q →ₐ[k] A ⧸ Q.baseIdeal ^ m} {J : JetPresentation (powerSubalgebra k Q.baseIdeal q)} {w : Fin J.rank → K}
    (hJ : Q.IsJetBasis q m κ J w) (hIS : Q.baseIdeal ≠ ⊤) {e : K} (he : IsIdempotentElem e) (i : Fin J.rank)
    (hwi : w i * e = w i) : Q.baseIdeal ⊔ idempotentKernel A e ≠ ⊤ := by
  intro htop
  have h1 : (1 : A) ∈ Q.baseIdeal ⊔ idempotentKernel A e := htop ▸ Submodule.mem_top
  obtain ⟨s, hs, t, ht, hst⟩ := Submodule.mem_sup.mp h1
  have ht' : algebraMap A K t * e = 0 := (mem_idempotentKernel he).mp ht
  have hts : t • w i = 0 := by
    calc t • w i = algebraMap A K t * (w i * e) := by rw [Algebra.smul_def, hwi]
      _ = 0 := by linear_combination (w i) * ht'
  have hw : w i = s • w i := by
    calc w i = (1 : A) • w i := (one_smul _ _).symm
      _ = (s + t) • w i := by rw [hst]
      _ = s • w i := by rw [add_smul, hts, add_zero]
  have hpow : ∀ n : ℕ, w i = s ^ n • w i := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_smul, ← hw, ← ih]
  apply jetGenerator_not_mem hJ hIS i
  rw [hpow m]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow hs m) (hJ.1 i)

lemma mk_mem_nonZeroDivisors_quotient [IsLocalization (nonZeroDivisors A) K] {e : K} (he : IsIdempotentElem e) {x : A}
    (hx : x ∈ nonZeroDivisors A) : Ideal.Quotient.mk (idempotentKernel A e) x ∈ nonZeroDivisors (A ⧸ idempotentKernel A e) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro z hz
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, mem_idempotentKernel he, map_mul] at hz
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_idempotentKernel he]
  have hu : IsUnit (algebraMap A K x) := IsLocalization.map_units K ⟨x, hx⟩
  have hz' : algebraMap A K x * (algebraMap A K y * e) = 0 := by linear_combination hz
  exact hu.mul_right_eq_zero.mp hz'

lemma exists_chart_of_idempotent [IsNoetherianRing A] [IsLocalization (nonZeroDivisors A) K] (Q : BigradedData A K)
    {𝔠 IS : Ideal A} (hQ : IsReesData Q 𝔠 IS) {e : K} (he0 : e ∈ Q.piece 0) (he : IsIdempotentElem e)
    (hne : IS ⊔ idempotentKernel A e ≠ ⊤) {x₀ : A} (hx₀ : x₀ ∈ 𝔠 * (𝔠 * IS)) (hnzd : x₀ ∈ nonZeroDivisors A) :
    ∃ (c c' : A) (hc : algebraMap A K c ∈ Q.piece (0 + 1, 0)) (hc' : algebraMap A K c' ∈ Q.piece (0, 0 + 1)),
      ¬ IsUnit (Q.chartParameter (mul_mem_of_mem_degree_zero Q hc he0) (mul_mem_of_mem_degree_zero Q hc' he0)) := by
  classical
  obtain ⟨P, hPmax, hle⟩ := Ideal.exists_le_maximal _ hne
  haveI hPprime : P.IsPrime := hPmax.isPrime
  have hISP : IS ≤ P := le_sup_left.trans hle
  have hkerP : idempotentKernel A e ≤ P := le_sup_right.trans hle
  set π := Ideal.Quotient.mk (idempotentKernel A e)
  haveI : (P.map π).IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rw [Ideal.mk_ker]; exact hkerP)
  obtain ⟨G₁, hG₁⟩ := IsNoetherian.noetherian 𝔠
  obtain ⟨G₂, hG₂⟩ := IsNoetherian.noetherian (𝔠 * IS)
  have hspan : Ideal.span (π '' ((G₁ : Set A) * (G₂ : Set A))) = (𝔠 * (𝔠 * IS)).map π := by
    rw [← Ideal.map_span, ← Ideal.span_mul_span']
    rw [show Ideal.span (G₁ : Set A) = 𝔠 from hG₁, show Ideal.span (G₂ : Set A) = 𝔠 * IS from hG₂]
  obtain ⟨d', hd'S, hd'⟩ := Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.DifferentialRank.exists_pow_not_mem_mul_pow
    ((𝔠 * (𝔠 * IS)).map π) (P.map π) (π '' ((G₁ : Set A) * (G₂ : Set A)))
    ((G₁.finite_toSet.mul G₂.finite_toSet).image _) hspan (π x₀) (Ideal.mem_map_of_mem _ hx₀)
    (mk_mem_nonZeroDivisors_quotient he hnzd)
  obtain ⟨_, ⟨c, hcG, c', hc'G, rfl⟩, rfl⟩ := hd'S
  have hcc : c ∈ 𝔠 := hG₁ ▸ Submodule.subset_span hcG
  have hcc' : c' ∈ 𝔠 * IS := hG₂ ▸ Submodule.subset_span hc'G
  have hint : ∀ (I : Ideal A) (x : A), x ∈ I → IsIntegralOverIdeal I (algebraMap A K x) := by
    intro I x hx
    refine ⟨0, fun i => if i = 1 then -x else 0, fun i => ?_, ?_⟩
    · by_cases hi : i = 1
      · subst hi; simpa using I.neg_mem hx
      · simp [hi]
    · simp
  have hc : algebraMap A K c ∈ Q.piece (0 + 1, 0) := by
    have h := (Set.ext_iff.mp (hQ.2 (0 + 1, 0)) (algebraMap A K c)).mpr
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe] at h
    exact h (by simpa using hint _ _ hcc)
  have hc' : algebraMap A K c' ∈ Q.piece (0, 0 + 1) := by
    have h := (Set.ext_iff.mp (hQ.2 (0, 0 + 1)) (algebraMap A K c')).mpr
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe] at h
    exact h (by simpa using hint _ _ hcc')
  refine ⟨c, c', hc, hc', fun hT => ?_⟩
  obtain ⟨L, hL, z, hz, hzero⟩ := exists_pow_of_isUnit_coordinate Q hQ he0 he hc hc' hcc hcc' hT
  apply hd' L hL
  have hker : (c * c') ^ L - z ∈ idempotentKernel A e := (mem_idempotentKernel he).mpr hzero
  have heq : π ((c * c') ^ L) = π z := by
    rw [← sub_eq_zero, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hker
  rw [← map_pow, heq, ← Ideal.map_pow, ← Ideal.map_mul]
  exact Ideal.mem_map_of_mem _ (Ideal.mul_mono_left hISP hz)

end

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceDimensionBound

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Polynomial DifferentialRank PieceRelativeDimension PieceDimensionBound

private lemma minimalPrime_algebraMap_isUnit {A : Type u} [CommRing A] (𝔭 : Ideal A) (h𝔭 : 𝔭 ∈ minimalPrimes A)
    (s : nonZeroDivisors A) : IsUnit (algebraMap A (FractionRing (A ⧸ 𝔭)) s) := by
  haveI : 𝔭.IsPrime := Ideal.IsMinimalPrime.isPrime h𝔭
  rw [IsScalarTower.algebraMap_apply A (A ⧸ 𝔭) (FractionRing (A ⧸ 𝔭)), Ideal.Quotient.algebraMap_eq]
  have hs : Ideal.Quotient.mk 𝔭 (s : A) ∈ nonZeroDivisors (A ⧸ 𝔭) := by
    rw [mem_nonZeroDivisors_iff_ne_zero, Ne, Ideal.Quotient.eq_zero_iff_mem]
    exact fun h => Set.disjoint_left.mp (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes h𝔭) h s.2
  exact IsLocalization.map_units (FractionRing (A ⧸ 𝔭)) (⟨_, hs⟩ : nonZeroDivisors (A ⧸ 𝔭))

private noncomputable def minimalPrimeLift {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]
    [IsLocalization (nonZeroDivisors A) K] (𝔭 : Ideal A) (h𝔭 : 𝔭 ∈ minimalPrimes A) :
    K →ₗ[A] FractionRing (A ⧸ 𝔭) where
  toFun := IsLocalization.lift (M := nonZeroDivisors A) (S := K) (minimalPrime_algebraMap_isUnit 𝔭 h𝔭)
  map_add' := map_add _
  map_smul' a x := by
    simp only [Algebra.smul_def, map_mul, IsLocalization.lift_eq, RingHom.id_apply]

private lemma minimalPrimeLift_apply {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]
    [IsLocalization (nonZeroDivisors A) K] (𝔭 : Ideal A) (h𝔭 : 𝔭 ∈ minimalPrimes A) (x : K) :
    minimalPrimeLift 𝔭 h𝔭 x = IsLocalization.lift (M := nonZeroDivisors A) (S := K) (minimalPrime_algebraMap_isUnit 𝔭 h𝔭) x :=
  rfl

private lemma exists_finset_minimalPrime {k A K : Type u} [Field k] [PerfectField k] [CommRing A] [CommRing K]
    [Algebra A K] [Algebra k A] [Algebra.FiniteType k A] [IsLocalization (nonZeroDivisors A) K]
    (𝔭 : Ideal A) (h𝔭 : 𝔭 ∈ minimalPrimes A) :
    ∃ Y : Finset (FractionRing (A ⧸ 𝔭)), ∀ x : K, (∃ n : ℕ, ∃ a : ℕ → A,
      x ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), algebraMap A K (a (i + 1)) * x ^ (n - i) = 0) →
      minimalPrimeLift 𝔭 h𝔭 x ∈ Submodule.span A (Y : Set (FractionRing (A ⧸ 𝔭))) := by
  classical
  haveI : 𝔭.IsPrime := Ideal.IsMinimalPrime.isPrime h𝔭
  set L := FractionRing (A ⧸ 𝔭)
  let S : Subalgebra k L := (IsScalarTower.toAlgHom k A L).range
  have hS : S.FG := by
    have h : (⊤ : Subalgebra k A).FG := Algebra.FiniteType.out
    have := h.map (IsScalarTower.toAlgHom k A L)
    rwa [Algebra.map_top] at this
  have hmemS : ∀ a : A, algebraMap A L a ∈ S := fun a => ⟨a, rfl⟩
  have hF : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField S := by
    intro z
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A ⧸ 𝔭) z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hxy : ∀ b : A, algebraMap (A ⧸ 𝔭) L (Ideal.Quotient.mk 𝔭 b) = algebraMap A L b := fun b => by
      rw [IsScalarTower.algebraMap_apply A (A ⧸ 𝔭) L, Ideal.Quotient.algebraMap_eq]
    refine ⟨algebraMap A L x, hmemS x, algebraMap A L y, hmemS y, ?_, by rw [hxy, hxy]⟩
    rw [← hxy]
    exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hy
  obtain ⟨Y, -, hY⟩ := Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite.exists_finset_span_integralClosure_of_fg hS hF
  refine ⟨Y, fun x ⟨n, a, hx⟩ => ?_⟩
  set φ := IsLocalization.lift (M := nonZeroDivisors A) (S := K) (minimalPrime_algebraMap_isUnit 𝔭 h𝔭)
  have hφ : ∀ b : A, φ (algebraMap A K b) = algebraMap A L b := fun b => IsLocalization.lift_eq _ _
  let s : ℕ → S := fun i => ⟨algebraMap A L (a (i + 1)), hmemS _⟩
  have hint : IsIntegral S (φ x) := by
    refine ⟨Polynomial.X ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), Polynomial.C (s i) * Polynomial.X ^ (n - i), ?_, ?_⟩
    · apply Polynomial.monic_X_pow_add
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro i hi
      refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) ?_
      exact_mod_cast Nat.lt_succ_of_le (Nat.sub_le n i)
    · have h0 := congrArg φ hx
      simp only [map_add, map_sum, map_mul, map_pow, hφ, map_zero] at h0
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
        Polynomial.eval₂_C]
      exact h0
  have hmem := hY _ hint
  rw [minimalPrimeLift_apply]
  refine Submodule.span_induction (p := fun z _ => z ∈ Submodule.span A (Y : Set L)) (fun z hz => Submodule.subset_span hz)
    (Submodule.zero_mem _) (fun _ _ _ _ h1 h2 => Submodule.add_mem _ h1 h2) ?_ hmem
  intro t z _ hz
  obtain ⟨b, hb⟩ := t.2
  have : t • z = b • z := by
    rw [Subalgebra.smul_def, smul_eq_mul, Algebra.smul_def, ← hb]
    rfl
  rw [this]
  exact Submodule.smul_mem _ _ hz

private lemma submodule_fg_of_forall_integral {k A K : Type u} [Field k] [PerfectField k] [CommRing A] [CommRing K]
    [Algebra A K] [Algebra k A] [Algebra.FiniteType k A] [IsReduced A] [IsLocalization (nonZeroDivisors A) K]
    (N : Submodule A K) (hN : ∀ x ∈ N, ∃ n : ℕ, ∃ a : ℕ → A,
      x ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), algebraMap A K (a (i + 1)) * x ^ (n - i) = 0) : N.FG := by
  classical
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  haveI : Finite (minimalPrimes A) := (minimalPrimes.finite_of_isNoetherianRing A).to_subtype
  haveI : Fintype (minimalPrimes A) := Fintype.ofFinite _
  choose Y hY using fun 𝔭 : minimalPrimes A => exists_finset_minimalPrime (k := k) (K := K) 𝔭.1 𝔭.2
  let Φ : K →ₗ[A] ((𝔭 : minimalPrimes A) → FractionRing (A ⧸ 𝔭.1)) :=
    LinearMap.pi fun 𝔭 => minimalPrimeLift 𝔭.1 𝔭.2
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) x
    have ha : a ∈ sInf (minimalPrimes A) := by
      refine Ideal.mem_sInf.mpr fun {𝔭} h𝔭 => ?_
      have h := congrFun hx ⟨𝔭, h𝔭⟩
      haveI : 𝔭.IsPrime := Ideal.IsMinimalPrime.isPrime h𝔭
      simp only [Φ, LinearMap.pi_apply, minimalPrimeLift_apply, IsLocalization.lift_mk', Pi.zero_apply] at h
      have h' : algebraMap A (FractionRing (A ⧸ 𝔭)) a = 0 := by
        rcases mul_eq_zero.mp h with h | h
        · exact h
        · exact absurd h (Units.ne_zero _)
      rw [IsScalarTower.algebraMap_apply A (A ⧸ 𝔭) (FractionRing (A ⧸ 𝔭)), Ideal.Quotient.algebraMap_eq] at h'
      have h'' := IsFractionRing.injective (A ⧸ 𝔭) (FractionRing (A ⧸ 𝔭)) (h'.trans (map_zero _).symm)
      exact Ideal.Quotient.eq_zero_iff_mem.mp h''
    have ha0 : a = 0 := by
      have : a ∈ (⊥ : Ideal A).radical := by
        rw [← Ideal.sInf_minimalPrimes]
        exact ha
      obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp this
      exact IsReduced.eq_zero a ⟨n, (Ideal.mem_bot.mp hn)⟩
    subst ha0
    exact IsLocalization.mk'_zero _
  apply Submodule.fg_of_fg_map_injective Φ hinj
  let F : Set ((𝔭 : minimalPrimes A) → FractionRing (A ⧸ 𝔭.1)) :=
    ⋃ 𝔭, (LinearMap.single A (fun 𝔭 : minimalPrimes A => FractionRing (A ⧸ 𝔭.1)) 𝔭) '' (Y 𝔭 : Set _)
  have hF : F.Finite := Set.finite_iUnion fun 𝔭 => (Y 𝔭).finite_toSet.image _
  have hle : N.map Φ ≤ Submodule.span A F := by
    rintro _ ⟨x, hx, rfl⟩
    have hsum : Φ x = ∑ 𝔭, LinearMap.single A (fun 𝔭 : minimalPrimes A => FractionRing (A ⧸ 𝔭.1)) 𝔭
        (minimalPrimeLift 𝔭.1 𝔭.2 x) := by
      ext 𝔮
      simp [Φ, Finset.sum_apply, Pi.single_apply]
    rw [hsum]
    refine Submodule.sum_mem _ fun 𝔭 _ => ?_
    have hsub : LinearMap.single A (fun 𝔭 : minimalPrimes A => FractionRing (A ⧸ 𝔭.1)) 𝔭 '' (Y 𝔭 : Set _) ⊆ F :=
      Set.subset_iUnion (fun 𝔭 => LinearMap.single A (fun 𝔭 : minimalPrimes A => FractionRing (A ⧸ 𝔭.1)) 𝔭 '' (Y 𝔭 : Set _)) 𝔭
    refine Submodule.span_mono hsub ?_
    rw [Submodule.span_image]
    exact Submodule.mem_map_of_mem (hY 𝔭 x (hN x hx))
  exact Submodule.FG.of_le (Submodule.fg_span hF) hle

private lemma piece_fg_of_isReesData {k A K : Type u} [Field k] [PerfectField k] [CommRing A] [CommRing K]
    [Algebra A K] [Algebra k A] [Algebra.FiniteType k A] [IsReduced A] [IsLocalization (nonZeroDivisors A) K]
    {Q : BigradedData A K} {𝔠 IS : Ideal A} (hQ : IsReesData Q 𝔠 IS) (ν : ℕ × ℕ) : (Q.piece ν).FG := by
  apply submodule_fg_of_forall_integral (k := k)
  intro x hx
  have hx' : x ∈ (Q.piece ν : Set K) := hx
  unfold IsReesData at hQ
  rw [hQ.2 ν] at hx'
  obtain ⟨n, a, -, h⟩ := hx'
  exact ⟨n, a, h⟩

private lemma bigradedAlgebra_fg_of_pieces {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]
    (Q : BigradedData A K) {n : ℕ} (hP : Q.IsPresentedInDegree n) (hfg : ∀ ν, (Q.piece ν).FG) :
    Q.bigradedAlgebra.FG := by
  classical
  choose G hG using hfg
  let S : Finset (ℕ × ℕ) := (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun ν => ν.1 + ν.2 ≤ n)
  let T : Finset (AddMonoidAlgebra K (ℕ × ℕ)) := S.biUnion fun ν => (G ν).image (bigradedMonomial ν)
  have hT : ∀ ν, ν.1 + ν.2 ≤ n → ∀ g ∈ G ν, bigradedMonomial ν g ∈ T := by
    intro ν hν g hg
    simp only [T, S, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨ν, ⟨⟨by omega, by omega⟩, hν⟩, g, hg, rfl⟩
  have hT' : ∀ f ∈ T, ∃ ν : ℕ × ℕ, ν.1 + ν.2 ≤ n ∧ ∃ g ∈ G ν, f = bigradedMonomial ν g := by
    intro f hf
    simp only [T, S, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at hf
    obtain ⟨ν, ⟨-, hν⟩, g, hg, rfl⟩ := hf
    exact ⟨ν, hν, g, hg, rfl⟩
  clear_value T
  refine ⟨T, ?_⟩
  unfold BigradedData.IsPresentedInDegree at hP
  rw [← hP.1]
  apply le_antisymm
  · apply Algebra.adjoin_le
    intro f hf
    obtain ⟨ν, hν, g, hg, rfl⟩ := hT' f hf
    apply Algebra.subset_adjoin
    exact ⟨ν, g, (hG ν) ▸ Submodule.subset_span hg, hν, rfl⟩
  · apply Algebra.adjoin_le
    rintro f ⟨ν, x, hx, hν, rfl⟩
    rw [← hG ν] at hx
    have key : ∀ y ∈ Submodule.span A (G ν : Set K),
        bigradedMonomial ν y ∈ Algebra.adjoin A (T : Set (AddMonoidAlgebra K (ℕ × ℕ))) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem g hg => exact Algebra.subset_adjoin (hT ν hν g hg)
      | zero => simp [bigradedMonomial]
      | add x y _ _ hx hy =>
        rw [bigradedMonomial, AddMonoidAlgebra.single_add]
        exact Subalgebra.add_mem _ hx hy
      | smul a x _ hx =>
        have : bigradedMonomial ν (a • x) = a • bigradedMonomial ν x := by
          unfold bigradedMonomial
          first
            | exact (AddMonoidAlgebra.smul_single a ν x).symm
            | exact (Finsupp.smul_single a ν x).symm
            | simp
        rw [this]
        exact Subalgebra.smul_mem _ hx a
    exact key x hx

private lemma chart_kaehler_finite {k A K : Type u} [Field k] [PerfectField k] [CommRing A] [CommRing K]
    [Algebra A K] [Algebra k A] [Algebra.FiniteType k A] [IsReduced A] [IsLocalization (nonZeroDivisors A) K]
    {Q : BigradedData A K} {𝔠 IS : Ideal A} (hQ : IsReesData Q 𝔠 IS) {N : ℕ} (hP : Q.IsPresentedInDegree N)
    {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1))
    (ι : k →+* Q.Chart h₁ h₂)
    (hι : ι = (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂)).comp
      ((algebraMap A Q.bigradedAlgebra).comp (algebraMap k A))) :
    letI := polynomialAlgebraOf ι (Q.chartParameter h₁ h₂)
    Module.Finite (Q.Chart h₁ h₂) Ω[Q.Chart h₁ h₂⁄Polynomial k] := by
  letI := polynomialAlgebraOf ι (Q.chartParameter h₁ h₂)
  have hR : Q.bigradedAlgebra.FG := bigradedAlgebra_fg_of_pieces Q hP (piece_fg_of_isReesData (k := k) hQ)
  have h1 : (algebraMap k A).FiniteType := RingHom.finiteType_algebraMap.mpr inferInstance
  have h2 : (algebraMap A Q.bigradedAlgebra).FiniteType :=
    RingHom.finiteType_algebraMap.mpr ((Subalgebra.fg_iff_finiteType _).mp hR)
  have h3 : (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂)).FiniteType := by
    apply RingHom.finiteType_algebraMap.mpr
    unfold BigradedData.Chart
    infer_instance
  have hcomp : ((algebraMap (Polynomial k) (Q.Chart h₁ h₂)).comp Polynomial.C).FiniteType := by
    have hC : (algebraMap (Polynomial k) (Q.Chart h₁ h₂)).comp Polynomial.C = ι := by
      ext c
      simp [PieceRelativeDimension.polynomialAlgebraOf, RingHom.algebraMap_toAlgebra]
    rw [hC, hι]
    exact h3.comp (h2.comp h1)
  haveI : Algebra.FiniteType (Polynomial k) (Q.Chart h₁ h₂) :=
    RingHom.finiteType_algebraMap.mp (RingHom.FiniteType.of_comp_finiteType hcomp)
  infer_instance

private lemma single_mul_eq_zero_shift {K : Type u} [CommRing K] {ν ν' : ℕ × ℕ} {y y' : K}
    {s : AddMonoidAlgebra K (ℕ × ℕ)} (h : AddMonoidAlgebra.single ν y * s = 0) (hy : y = y') :
    AddMonoidAlgebra.single ν' y' * s = 0 := by
  subst hy
  apply AddMonoidAlgebra.coeff_injective
  ext μ
  by_cases hμ : ∃ d, ν' + d = μ
  · obtain ⟨d, rfl⟩ := hμ
    rw [AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (m₂ := d) (fun m' _ => add_right_inj ν')]
    have h' := congrArg (fun x => x.coeff (ν + d)) h
    rw [AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (m₂ := d) (fun m' _ => add_right_inj ν)] at h'
    simpa using h'
  · simp only [not_exists] at hμ
    rw [AddMonoidAlgebra.coeff_single_mul_of_forall_add_ne _ _ hμ]
    simp

private lemma isIntegralOverIdeal_algebraMap_mul {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]
    {I J : Ideal A} {y : K} (hy : IsIntegralOverIdeal I y) {r : A} (hr : r ∈ J) :
    IsIntegralOverIdeal (I * J) (algebraMap A K r * y) := by
  obtain ⟨N, b, hb, hy⟩ := hy
  refine ⟨N, fun i => r ^ i * b i, fun i => ?_, ?_⟩
  · show r ^ i * b i ∈ (I * J) ^ i
    rw [mul_pow, mul_comm (r ^ i)]
    exact Ideal.mul_mem_mul (hb i) (Ideal.pow_mem_pow hr i)
  · have key : ∑ i ∈ Finset.range (N + 1), algebraMap A K (r ^ (i + 1) * b (i + 1)) * (algebraMap A K r * y) ^ (N - i)
        = algebraMap A K r ^ (N + 1) * ∑ i ∈ Finset.range (N + 1), algebraMap A K (b (i + 1)) * y ^ (N - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hiN : i + 1 + (N - i) = N + 1 := by
        have := Finset.mem_range.1 hi
        omega
      rw [map_mul, map_pow, mul_pow, ← hiN, pow_add]
      ring
    rw [key, mul_pow, ← mul_add, hy, mul_zero]

private lemma chart_isLocalization {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : BigradedData A K)
    {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) :
    IsLocalization.Away (Q.generator h₁ * Q.generator h₂) (Q.Chart h₁ h₂) := by
  unfold BigradedData.Chart
  infer_instance

private lemma chartParameter_eq {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : BigradedData A K)
    {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) :
    haveI := chart_isLocalization Q h₁ h₂
    Q.chartParameter h₁ h₂ = algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂)
        (Q.generator (Q.piece_step 0 n' h₂) * Q.generator h₁) *
      IsLocalization.Away.invSelf (S := Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂) := by
  unfold BigradedData.chartParameter
  rfl

private lemma coe_generator {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : BigradedData A K)
    {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) :
    ((Q.generator hx : Q.bigradedAlgebra) : AddMonoidAlgebra K (ℕ × ℕ)) = AddMonoidAlgebra.single ν x := rfl

private lemma chartParameter_mem_nonZeroDivisors {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]
    (Q : BigradedData A K) {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) :
    Q.chartParameter h₁ h₂ ∈ nonZeroDivisors (Q.Chart h₁ h₂) := by
  haveI := chart_isLocalization Q h₁ h₂
  set u := Q.generator h₁ * Q.generator h₂ with hu
  set num := Q.generator (Q.piece_step 0 n' h₂) * Q.generator h₁ with hnum
  have hT := chartParameter_eq Q h₁ h₂
  suffices hright : ∀ z : Q.Chart h₁ h₂, z * Q.chartParameter h₁ h₂ = 0 → z = 0 from
    mem_nonZeroDivisors_iff.2 ⟨fun z hz => hright z (by rw [mul_comm]; exact hz), hright⟩
  intro z hz
  obtain ⟨⟨s, v⟩, hsv⟩ := IsLocalization.surj (Submonoid.powers u) z
  simp only at hsv
  have hzn : z * algebraMap _ (Q.Chart h₁ h₂) num = 0 := by
    calc z * algebraMap _ (Q.Chart h₁ h₂) num
        = z * Q.chartParameter h₁ h₂ * algebraMap _ (Q.Chart h₁ h₂) u := by
          rw [hT, mul_assoc z, mul_assoc, mul_comm (IsLocalization.Away.invSelf _),
            IsLocalization.Away.mul_invSelf, mul_one]
      _ = 0 := by rw [hz, zero_mul]
  have h1 : algebraMap _ (Q.Chart h₁ h₂) (s * num) = 0 := by
    rw [map_mul, ← hsv, mul_right_comm, hzn, zero_mul]
  obtain ⟨⟨_, N, rfl⟩, hN⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers u) _ _).1 h1
  simp only at hN
  have h2 : u ^ (N + 1) * s = 0 := by
    apply Subtype.ext
    have hN' := congrArg Subtype.val hN
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, ZeroMemClass.coe_zero, hu, hnum, coe_generator,
      AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_pow] at hN' ⊢
    rw [mul_comm (↑s : AddMonoidAlgebra K (ℕ × ℕ)), ← mul_assoc, AddMonoidAlgebra.single_mul_single] at hN'
    exact single_mul_eq_zero_shift hN' (by ring)
  have h3 : algebraMap _ (Q.Chart h₁ h₂) s = 0 :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers u) _ _).2 ⟨⟨u ^ (N + 1), N + 1, rfl⟩, h2⟩
  rw [← hsv] at h3
  obtain ⟨v, j, rfl⟩ := v
  simp only at h3
  rw [map_pow] at h3
  exact ((IsLocalization.Away.algebraMap_isUnit u).pow j).mul_left_eq_zero.1 h3

private lemma algebraMap_mem_span_chartParameter {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]
    (Q : BigradedData A K) {𝔠 IS : Ideal A} (hQ : IsReesData Q 𝔠 IS) {x₁ x₂ : K}
    (h₁ : x₁ ∈ Q.piece (0 + 1, 0)) (h₂ : x₂ ∈ Q.piece (0, 0 + 1)) {r : A} (hr : r ∈ IS) :
    algebraMap A (Q.Chart h₁ h₂) r ∈ Ideal.span {Q.chartParameter h₁ h₂} := by
  haveI := chart_isLocalization Q h₁ h₂
  have hZ : algebraMap A K r * x₁ ∈ Q.piece (0, 0 + 1) := by
    have hx : IsIntegralOverIdeal (𝔠 ^ ((0 + 1, 0) : ℕ × ℕ).1 * IS ^ ((0 + 1, 0) : ℕ × ℕ).2) x₁ := by
      have : x₁ ∈ (↑(Q.piece (0 + 1, 0)) : Set K) := h₁
      rw [hQ.2] at this
      simpa using this
    have hx' := isIntegralOverIdeal_algebraMap_mul hx hr
    have : algebraMap A K r * x₁ ∈ (↑(Q.piece (0, 0 + 1)) : Set K) := by
      rw [hQ.2]
      simpa using hx'
    exact this
  set u := Q.generator h₁ * Q.generator h₂ with hu
  set num := Q.generator (Q.piece_step 0 0 h₂) * Q.generator h₁ with hnum
  have key : algebraMap A Q.bigradedAlgebra r * u ^ 2 = num * Q.generator hZ * Q.generator h₂ := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, hu, hnum, coe_generator, Subalgebra.coe_algebraMap,
      AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.single_pow]
    congr 1
    ring
  rw [Ideal.mem_span_singleton']
  refine ⟨algebraMap _ (Q.Chart h₁ h₂) (Q.generator hZ * Q.generator h₂) *
    IsLocalization.Away.invSelf (S := Q.Chart h₁ h₂) u, ?_⟩
  have hinv := IsLocalization.Away.mul_invSelf (S := Q.Chart h₁ h₂) u
  rw [chartParameter_eq Q h₁ h₂, IsScalarTower.algebraMap_apply A Q.bigradedAlgebra (Q.Chart h₁ h₂) r]
  calc algebraMap _ (Q.Chart h₁ h₂) (Q.generator hZ * Q.generator h₂) * IsLocalization.Away.invSelf u *
        (algebraMap _ (Q.Chart h₁ h₂) num * IsLocalization.Away.invSelf u)
      = algebraMap _ (Q.Chart h₁ h₂) (num * Q.generator hZ * Q.generator h₂) *
          IsLocalization.Away.invSelf u ^ 2 := by
        simp only [map_mul]; ring
    _ = algebraMap _ (Q.Chart h₁ h₂) (algebraMap A Q.bigradedAlgebra r) *
          (algebraMap _ (Q.Chart h₁ h₂) u * IsLocalization.Away.invSelf u) ^ 2 := by
        rw [← key, map_mul, map_pow]; ring
    _ = _ := by rw [hinv, one_pow, mul_one]

private theorem relDim_aux (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (A K : Type u) [CommRing A] [CommRing K] [Algebra A K] [Algebra k A] [Algebra.FiniteType k A] [IsReduced A]
    [IsLocalization (nonZeroDivisors A) K] (Q : BigradedData A K) (𝔞 : Ideal A) (a b e m d : ℕ) (t : Fin d → A)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hQ : IsReesData Q (𝔞 ^ a * Q.baseIdeal ^ b) Q.baseIdeal) (hP : Q.baseIdeal.IsPrime)
    (hsm : Algebra.Smooth k (A ⧸ Q.baseIdeal))
    (het : (MvPolynomial.aeval (R := k) fun i => (Ideal.Quotient.mk Q.baseIdeal) (t i)).Etale)
    (hm : 1 ≤ m) (hme : m ≤ p ^ e) (hf : ∃ f ∈ 𝔞, f ∈ nonZeroDivisors A)
    (hg : ∃ g ∈ Q.baseIdeal, g ∈ nonZeroDivisors A)
    (κ : powerSubalgebra k Q.baseIdeal (p ^ e) →ₐ[k] A ⧸ Q.baseIdeal ^ m)
    (J : JetPresentation (powerSubalgebra k Q.baseIdeal (p ^ e))) (w : Fin J.rank → K)
    (hJ : Q.IsJetBasis (p ^ e) m κ J w) (hpres : Q.IsPresentedInDegree J.degreeBound) (hdeg : 1 ≤ J.degreeBound)
    (ei : K) (D : ℕ) (hei0 : ei ∈ Q.piece 0) (heid : IsIdempotentElem ei) (hwi : ∃ i, w i * ei = w i)
    (hdim : ∀ Qe : BigradedData A (Localization.Away ei), IsRestriction Q ei Qe → HasRelativeDimension k Qe D) :
    D ≤ J.rank + d := by
  classical
  have hIS : Q.baseIdeal ≠ ⊤ := hP.ne_top
  obtain ⟨i, hi⟩ := hwi
  have hne : Q.baseIdeal ⊔ idempotentKernel A ei ≠ ⊤ := sup_idempotentKernel_ne_top hJ hIS heid i hi
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨f, hf𝔞, hfnz⟩ := hf
  obtain ⟨g, hgIS, hgnz⟩ := hg
  have hy : f ^ a * g ^ b ∈ 𝔞 ^ a * Q.baseIdeal ^ b :=
    Ideal.mul_mem_mul (Ideal.pow_mem_pow hf𝔞 a) (Ideal.pow_mem_pow hgIS b)
  have hx₀ : (f ^ a * g ^ b) * ((f ^ a * g ^ b) * g) ∈
      (𝔞 ^ a * Q.baseIdeal ^ b) * ((𝔞 ^ a * Q.baseIdeal ^ b) * Q.baseIdeal) :=
    Ideal.mul_mem_mul hy (Ideal.mul_mem_mul hy hgIS)
  have hynz : f ^ a * g ^ b ∈ nonZeroDivisors A := mul_mem (pow_mem hfnz a) (pow_mem hgnz b)
  obtain ⟨c, c', hc, hc', hT⟩ :=
    exists_chart_of_idempotent Q hQ hei0 heid hne hx₀ (mul_mem hynz (mul_mem hynz hgnz))
  set x₁ := algebraMap A K c * ei with hx₁
  set x₂ := algebraMap A K c' * ei with hx₂
  have h₁ : x₁ ∈ Q.piece (0 + 1, 0) := mul_mem_of_mem_degree_zero Q hc hei0
  have h₂ : x₂ ∈ Q.piece (0, 0 + 1) := mul_mem_of_mem_degree_zero Q hc' hei0
  
  have hR := restrictToIdempotent_isRestriction Q ei
  have hy₁ := restrict_mem hR _ _ hc
  have hy₂ := restrict_mem hR _ _ hc'
  have hsmQe := (relativeDimension_iff k _ D).1 (hdim _ hR) 0 0 _ _ hy₁ hy₂
  have hsmQ := (isSmoothOfRelativeDimension_restrict k Q hei0 heid _ hR hc hc' hy₁ hy₂).2 hsmQe
  haveI := chart_isLocalization Q h₁ h₂
  let ιk : k →+* Q.Chart h₁ h₂ := (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂)).comp
    ((algebraMap A Q.bigradedAlgebra).comp (algebraMap k A))
  letI iKC : Algebra k (Q.Chart h₁ h₂) := ιk.toAlgebra
  haveI : IsScalarTower k A (Q.Chart h₁ h₂) := IsScalarTower.of_algebraMap_eq (fun x =>
    (IsScalarTower.algebraMap_apply A Q.bigradedAlgebra (Q.Chart h₁ h₂) (algebraMap k A x)).symm)
  letI iPC : Algebra k[X] (Q.Chart h₁ h₂) := polynomialAlgebraOf ιk (Q.chartParameter h₁ h₂)
  haveI : IsScalarTower k k[X] (Q.Chart h₁ h₂) :=
    IsScalarTower.of_algebraMap_eq (fun x => (Polynomial.eval₂_C ιk (Q.chartParameter h₁ h₂)).symm)
  haveI : SMulCommClass k[X] A (Q.Chart h₁ h₂) := ⟨fun p r z => by simp only [Algebra.smul_def]; ring⟩
  have hX : algebraMap k[X] (Q.Chart h₁ h₂) X = Q.chartParameter h₁ h₂ := Polynomial.eval₂_X ιk _
  haveI hfin : Module.Finite (Q.Chart h₁ h₂) Ω[Q.Chart h₁ h₂⁄k[X]] := chart_kaehler_finite (k := k) hQ hpres h₁ h₂ ιk rfl
  have hIST : ∀ r ∈ Q.baseIdeal, algebraMap A (Q.Chart h₁ h₂) r ∈ Ideal.span {Q.chartParameter h₁ h₂} :=
    fun r hr => algebraMap_mem_span_chartParameter Q hQ h₁ h₂ hr
  let gen : Fin J.rank ⊕ Fin d → Q.Chart h₁ h₂ :=
    Sum.elim (fun l => algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator (hJ.1 l)))
      (fun j => algebraMap A (Q.Chart h₁ h₂) (t j))
  let N' : Submodule (Q.Chart h₁ h₂) Ω[Q.Chart h₁ h₂⁄k[X]] :=
    Submodule.span (Q.Chart h₁ h₂) (Set.range fun j => KaehlerDifferential.D k[X] (Q.Chart h₁ h₂) (gen j)) ⊔
      Ideal.span {Q.chartParameter h₁ h₂} • (⊤ : Submodule (Q.Chart h₁ h₂) Ω[Q.Chart h₁ h₂⁄k[X]])
  have hspan : ⊤ ≤ N' := by
    have hAll := kaehlerD_mem_of_generators (k := k) (C := Q.Chart h₁ h₂) Q hJ hpres (by omega)
      (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂))
      (fun r => (IsScalarTower.algebraMap_apply A Q.bigradedAlgebra (Q.Chart h₁ h₂) r).symm) hX hIST N' le_sup_right
      (fun l => Submodule.mem_sup_left (Submodule.subset_span (Set.mem_range.2 ⟨Sum.inl l, rfl⟩)))
      (kaehlerD_algebraMap_mem (k := k) (C := Q.Chart h₁ h₂) Q.baseIdeal t het hX hIST N' le_sup_right
        (fun j => Submodule.mem_sup_left (Submodule.subset_span (Set.mem_range.2 ⟨Sum.inr j, rfl⟩))))
      (Q.generator h₁ * Q.generator h₂) (IsLocalization.Away.algebraMap_isUnit _) (fun z => by
        obtain ⟨⟨s, v⟩, hsv⟩ := IsLocalization.surj (Submonoid.powers (Q.generator h₁ * Q.generator h₂)) z
        obtain ⟨v, j, rfl⟩ := v
        exact ⟨s, j, by simpa [map_pow] using hsv⟩)
    rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
    rintro _ ⟨z, rfl⟩
    exact hAll z
  obtain ⟨P, hPle⟩ := exists_fibre_rank_le (k := k) (C := Q.Chart h₁ h₂) hX
    (chartParameter_mem_nonZeroDivisors Q h₁ h₂) hT gen hspan
  have hI : (inferInstance : Algebra k[X] (Localization.Away (Q.chartParameter h₁ h₂))) =
      polynomialAlgebraOf (fieldMapAway k Q h₁ h₂) (coordinateAway Q h₁ h₂) := by
    apply Algebra.algebra_ext
    intro r
    rw [IsScalarTower.algebraMap_apply k[X] (Q.Chart h₁ h₂) (Localization.Away (Q.chartParameter h₁ h₂)) r]
    show _ = Polynomial.eval₂RingHom (fieldMapAway k Q h₁ h₂) (coordinateAway Q h₁ h₂) r
    suffices hh : (algebraMap (Q.Chart h₁ h₂) (Localization.Away (Q.chartParameter h₁ h₂))).comp
        (algebraMap k[X] (Q.Chart h₁ h₂)) = Polynomial.eval₂RingHom (fieldMapAway k Q h₁ h₂) (coordinateAway Q h₁ h₂) from
      RingHom.congr_fun hh r
    refine Polynomial.ringHom_ext (fun c0 => ?_) ?_
    · rw [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, fieldMapAway_apply, algebraMap_away_eq]
      exact congrArg _ (Polynomial.eval₂_C ιk _)
    · rw [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, hX]
  have hsm2 : IsSmoothOfRelativeDimension D k[X] (Localization.Away (Q.chartParameter h₁ h₂)) inferInstance := by
    rw [hI]
    exact hsmQ
  unfold IsSmoothOfRelativeDimension at hsm2
  obtain ⟨-, hrank⟩ := hsm2
  rw [hrank P] at hPle
  simpa using hPle

theorem relativeDimension_of_piece_le : Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.RelativeDimensionOfPieceLe.{u} := by
  unfold RelativeDimensionOfPieceLe
  intro k _ p _ _ _ A K _ _ _ _ _ _ _ Q 𝔞 a b e m d t ha hb hQ hP hsm het hm hme hf hg κ J w hJ hpres hdeg ei D hei0 heid hwi hdim
  exact relDim_aux k p A K Q 𝔞 a b e m d t ha hb hQ hP hsm het hm hme hf hg κ J w hJ hpres hdeg ei D hei0 heid hwi hdim

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees
