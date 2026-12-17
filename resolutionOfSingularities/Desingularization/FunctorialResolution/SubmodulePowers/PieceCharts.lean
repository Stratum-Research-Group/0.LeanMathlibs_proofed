import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.DifferentialRank.DifferentialRank
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ExceptionalGenerator
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceDimensionBound.PieceDimensionBound
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.BigradedReesAlgebra
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.SubmodulePowers.AbsorptionByPowers
namespace Desingularization.FunctorialResolution.SubmodulePowers.PieceCharts
universe u

section

open AddMonoidAlgebra
open scoped Pointwise

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

private lemma isIntegralOverSubmodule_self {N : Submodule A K} {x : K} (hx : x ∈ N) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule N x := by
  refine ⟨0, fun i => if i = 1 then -x else 0, fun i => ?_, by simp⟩
  show (if i = 1 then -x else 0) ∈ N ^ i
  split_ifs with h
  · subst h; rw [pow_one]; exact neg_mem hx
  · exact zero_mem _

private lemma isIntegralOverSubmodule_mul {I J : Submodule A K} {s t : K} (hs : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule I s) (ht : t ∈ J) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule (I * J) (t * s) := by
  obtain ⟨n, a, ha, he⟩ := hs
  refine ⟨n, fun i => a i * t ^ i, fun i => ?_, ?_⟩
  · rw [mul_pow]; exact Submodule.mul_mem_mul (ha i) (Submodule.pow_mem_pow J ht i)
  · have key : ∀ i ∈ Finset.range (n + 1),
        a (i + 1) * t ^ (i + 1) * (t * s) ^ (n - i) = t ^ (n + 1) * (a (i + 1) * s ^ (n - i)) := by
      intro i hi
      have hi' : i + 1 + (n - i) = n + 1 := by have := Finset.mem_range.1 hi; omega
      rw [mul_pow, ← hi', pow_add]; ring
    rw [Finset.sum_congr rfl key, ← Finset.mul_sum, mul_pow, ← mul_add, he, mul_zero]

private lemma exists_pow_sub_mul_eq_zero {P N : Submodule A K} (hP : P ≤ 1) {d : K} {L : ℕ} (hL : 1 ≤ L) (hd : d ∈ N)
    {e y : K} (h : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule (P * N ^ L) y) (hy : y * e = d ^ L * e) :
    ∃ L', 1 ≤ L' ∧ ∃ z ∈ P * N ^ L', (d ^ L' - z) * e = 0 := by
  obtain ⟨n, a, ha, he⟩ := h
  refine ⟨L * (n + 1), by nlinarith, -∑ i ∈ Finset.range (n + 1), a (i + 1) * d ^ (L * (n - i)), ?_, ?_⟩
  · refine neg_mem (Submodule.sum_mem _ fun i hi => ?_)
    have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have h1 : a (i + 1) ∈ P * N ^ (L * (i + 1)) := by
      have := ha (i + 1)
      rw [mul_pow, ← pow_mul] at this
      have hPi : P ^ (i + 1) ≤ P := by
        calc P ^ (i + 1) = P * P ^ i := pow_succ' _ _
          _ ≤ P * 1 ^ i := mul_le_mul' le_rfl (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.pow_le_pow_of_le hP i)
          _ = P := by rw [one_pow, mul_one]
      exact (mul_le_mul' hPi le_rfl : P ^ (i + 1) * N ^ (L * (i + 1)) ≤ P * N ^ (L * (i + 1))) this
    have h2 : d ^ (L * (n - i)) ∈ N ^ (L * (n - i)) := Submodule.pow_mem_pow N hd _
    have e : L * (n + 1) = L * (i + 1) + L * (n - i) := by
      rw [← mul_add]; congr 1; omega
    rw [e, pow_add, ← mul_assoc]
    exact Submodule.mul_mem_mul h1 h2
  · have hk := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceDimensionBound.pow_mul_idempotent_eq hy
    have e0 := congrArg (· * e) he
    simp only [zero_mul, add_mul, Finset.sum_mul] at e0
    rw [hk] at e0
    have e1 : ∀ i ∈ Finset.range (n + 1), a (i + 1) * y ^ (n - i) * e = a (i + 1) * d ^ (L * (n - i)) * e := by
      intro i _
      rw [mul_assoc, hk, ← pow_mul, mul_assoc]
    rw [Finset.sum_congr rfl e1] at e0
    rw [sub_neg_eq_add, add_mul, Finset.sum_mul, pow_mul]
    exact e0

private lemma exists_pow_sub_mul_eq_zero_of_unit_chart (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) {𝔈 : Submodule A K} {IS : Ideal A} (hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS) {e : K}
    (he : IsIdempotentElem e) {x y : K} (hx : x ∈ 𝔈) (hy : y ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)
    (h₁ : x * e ∈ Q.piece (0 + 1, 0)) (h₂ : y * e ∈ Q.piece (0, 0 + 1)) (hT : IsUnit (Q.chartParameter h₁ h₂)) :
    ∃ L, 1 ≤ L ∧ ∃ z ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS * (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) ^ L, ((x * y) ^ L - z) * e = 0 := by
  classical
  obtain ⟨z, hz⟩ := hT.exists_right_inv
  obtain ⟨⟨s, ⟨_, j, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective
    (Submonoid.powers (Q.generator h₁ * Q.generator h₂)) z
  have h1 := IsLocalization.Away.mul_invSelf (S := Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂)
  have h2 := IsLocalization.mk'_spec (Q.Chart h₁ h₂) s
    (⟨(Q.generator h₁ * Q.generator h₂) ^ j, j, rfl⟩ : Submonoid.powers (Q.generator h₁ * Q.generator h₂))
  rw [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.rees_chart_exceptionalGenerator_eq] at hz
  simp only [map_pow] at h2
  have e1 : algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator (Q.piece_step 0 0 h₂) * Q.generator h₁ * s) =
      algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) ((Q.generator h₁ * Q.generator h₂) ^ (j + 1)) := by
    rw [map_mul _ (Q.generator (Q.piece_step 0 0 h₂) * Q.generator h₁) s, map_pow]
    linear_combination (-(algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator (Q.piece_step 0 0 h₂) * Q.generator h₁))) * h2 +
      (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂)) ^ j *
        (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂)) * hz -
      (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂)) ^ j *
        (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator (Q.piece_step 0 0 h₂) * Q.generator h₁)) *
        (IsLocalization.mk' (Q.Chart h₁ h₂) s
          (⟨(Q.generator h₁ * Q.generator h₂) ^ j, j, rfl⟩ : Submonoid.powers (Q.generator h₁ * Q.generator h₂))) * h1
  obtain ⟨⟨_, M, rfl⟩, hM⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers (Q.generator h₁ * Q.generator h₂))
    (Q.Chart h₁ h₂)).1 e1
  have hK := congrArg (fun t : Q.bigradedAlgebra => (t : AddMonoidAlgebra K (ℕ × ℕ)).coeff (M + j + 1, M + j + 1)) hM
  simp only [Subalgebra.coe_mul, SubmonoidClass.coe_pow, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.coe_reesMonomial] at hK
  simp only [single_mul_single, single_pow, ← pow_add] at hK
  have hdd : x * y ∈ 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) := Submodule.mul_mem_mul hx hy
  rw [← mul_assoc, single_mul_single] at hK
  have eR : M • ((0 + 1, 0) + (0, 0 + 1)) + (j + 1) • ((0 + 1, 0) + (0, 0 + 1)) =
      ((M + j + 1, M + j + 1) : ℕ × ℕ) := by ext <;> simp <;> ring
  have eL : M • ((0 + 1, 0) + (0, 0 + 1)) + ((0 + 1, 0) + (0 + 1, 0)) = ((M + 2, M) : ℕ × ℕ) := by
    ext <;> simp
  rw [eL, eR, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at hK
  have hγ : x * e * (y * e) = e * (x * y) := by linear_combination (x * y) * he.eq
  have hγ' : y * e * (x * e) = e * (x * y) := by rw [mul_comm]; exact hγ
  have hpe : ∀ (w : K) (k : ℕ), (e * w) ^ k * e = w ^ k * e := fun w k => by
    rw [mul_pow, mul_comm (e ^ k), mul_assoc, ← pow_succ, he.pow_succ_eq]
  rw [hγ, hγ'] at hK
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [coeff_single_mul_of_forall_add_ne] at hK
    · refine ⟨M + 1, by omega, 0, zero_mem _, ?_⟩
      have hK' : (e * (x * y)) ^ (M + 1) = 0 := hK.symm
      rw [sub_zero, ← hpe, hK', zero_mul]
    · intro d hd
      have := congrArg Prod.fst hd
      simp at this; omega
  · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [show ((M + (j' + 1) + 1, M + (j' + 1) + 1) : ℕ × ℕ) = (M + 2, M) + (j', j' + 2) from by
      ext <;> simp <;> omega, coeff_single_mul_add] at hK
    set sν := (s : AddMonoidAlgebra K (ℕ × ℕ)).coeff (j', j' + 2) with hsν
    have hs' := (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.mem_piece_iff hQ _ _).1 (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.DifferentialRank.coeff_mem_piece Q s (j', j' + 2))
    have hmul := isIntegralOverSubmodule_mul hs' (Submodule.pow_mem_pow _ hdd (M + 1))
    have e3 : 𝔈 ^ ((j', j' + 2).1 + (j', j' + 2).2) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ^ (j', j' + 2).2 *
        (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) ^ (M + 1) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS * (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) ^ (M + j' + 2) := by
      simp only; ring
    rw [e3] at hmul
    refine exists_pow_sub_mul_eq_zero (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal_le_one IS) (by omega) hdd hmul ?_
    have hK' : (e * (x * y)) ^ (M + 1) * sν = (e * (x * y)) ^ (M + j' + 2) := by
      rw [pow_succ]; exact hK
    calc (x * y) ^ (M + 1) * sν * e
        = ((e * (x * y)) ^ (M + 1) * e) * sν := by rw [hpe]; ring
      _ = ((e * (x * y)) ^ (M + 1) * sν) * e := by ring
      _ = (e * (x * y)) ^ (M + j' + 2) * e := by rw [hK']
      _ = (x * y) ^ (M + j' + 2) * e := by rw [hpe]

private lemma mul_idempotent_mem (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) {ν : ℕ × ℕ} {x e : K} (hx : x ∈ Q.piece ν) (he : e ∈ Q.piece 0) : x * e ∈ Q.piece ν := by
  simpa using Q.mul_mem_piece ν 0 x e hx he

end

section

open scoped Pointwise

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.pieceChart_of_isIntegralClosureReesData : _root_.Desingularization.FunctorialResolution.GoodSetups.NonunitPieceChartsExist.{u} := by
  intro A K _ _ _ _ Q 𝔈 IS hQ hfg hx0 hg0 e he0 he hS
  classical
  rw [hQ.1] at hS
  have hPfg : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (K := K) IS).FG := (IsNoetherian.noetherian IS).map (Algebra.linearMap A K)
  obtain ⟨S₂, hS₂⟩ := hfg.mul hPfg
  obtain ⟨S₁, hS₁⟩ := hfg
  have hNe : Submodule.span A ((S₁ * S₂ * {e} : Finset K) : Set K) =
      𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) * Submodule.span A {e} := by
    rw [Finset.coe_mul, Finset.coe_mul, Finset.coe_singleton, ← Submodule.span_mul_span,
      ← Submodule.span_mul_span, hS₁, hS₂]
  by_contra hcon
  have hL : ∀ d ∈ S₁ * S₂ * {e}, ∃ L : ℕ,
      d ^ L ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS * (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) * Submodule.span A {e}) ^ L := by
    intro d hd
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.1 hd
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_mul.1 ha
    rw [Finset.mem_singleton.1 hb]
    have hx𝔈 : x ∈ 𝔈 := hS₁ ▸ Submodule.subset_span hx
    have hy𝔈 : y ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS := hS₂ ▸ Submodule.subset_span hy
    have h₁ : x * e ∈ Q.piece (0 + 1, 0) :=
      mul_idempotent_mem Q ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.mem_piece_iff hQ _ _).2 (isIntegralOverSubmodule_self (by simpa using hx𝔈))) he0
    have h₂ : y * e ∈ Q.piece (0, 0 + 1) :=
      mul_idempotent_mem Q ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.mem_piece_iff hQ _ _).2 (isIntegralOverSubmodule_self (by simpa using hy𝔈))) he0
    have hT : IsUnit (Q.chartParameter h₁ h₂) := by
      by_contra hnu
      exact hcon ⟨x * e, y * e, h₁, h₂, by rw [mul_assoc, he.eq], hnu⟩
    obtain ⟨L, hL1, z, hz, hze⟩ := exists_pow_sub_mul_eq_zero_of_unit_chart Q hQ he hx𝔈 hy𝔈 h₁ h₂ hT
    refine ⟨L, ?_⟩
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    have hpow : (x * y * e) ^ (L' + 1) = z * e ^ (L' + 1) := by
      rw [mul_pow, he.pow_succ_eq]
      rw [sub_mul, sub_eq_zero] at hze
      exact hze
    rw [hpow, mul_pow, ← mul_assoc]
    exact Submodule.mul_mem_mul hz (Submodule.pow_mem_pow _ (Submodule.mem_span_singleton_self e) _)
  obtain ⟨n, r, hr1, hr0⟩ := _root_.Desingularization.FunctorialResolution.SubmodulePowers.exists_sub_one_mem_smul_pow_eq_zero IS _ ⟨_, hNe⟩ _ hNe hL
  obtain ⟨x, hx, hxnzd⟩ := hx0
  obtain ⟨g, hg, hgnzd⟩ := hg0
  have hgP : algebraMap A K g ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (K := K) IS := Submodule.mem_map_of_mem hg
  have hx₀N : x * (x * algebraMap A K g) * e ∈ 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) * Submodule.span A {e} :=
    Submodule.mul_mem_mul (Submodule.mul_mem_mul hx (Submodule.mul_mem_mul hx hgP))
      (Submodule.mem_span_singleton_self e)
  have hk := hr0 _ (Submodule.pow_mem_pow _ hx₀N n)
  have hnz : (x * (x * algebraMap A K g)) ^ n ∈ nonZeroDivisors K :=
    pow_mem (mul_mem hxnzd (mul_mem hxnzd hgnzd)) n
  have hre : algebraMap A K r * e = 0 := by
    have h1 : (algebraMap A K r * e ^ n) * (x * (x * algebraMap A K g)) ^ n = 0 := by
      rw [Algebra.smul_def, mul_pow] at hk
      linear_combination hk
    have h2 := (mul_right_mem_nonZeroDivisors_eq_zero_iff hnz).1 h1
    calc algebraMap A K r * e = algebraMap A K r * e ^ (n + 1) := by rw [he.pow_succ_eq]
      _ = (algebraMap A K r * e ^ n) * e := by ring
      _ = 0 := by rw [h2, zero_mul]
  exact hS r hre (by have := IS.neg_mem hr1; rwa [neg_sub] at this)

end

end Desingularization.FunctorialResolution.SubmodulePowers.PieceCharts
