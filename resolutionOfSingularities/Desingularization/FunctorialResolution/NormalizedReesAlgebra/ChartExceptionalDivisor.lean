import Desingularization.MathlibCompat.RingHom
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ExceptionalGenerator
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.BigradedReesAlgebra
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.NormalizedReesAlgebra.ChartExceptionalDivisor
universe u

section

open AddMonoidAlgebra

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.integralOverSubmodule_of_mem {N : Submodule A K} {x : K} (hx : x ∈ N) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule N x := by
  refine ⟨0, fun i => if i = 1 then -x else 0, fun i => ?_, ?_⟩
  · by_cases h : i = 1
    · subst h; simpa using N.neg_mem hx
    · simp only [h, if_false]; exact Submodule.zero_mem _
  · simp

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.algebraMap_mem_ofIdeal {J : Ideal A} {t : A} (ht : t ∈ J) : algebraMap A K t ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (K := K) J :=
  Submodule.mem_map_of_mem (f := Algebra.linearMap A K) ht

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.integralOverSubmodule_mul_ofIdeal {N : Submodule A K} {J : Ideal A} {x : K} (hx : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule N x) {t : A} (ht : t ∈ J) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule (N * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal J) (algebraMap A K t * x) := by
  obtain ⟨n, a, ha, he⟩ := hx
  refine ⟨n, fun i => a i * algebraMap A K t ^ i, fun i => ?_, ?_⟩
  · rw [mul_pow]; exact Submodule.mul_mem_mul (ha i) (Submodule.pow_mem_pow _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.algebraMap_mem_ofIdeal ht) i)
  · have key : ∀ i ∈ Finset.range (n + 1),
        a (i + 1) * algebraMap A K t ^ (i + 1) * (algebraMap A K t * x) ^ (n - i)
          = algebraMap A K t ^ (n + 1) * (a (i + 1) * x ^ (n - i)) := by
      intro i hi
      have hi' : i + 1 + (n - i) = n + 1 := by have := Finset.mem_range.1 hi; omega
      rw [mul_pow, ← hi', pow_add]; ring
    rw [Finset.sum_congr rfl key, ← Finset.mul_sum, mul_pow, ← mul_add, he, mul_zero]

end

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {𝔈 : Submodule A K}
  {IS : Ideal A}

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.mem_piece_zero_of_mem (hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS) {k : ℕ} {a : K} (ha : a ∈ 𝔈 ^ k * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ^ k) : a ∈ Q.piece (0, k) :=
  (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.mem_piece_iff hQ _ _).2 (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.integralOverSubmodule_of_mem (by simpa using ha))

variable {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1))

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.mul_chartGenerator_mem_map_ideal (hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS) {k : ℕ} (hk : 1 ≤ k) {a : K} (ha : a ∈ 𝔈 ^ k * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ^ k) :
    algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.mem_piece_zero_of_mem hQ ha)) * Q.chartParameter h₁ h₂ ∈
      Ideal.map (algebraMap A (Q.Chart h₁ h₂)) IS := by
  have hsplit : 𝔈 ^ k * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ^ k = (𝔈 ^ k * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ^ (k - 1)) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS := by
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hk]
  have hsub : (𝔈 ^ k * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ^ (k - 1)) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ≤ 𝔈 ^ k * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ^ k := hsplit.ge
  have hw : algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂) *
      IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂) = 1 := IsLocalization.Away.mul_invSelf _
  suffices H : ∀ x (hx : x ∈ (𝔈 ^ k * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ^ (k - 1)) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS),
      algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.mem_piece_zero_of_mem hQ (hsub hx))) * Q.chartParameter h₁ h₂ ∈
        Ideal.map (algebraMap A (Q.Chart h₁ h₂)) IS from H a (hsplit ▸ ha)
  intro x hx
  induction hx using Submodule.mul_induction_on' with
  | mem_mul_mem w hw' s hs =>
    obtain ⟨t, ht, rfl⟩ := hs
    have hw1 : w ∈ Q.piece (1, k - 1) := by
      refine (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.mem_piece_iff hQ _ _).2 (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.integralOverSubmodule_of_mem ?_)
      show w ∈ 𝔈 ^ (1 + (k - 1)) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ^ (k - 1)
      rwa [show 1 + (k - 1) = k by omega]
    have hSS : Q.generator (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.mem_piece_zero_of_mem hQ (hsub (Submodule.mul_mem_mul hw' (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.algebraMap_mem_ofIdeal ht)))) *
        (Q.generator (Q.piece_step 0 n' h₂) * Q.generator h₁) = algebraMap A Q.bigradedAlgebra t * (Q.generator hw1 * (Q.generator h₁ * Q.generator h₂)) := by
      apply Subtype.ext
      simp only [Subalgebra.coe_mul, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.coe_reesMonomial, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.coe_algebraMap_reesAlgebra, single_mul_single]
      exact _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.addMonoidAlgebra_single_congr (Prod.ext (by simp) (by simp; omega)) (by ring)
    have : algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂)
        (Q.generator (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.mem_piece_zero_of_mem hQ (hsub (Submodule.mul_mem_mul hw' (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.algebraMap_mem_ofIdeal ht))))) *
        Q.chartParameter h₁ h₂ = algebraMap A (Q.Chart h₁ h₂) t * algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator hw1) := by
      calc _ = algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂)
            (Q.generator (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.mem_piece_zero_of_mem hQ (hsub (Submodule.mul_mem_mul hw' (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.algebraMap_mem_ofIdeal ht)))) *
              (Q.generator (Q.piece_step 0 n' h₂) * Q.generator h₁)) * IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂) := by
              rw [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.rees_chart_exceptionalGenerator_eq, ← mul_assoc, ← map_mul]
        _ = algebraMap A (Q.Chart h₁ h₂) t * algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator hw1) *
              (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂) *
                IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂)) := by
            rw [hSS, map_mul (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂)), map_mul (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂)),
              ← IsScalarTower.algebraMap_apply]; ring
        _ = _ := by rw [hw, mul_one]
    exact this ▸ Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ht)
  | add x hx y hy ihx ihy =>
    have : Q.generator (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.mem_piece_zero_of_mem hQ (hsub (add_mem hx hy))) = Q.generator (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.mem_piece_zero_of_mem hQ (hsub hx)) + Q.generator (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.mem_piece_zero_of_mem hQ (hsub hy)) := by
      apply Subtype.ext
      simp only [Subalgebra.coe_add, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.coe_reesMonomial, single_add]
    rw [this, RingHom.map_add, add_mul]
    exact add_mem ihx ihy

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.map_ideal_le_span_chartGenerator (hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS) :
    Ideal.map (algebraMap A (Q.Chart h₁ h₂)) IS ≤ Ideal.span {Q.chartParameter h₁ h₂} := by
  have hw : algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂) *
      IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂) = 1 := IsLocalization.Away.mul_invSelf _
  refine Ideal.map_le_iff_le_comap.2 fun s hs => ?_
  rw [Ideal.mem_comap, Ideal.mem_span_singleton']
  have hsm : algebraMap A K s * m₁ ∈ Q.piece (n, 1) := by
    refine (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.mem_piece_iff hQ _ _).2 ?_
    have h1 := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.integralOverSubmodule_mul_ofIdeal ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.mem_piece_iff hQ _ _).1 h₁) hs
    refine _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.integralOverSubmodule_mono ?_ h1
    exact le_of_eq (by simp)
  have hSS : (Q.generator hsm * Q.generator h₂) * (Q.generator (Q.piece_step 0 n' h₂) * Q.generator h₁) =
      algebraMap A Q.bigradedAlgebra s * ((Q.generator h₁ * Q.generator h₂) * (Q.generator h₁ * Q.generator h₂)) := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.coe_reesMonomial, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.coe_algebraMap_reesAlgebra, single_mul_single]
    exact _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.addMonoidAlgebra_single_congr (Prod.ext (by simp; omega) (by simp; omega)) (by ring)
  refine ⟨algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator hsm * Q.generator h₂) *
    IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂), ?_⟩
  calc _ = algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator hsm * Q.generator h₂) *
        algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator (Q.piece_step 0 n' h₂) * Q.generator h₁) *
        (IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂) * IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂)) := by
        rw [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.rees_chart_exceptionalGenerator_eq]; ring
    _ = algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) ((Q.generator hsm * Q.generator h₂) * (Q.generator (Q.piece_step 0 n' h₂) * Q.generator h₁)) *
        (IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂) * IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂)) := by
        rw [← map_mul]
    _ = algebraMap A (Q.Chart h₁ h₂) s *
        (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂) * IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂)) *
        (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂) * IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂)) := by
        rw [hSS, map_mul (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂)), map_mul (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂)) (_ * _),
          ← IsScalarTower.algebraMap_apply]; ring
    _ = _ := by rw [hw, mul_one, mul_one]

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.chartGenerator_mem_map_ideal (hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS) :
    Q.chartParameter h₁ h₂ ∈ Ideal.map (algebraMap A (Q.Chart h₁ h₂)) IS := by
  have hw : algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂) *
      IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂) = 1 := IsLocalization.Away.mul_invSelf _
  obtain ⟨N, c, hc, heq⟩ := (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.mem_piece_iff hQ _ _).1 h₂
  have hck : ∀ i, c (i + 1) ∈ 𝔈 ^ ((n' + 1) * (i + 1)) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ^ ((n' + 1) * (i + 1)) := by
    intro i
    have := hc (i + 1)
    rw [mul_pow, ← pow_mul, ← pow_mul] at this
    simpa using this
  have hsum : ∀ (D : ℕ × ℕ) (F : ℕ → K), ∑ i ∈ Finset.range (N + 1), (single D (F i) : AddMonoidAlgebra K (ℕ × ℕ)) =
      single D (∑ i ∈ Finset.range (N + 1), F i) := fun D F => (map_sum (singleAddHom D) F _).symm
  have hSS : Q.generator h₂ ^ (N + 1) + ∑ i ∈ Finset.range (N + 1), Q.generator (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.mem_piece_zero_of_mem hQ (hck i)) * Q.generator h₂ ^ (N - i) = 0 := by
    apply Subtype.ext
    have hterm : ∀ i ∈ Finset.range (N + 1), ((Q.generator (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.mem_piece_zero_of_mem hQ (hck i)) * Q.generator h₂ ^ (N - i) : Q.bigradedAlgebra) :
        AddMonoidAlgebra K (ℕ × ℕ)) = single ((0 : ℕ), (n' + 1) * (N + 1)) (c (i + 1) * m₂ ^ (N - i)) := by
      intro i hi
      have hiN : N + 1 = (i + 1) + (N - i) := by have := Finset.mem_range.1 hi; omega
      simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.coe_reesMonomial, single_pow, single_mul_single]
      refine _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.addMonoidAlgebra_single_congr (Prod.ext (by simp) ?_) rfl
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      rw [hiN]; ring
    rw [Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, Finset.sum_congr rfl hterm, hsum,
      Subalgebra.coe_pow, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.coe_reesMonomial, single_pow, ZeroMemClass.coe_zero,
      _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.addMonoidAlgebra_single_congr (d' := ((0 : ℕ), (n' + 1) * (N + 1))) (Prod.ext (by simp) (by simp; ring)) rfl,
      ← single_add, heq, single_zero]
  have hR : algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₂) ^ (N + 1) + ∑ i ∈ Finset.range (N + 1),
      algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.mem_piece_zero_of_mem hQ (hck i))) * algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₂) ^ (N - i) = 0 := by
    simpa only [RingHom.map_add, RingHom.map_finsetSum, map_mul, map_pow, map_zero] using congrArg (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂)) hSS
  have hεδ : algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₂) *
      (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₁) * IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂)) = 1 := by
    rw [← hw, map_mul]; ring
  have h1 : 1 + ∑ i ∈ Finset.range (N + 1), algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.mem_piece_zero_of_mem hQ (hck i))) *
      (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₁) * IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂)) ^ (i + 1) = 0 := by
    calc _ = (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₁) * IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂)) ^ (N + 1) *
          (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₂) ^ (N + 1) + ∑ i ∈ Finset.range (N + 1),
            algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.mem_piece_zero_of_mem hQ (hck i))) *
              algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₂) ^ (N - i)) := by
          rw [mul_add, Finset.mul_sum, ← mul_pow, mul_comm _ (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₂)), hεδ, one_pow]
          refine congrArg (1 + ·) (Finset.sum_congr rfl fun i hi => ?_)
          have hiN : N + 1 = (i + 1) + (N - i) := by have := Finset.mem_range.1 hi; omega
          have hp : (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₁) * IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂)) ^ (N - i) *
              algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₂) ^ (N - i) = 1 := by
            rw [← mul_pow, mul_comm (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₁) * IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂)), hεδ, one_pow]
          rw [hiN, pow_add]
          linear_combination (-(algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.mem_piece_zero_of_mem hQ (hck i))) *
            (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₁) * IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂)) ^ (i + 1))) * hp
      _ = 0 := by rw [hR, mul_zero]
  have hT : Q.chartParameter h₁ h₂ = -∑ i ∈ Finset.range (N + 1),
      (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.mem_piece_zero_of_mem hQ (hck i))) * Q.chartParameter h₁ h₂) *
        (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₁) * IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂)) ^ (i + 1) := by
    calc Q.chartParameter h₁ h₂ = Q.chartParameter h₁ h₂ * 1 := (mul_one _).symm
      _ = _ := by
        rw [eq_neg_of_add_eq_zero_left h1, mul_neg, Finset.mul_sum, neg_inj]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
  rw [hT]
  exact neg_mem (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _
    (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.mul_chartGenerator_mem_map_ideal h₁ h₂ hQ (Nat.mul_pos (Nat.succ_pos n') (Nat.succ_pos i)) (hck i)))

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.chart_map_ideal_eq_span (hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS) :
    Ideal.map (algebraMap A (Q.Chart h₁ h₂)) IS = Ideal.span {Q.chartParameter h₁ h₂} :=
  le_antisymm (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.map_ideal_le_span_chartGenerator h₁ h₂ hQ) ((Ideal.span_singleton_le_iff_mem _).2 (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.chartGenerator_mem_map_ideal h₁ h₂ hQ))

end

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.chart_exceptional_principal : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ReesChartBoundaryPrincipal.{u} := by
  intro A _ _ r 𝔟 𝔞 IS 𝔡 d α β _ _ Q hQ n n' m₁ m₂ h₁ h₂
  exact ⟨_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.rees_chart_exceptionalGenerator_mem_nonZeroDivisors h₁ h₂, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.chart_map_ideal_eq_span h₁ h₂ hQ⟩

end

end Desingularization.FunctorialResolution.NormalizedReesAlgebra.ChartExceptionalDivisor
