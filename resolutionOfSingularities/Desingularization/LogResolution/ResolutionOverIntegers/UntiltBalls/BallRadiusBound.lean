import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity

open NNReal MvPowerSeries

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem untiltNorm_zero {V : PerfectCompleteValuation p O} (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) :
    untiltNorm V ξ 0 = 0 := by
  obtain ⟨-, -, -, -, hz, -⟩ := hN ξ hξ
  exact (hz 0).2 (Ideal.zero_mem _)

theorem untiltNorm_sum_le {V : PerfectCompleteValuation p O} (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    {ι : Type*} (s : Finset ι) (x : ι → WittVector p O) (B : ℝ≥0)
    (hx : ∀ i ∈ s, untiltNorm V ξ (x i) ≤ B) :
    untiltNorm V ξ (∑ i ∈ s, x i) ≤ B := by
  obtain ⟨-, -, hadd, -⟩ := hN ξ hξ
  refine Finset.sum_induction x (fun y => untiltNorm V ξ y ≤ B) (fun y z hy hz => ?_) ?_ hx
  · exact (hadd y z).trans (max_le hy hz)
  · show untiltNorm V ξ 0 ≤ B
    rw [untiltNorm_zero hN hξ]; exact zero_le

theorem untiltNorm_neg {V : PerfectCompleteValuation p O} (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    (x : WittVector p O) :
    untiltNorm V ξ (-x) = untiltNorm V ξ x := by
  obtain ⟨-, hmul, -, -, -, -, -, -, -, hunit, -⟩ := hN ξ hξ
  rw [neg_eq_neg_one_mul, hmul, hunit _ isUnit_one.neg, one_mul]

theorem untiltNorm_sub_le_max {V : PerfectCompleteValuation p O} (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    (x y : WittVector p O) :
    untiltNorm V ξ (x - y) ≤ max (untiltNorm V ξ x) (untiltNorm V ξ y) := by
  obtain ⟨-, -, hadd, -⟩ := hN ξ hξ
  rw [sub_eq_add_neg, ← untiltNorm_neg hN hξ y]
  exact hadd _ _

theorem untiltNorm_teichmuller_mul_of_isUnit {V : PerfectCompleteValuation p O} (hN : UntiltNormIsValuation V) {ξ : WittVector p O}
    (hξ : IsDistinguished V ξ) (c : O)
    {w : WittVector p O} (hw : IsUnit w) :
    untiltNorm V ξ (WittVector.teichmuller p c * w) = V.v c := by
  obtain ⟨hT, hmul, -, -, -, -, -, -, -, hunit, -⟩ := hN ξ hξ
  rw [hmul, hT, hunit w hw, mul_one]

theorem untiltNorm_lt_one_of_v_constantCoeff_lt_one {V : PerfectCompleteValuation p O} (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    (x : WittVector p O)
    (hx : V.v (WittVector.constantCoeff x) < 1) : untiltNorm V ξ x < 1 := by
  obtain ⟨hT, hmul, hadd, -, -, hle1, -, -, -, -, hp⟩ := hN ξ hξ
  have h1 : x - WittVector.teichmuller p (x.coeff 0) ∈ Ideal.span {(p : WittVector p O)} := by
    rw [← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub, WittVector.constantCoeff_apply,
      WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero, sub_self]
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 h1
  have hx' : x = WittVector.teichmuller p (x.coeff 0) + (p : WittVector p O) * y := by
    rw [mul_comm, hy]; ring
  rw [hx']
  refine lt_of_le_of_lt (hadd _ _) (max_lt ?_ ?_)
  · rw [hT]; rwa [WittVector.constantCoeff_apply] at hx
  · rw [hmul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (hle1 y)) hp

theorem exists_eq_sum_X_mul_of_constantCoeff_eq_zero {R : Type*} [CommRing R] {n : ℕ} (g : MvPowerSeries (Fin n) R)
    (hg : constantCoeff g = 0) :
    ∃ G : Fin n → MvPowerSeries (Fin n) R, g = ∑ i, X i * G i := by
  classical
  let G : Fin n → MvPowerSeries (Fin n) R := fun i m =>
    if ∀ j < i, m j = 0 then coeff (m + Finsupp.single i 1) g else 0
  have hG : ∀ i m, coeff m (G i) =
      if ∀ j < i, m j = 0 then coeff (m + Finsupp.single i 1) g else 0 := fun i m => rfl
  refine ⟨G, ?_⟩
  ext m
  rw [map_sum]
  simp_rw [X_def, coeff_monomial_mul, one_mul, hG]
  by_cases hm : m = 0
  · subst hm
    rw [coeff_zero_eq_constantCoeff_apply, hg]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    rw [if_neg]
    rw [Finsupp.single_le_iff]; simp
  · have hne : m.support.Nonempty := Finsupp.support_nonempty_iff.2 hm
    have hi0 : m (m.support.min' hne) ≠ 0 :=
      Finsupp.mem_support_iff.1 (m.support.min'_mem hne)
    have hlt : ∀ j < m.support.min' hne, m j = 0 := fun j hj => by
      by_contra h
      exact absurd (m.support.min'_le j (Finsupp.mem_support_iff.2 h)) (not_le.2 hj)
    rw [Finset.sum_eq_single (m.support.min' hne)]
    · have hle : Finsupp.single (m.support.min' hne) 1 ≤ m := by
        rw [Finsupp.single_le_iff]; omega
      rw [if_pos hle, if_pos, tsub_add_cancel_of_le hle]
      intro j hj
      simp [(ne_of_lt hj).symm, hlt j hj]
    · intro i _ hi
      split_ifs with h1 h2 <;> try rfl
      exfalso
      rw [Finsupp.single_le_iff] at h1
      rcases lt_or_gt_of_ne hi with h | h
      · have := hlt i h; omega
      · have := h2 _ h
        simp [(ne_of_lt h)] at this
        exact hi0 this
    · simp

theorem map_C {n : ℕ} (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (c : WittVector p O) : ψ (C c) = c := by
  rw [MvPowerSeries.c_eq_algebraMap, AlgHom.commutes]; rfl

theorem untiltNorm_map_sub_constantCoeff_le_ballRadius {V : PerfectCompleteValuation p O} (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    {n : ℕ} {ε : Fin n → O}
    {ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O}
    (hψ : IsOpenUnitBallPoint V ε ψ)
    (f : MvPowerSeries (Fin n) (WittVector p O)) :
    untiltNorm V ξ (ψ f - constantCoeff f) ≤ ballRadius V ε := by
  obtain ⟨hT, hmul, -, -, -, hle1, -⟩ := hN ξ hξ
  obtain ⟨G, hG⟩ := exists_eq_sum_X_mul_of_constantCoeff_eq_zero (f - C (constantCoeff f)) (by simp)
  have h2 := congrArg ψ hG
  rw [map_sub, map_sum, map_C] at h2
  rw [h2]
  refine untiltNorm_sum_le hN hξ _ _ _ fun i _ => ?_
  rw [map_mul, hψ.2 i, hmul, hT]
  exact (mul_le_of_le_one_right zero_le (hle1 _)).trans
    (Finset.le_sup (f := fun i => V.v (ε i)) (Finset.mem_univ i))

theorem ballRadius_lt_one (V : PerfectCompleteValuation p O) {n : ℕ} {ε : Fin n → O} (hε : ∀ i, V.v (ε i) < 1) :
    ballRadius V ε < 1 :=
  (Finset.sup_lt_iff zero_lt_one).2 fun i _ => hε i

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity
