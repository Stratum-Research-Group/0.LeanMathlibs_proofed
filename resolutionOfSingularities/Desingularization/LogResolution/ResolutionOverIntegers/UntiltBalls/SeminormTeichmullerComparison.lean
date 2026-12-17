import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPowerBounds
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PointOfMultiplicativeSeminorm

open NNReal Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TeichmullerApproximation

theorem max_eq_max_of_ultrametric_bounds {X C E r' t : ℝ} (hX : X ≤ max C E) (hC : C ≤ max X E) (hE : E ≤ r' * max C t)
    (hr1 : r' < 1) (hC0 : 0 ≤ C) (ht : 0 ≤ t) : max X t = max C t := by
  have hEle : E ≤ max C t :=
    hE.trans (mul_le_of_le_one_left (le_trans hC0 (le_max_left _ _)) hr1.le)
  apply le_antisymm
  · exact max_le ((hX.trans (max_le (le_max_left _ _) hEle))) (le_max_right _ _)
  · refine max_le ?_ (le_max_right _ _)
    by_cases hct : C ≤ t
    · exact hct.trans (le_max_right _ _)
    · have hct' : t < C := lt_of_not_ge hct
      have hm : max C t = C := max_eq_left hct'.le
      have hE' : E < C := by
        rw [hm] at hE
        exact lt_of_le_of_lt hE (mul_lt_of_lt_one_left (lt_of_le_of_lt ht hct') hr1)
      rcases le_max_iff.mp hC with h | h
      · exact h.trans (le_max_left _ _)
      · exact absurd h (not_le.mpr hE')

theorem eq_of_forall_max_pow_eq {X Y r : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hr1 : r < 1)
    (h : ∀ m : ℕ, max X (r ^ m) = max Y (r ^ m)) : X = Y := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (lt_of_le_of_lt hX hlt) hr1
    have := h m
    rw [max_eq_left hm.le] at this
    have h2 : max X (r ^ m) < Y := max_lt hlt hm
    linarith
  · obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (lt_of_le_of_lt hY hlt) hr1
    have := h m
    rw [max_eq_left hm.le] at this
    have h2 : max Y (r ^ m) < X := max_lt hlt hm
    linarith

theorem seminorm_le_max_sub_and_le_max_sub {Ω : Type*} [CommRing Ω] {nO : Ω → ℝ≥0} (hn : IsMulUltrametricSeminorm nO) (a c : Ω) :
    (nO a : ℝ) ≤ max (nO c : ℝ) (nO (a - c)) ∧ (nO c : ℝ) ≤ max (nO a : ℝ) (nO (a - c)) := by
  constructor
  · have h := hn.2.2.2 c (a - c)
    rw [add_sub_cancel] at h
    exact_mod_cast h
  · have h := seminorm_sub_le_max hn a (a - c)
    rw [sub_sub_cancel] at h
    exact_mod_cast h

theorem seminorm_le_norm_of_teichmuller_le {A B Ω : Type*} [CommRing A] [CommRing B] [CommRing Ω] {S : TeichmullerDecomposition A B} (N : TeichmullerNorms S)
    (θ : A →+* Ω) (nO : Ω → ℝ≥0) (hn : IsMulUltrametricSeminorm nO) (hn1 : ∀ a, nO a ≤ 1)
    (hT : ∀ b, (nO (θ (S.teich b)) : ℝ) ≤ N.nB b) (s : ℝ) (hs : (nO (θ S.p) : ℝ) ≤ s) (hs1 : s < 1)
    (z : A) : (nO (θ z) : ℝ) ≤ N.nA z := by
  have hs0 : 0 ≤ s := le_trans (NNReal.coe_nonneg _) hs
  have key : ∀ k : ℕ, ∀ z, (nO (θ z) : ℝ) ≤ max (N.nA z) (s ^ k) := by
    intro k
    induction k with
    | zero => intro z; rw [pow_zero]; exact le_trans (by exact_mod_cast hn1 _) (le_max_right _ _)
    | succ k ih =>
      intro z
      have hz := S.decomp z
      have h1 : (nO (θ z) : ℝ) ≤ max (nO (θ (S.teich (S.red z))) : ℝ) (nO (θ (S.p * S.d z))) := by
        conv_lhs => rw [hz]
        rw [map_add]
        exact_mod_cast hn.2.2.2 _ _
      have h2 : (nO (θ (S.p * S.d z)) : ℝ) ≤ s * max (N.nA z) (s ^ k) := by
        rw [map_mul, hn.2.2.1, NNReal.coe_mul]
        apply mul_le_mul hs _ (NNReal.coe_nonneg _) hs0
        exact (ih (S.d z)).trans (max_le_max (N.nA_d z) le_rfl)
      have h3 : s * max (N.nA z) (s ^ k) ≤ max (N.nA z) (s ^ (k + 1)) := by
        rw [mul_max_of_nonneg _ _ hs0, pow_succ, mul_comm (s ^ k)]
        exact max_le_max (mul_le_of_le_one_left (N.nA_nonneg z) hs1.le) le_rfl
      refine h1.trans (max_le ?_ (h2.trans h3))
      exact ((hT _).trans (N.nB_red z)).trans (le_max_left _ _)
  by_contra hlt
  have hlt' : (N.nA z : ℝ) < nO (θ z) := lt_of_not_ge hlt
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (lt_of_le_of_lt (N.nA_nonneg z) hlt') hs1
  rcases le_max_iff.mp (key k z) with h | h
  · linarith
  · linarith

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PointOfMultiplicativeSeminorm
