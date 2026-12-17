import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.FramedPullbackData
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.TaylorExpansionBound

variable {p : ℕ} [hp : Fact p.Prime]

noncomputable def monomialOrder {E : Type u} [CommRing E] {σ : Type} [Fintype σ] (u : σ → E) (I : σ → Fin p) : E :=
  ∏ s, u s ^ (I s : ℕ)

theorem apply_map {E H : Type u} [CommRing E] [CommRing H] {σ : Type} [Fintype σ] (Φ : E →+* H)
    (u : σ → E) (I : σ → Fin p) : Φ (monomialOrder u I) = monomialOrder (fun s => Φ (u s)) I := by
  simp [monomialOrder, map_prod, map_pow]

theorem orthonormal_le_one {E : Type u} [NormedField E] {σ : Type} [Fintype σ] [DecidableEq σ] {u : σ → E}
    (hu : IsOrthogonalBasis p u) (s : σ) : ‖u s‖ ≤ 1 :=
  (hu.2 (fun _ => 0) (fun _ => ⟨0, hp.out.pos⟩)).2 s

theorem le_one {E : Type u} [NormedField E] {σ : Type} [Fintype σ] {u : σ → E}
    (hu : ∀ s, ‖u s‖ ≤ 1) (I : σ → Fin p) : ‖monomialOrder u I‖ ≤ 1 := by
  rw [monomialOrder, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun s _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hu s)

theorem orthonormal_unique {E : Type u} [NormedField E] [CharP E p] {σ : Type} [Fintype σ] [DecidableEq σ]
    {u : σ → E} (hu : IsOrthogonalBasis p u) (x y : (σ → Fin p) → E)
    (h : ∑ I, monomialOrder u I * x I ^ p = ∑ I, monomialOrder u I * y I ^ p) : x = y := by
  funext J
  have h1 := (hu.2 (x - y) J).1
  have h2 : ∑ I, (∏ m, u m ^ (I m : ℕ)) * (x - y) I ^ p = 0 := by
    simp only [Pi.sub_apply, sub_pow_char, mul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr h
  rw [h2, norm_zero] at h1
  have h3 : ‖(x - y) J‖ = 0 := by
    have := pow_eq_zero_iff (n := p) (a := ‖(x - y) J‖) hp.out.ne_zero
    exact this.mp (le_antisymm h1 (by positivity))
  rw [norm_eq_zero, Pi.sub_apply, sub_eq_zero] at h3
  exact h3

theorem transfer {E H : Type u} [NormedField E] [IsUltrametricDist E] [CharP E p] [NormedField H]
    [IsUltrametricDist H] [CharP H p] {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ]
    [DecidableEq τ] (z : σ → E) (f : τ → E) (Φ : E →+* H) (hΦ : ∀ y, ‖Φ y‖ ≤ ‖y‖)
    (hz : IsOrthogonalBasis p z) (hf : IsOrthogonalBasis p f) (ρ : ℝ) (h : AlmostPullback p (fun s => Φ (z s)) ρ) :
    AlmostPullback p (fun s => Φ (f s)) ρ := by
  choose A hA using fun I : τ → Fin p => hz.1 (monomialOrder f I)
  choose B hB using fun J : σ → Fin p => hf.1 (monomialOrder z J)
  have hfle := orthonormal_le_one hf
  have hzle := orthonormal_le_one hz
  have hAn : ∀ I J, ‖A I J‖ ≤ 1 := fun I J => by
    have h1 := (hz.2 (A I) J).1
    rw [← hA I] at h1
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero).mp (h1.trans (le_one hfle I))
  have hBn : ∀ J I, ‖B J I‖ ≤ 1 := fun J I => by
    have h1 := (hf.2 (B J) I).1
    rw [← hB J] at h1
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero).mp (h1.trans (le_one hzle J))
  have hAB : ∀ I, (fun K => ∑ J, A I J * B J K) = fun K => if I = K then 1 else 0 := by
    intro I
    apply orthonormal_unique hf
    have e1 : monomialOrder f I = ∑ K, monomialOrder f K * (∑ J, A I J * B J K) ^ p := by
      conv_lhs => rw [show monomialOrder f I = ∑ J, monomialOrder z J * A I J ^ p from hA I]
      simp_rw [show ∀ J, monomialOrder z J = ∑ K, monomialOrder f K * B J K ^ p from hB]
      simp only [sum_pow_char, mul_pow, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun J _ => by ring
    rw [← e1]
    simp [ite_pow, Finset.sum_ite_eq, zero_pow hp.out.ne_zero]
  have hmo : ∀ {κ : Type} [Fintype κ] (u : κ → E) (I : κ → Fin p), Φ (monomialOrder u I) = monomialOrder (fun s => Φ (u s)) I :=
    fun u I => apply_map Φ u I
  refine ⟨fun s => (hΦ _).trans (hfle s), fun y => ?_, fun a K => ?_⟩
  · obtain ⟨c, hc⟩ := h.2.1 y
    refine ⟨fun I => ∑ J, Φ (B J I) * c J, ?_⟩
    rw [hc]
    have e : ∀ J, monomialOrder (fun s => Φ (z s)) J = ∑ I, monomialOrder (fun s => Φ (f s)) I * Φ (B J I) ^ p := by
      intro J
      rw [← hmo, hB J, map_sum]
      simp only [map_mul, map_pow]
      exact Finset.sum_congr rfl fun I _ => by rw [← hmo f I]; rfl
    change ∑ J, monomialOrder (fun s => Φ (z s)) J * c J ^ p = ∑ I, monomialOrder (fun s => Φ (f s)) I * (∑ J, Φ (B J I) * c J) ^ p
    simp_rw [e]
    simp only [sum_pow_char, mul_pow, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => by ring
  · set c : (σ → Fin p) → H := fun J => ∑ I, Φ (A I J) * a I with hc
    have eS : ∑ I, (∏ s, Φ (f s) ^ (I s : ℕ)) * a I ^ p = ∑ J, (∏ s, Φ (z s) ^ (J s : ℕ)) * c J ^ p := by
      change ∑ I, monomialOrder (fun s => Φ (f s)) I * a I ^ p = ∑ J, monomialOrder (fun s => Φ (z s)) J * c J ^ p
      have e : ∀ I, monomialOrder (fun s => Φ (f s)) I = ∑ J, monomialOrder (fun s => Φ (z s)) J * Φ (A I J) ^ p := by
        intro I
        rw [← hmo, hA I, map_sum]
        simp only [map_mul, map_pow]
        exact Finset.sum_congr rfl fun J _ => by rw [← hmo z J]; rfl
      simp_rw [e, hc]
      simp only [sum_pow_char, mul_pow, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => by ring
    have eK : a K = ∑ J, Φ (B J K) * c J := by
      have h1 : ∑ J, Φ (B J K) * c J = ∑ I, a I * Φ (∑ J, A I J * B J K) := by
        simp only [hc, map_sum, map_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => by ring
      rw [h1]
      have h2 : ∀ I, ∑ J, A I J * B J K = if I = K then 1 else 0 := fun I => congrFun (hAB I) K
      simp [h2, Finset.sum_ite_eq']
    have hne : Nonempty (σ → Fin p) := ⟨fun _ => ⟨0, hp.out.pos⟩⟩
    obtain ⟨J, -, hJ⟩ := IsUltrametricDist.exists_norm_finsetSum_le Finset.univ fun J => Φ (B J K) * c J
    have h3 : ‖a K‖ ≤ ‖c J‖ := by
      rw [eK]
      refine hJ.trans ?_
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) ((hΦ _).trans (hBn J K))
    rw [eS]
    exact (pow_le_pow_left₀ (norm_nonneg _) h3 p).trans (h.2.2 c J)

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.TaylorExpansionBound
