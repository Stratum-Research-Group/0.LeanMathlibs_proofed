import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.WindowConstantCoeff
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesTruncation

open MvPowerSeries NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem v_coeff_le_of_untiltNorm_le (V : PerfectCompleteValuation p O) {n : ℕ} (hN : UntiltNormIsValuation V) (hE : ExistsBallPoint V n)
    (hP : PolynomialGaussNormLeSup V n) (hD : IsDistinguishedSubTeichmuller V) (π₀ a : O) (h f : MvPowerSeries (Fin n) (WittVector p O))
    (hπ₀ : V.v π₀ < 1) (hπa : V.v π₀ ≤ V.v a) (ha : a ≠ 0)
    (hf : ∀ ε ψ, IsOpenUnitBallPoint V ε ψ → untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ f) ≤ V.v a) (m : Fin n →₀ ℕ) :
    V.v ((coeff m f).coeff 0) ≤ V.v a := by
  have hva : 0 < V.v a := pos_iff_ne_zero.2 fun h0 => ha (V.eq_zero a h0)
  refine NNReal.le_of_forall_lt_one_mul_le fun t ht => ?_
  rcases (show (0:ℝ≥0) ≤ t from by positivity).eq_or_lt with h0 | ht0
  · rw [← h0, zero_mul]; positivity
  set d := m.sum fun _ k => k with hd
  set r : ℝ≥0 := t ^ (((d + 1 : ℕ) : ℝ)⁻¹) with hr
  have hr1 : r < 1 := NNReal.rpow_lt_one ht (by positivity)
  have hr0 : 0 < r := NNReal.rpow_pos ht0
  have hrt : r ^ (d + 1) = t := NNReal.rpow_inv_natCast_pow t (Nat.succ_ne_zero d)
  obtain ⟨ρ, hρ⟩ := V.exists_val r hr0 hr1.le
  obtain ⟨K0, hK0⟩ := NNReal.exists_pow_lt_of_lt_one hva hr1
  set K := K0 + Finset.univ.sup (fun i => m i) with hK
  have hrK : r ^ (K + 1) ≤ V.v a :=
    le_trans (pow_le_pow_of_le_one hr0.le hr1.le (by omega)) hK0.le
  have hmK : m ≤ PowerSeriesTruncation.boxIndex n K := (le_boxIndex_iff K m).2 fun i => by
    have := Finset.le_sup (f := fun i => m i) (Finset.mem_univ i)
    omega
  set g := (MvPowerSeries.trunc' (WittVector p O) (boxIndex n K) f).map
    WittVector.constantCoeff with hg
  have hgm : g.coeff m = (coeff m f).coeff 0 := by
    rw [hg, MvPolynomial.coeff_map, MvPowerSeries.coeff_trunc', if_pos hmK]
    rfl
  have key := hP g a ρ ?_ m
  · rw [hgm, hρ] at key
    calc t * V.v ((coeff m f).coeff 0) = V.v ((coeff m f).coeff 0) * r ^ (d + 1) := by
          rw [hrt, mul_comm]
      _ ≤ V.v ((coeff m f).coeff 0) * r ^ d :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1.le (Nat.le_succ d))
            (by positivity)
      _ ≤ V.v a := key
  · intro ε hε
    have hε1 : ∀ i, V.v (ε i) < 1 := fun i => lt_of_le_of_lt (hε i) (by rw [hρ]; exact hr1)
    obtain ⟨ψ, hψ⟩ := hE ε hε1
    have hmem := map_mem_span_teichmuller_p_of_untiltNorm_le V hN hD π₀ a h f hπ₀ hπa ψ (hf ε ψ hψ)
    have hI : ∀ i, ψ (X i) ^ (K + 1) ∈
        Ideal.span ({WittVector.teichmuller p a, (p : WittVector p O)} : Set (WittVector p O)) := by
      intro i
      rw [hψ.2 i, ← map_pow]
      refine teichmuller_mem_of_v_le V a _ ?_ _ (Ideal.subset_span (Set.mem_insert _ _))
      rw [map_pow]
      exact le_trans (pow_le_pow_left₀ (by positivity) ((hε i).trans hρ.le) _) hrK
    have hcut := map_sub_map_truncate_mem ψ _ K hI f Finset.univ
    have hpoly : ψ (truncate K Finset.univ f) ∈
        Ideal.span ({WittVector.teichmuller p a, (p : WittVector p O)} : Set (WittVector p O)) := by
      have := Ideal.sub_mem _ hmem hcut
      rwa [sub_sub_cancel] at this
    rw [truncate_univ, map_coe_mvPolynomial_eq_aeval] at hpoly
    simp only [hψ.2] at hpoly
    obtain ⟨z, hz⟩ := dvd_constantCoeff_of_mem_span a _ hpoly
    rw [constantCoeff_aeval_teichmuller] at hz
    rw [hz, map_mul]
    exact mul_le_of_le_one_right (by positivity) (V.le_one z)

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesTruncation
