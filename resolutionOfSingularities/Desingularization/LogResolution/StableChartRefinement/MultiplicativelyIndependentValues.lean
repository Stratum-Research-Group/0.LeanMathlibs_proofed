import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.PushedBallLemmaSetup
import Desingularization.LogResolution.AbhyankarInequality.HenselizationAndAbhyankar
import Desingularization.LogResolution.StableChartRefinement.AbhyankarInequality
import Desingularization.LogResolution.AbhyankarInequality.AbhyankarInequality
import Desingularization.LogResolution.AbhyankarInequality.ValuedFieldProperties
import Desingularization.LogResolution.AbhyankarInequality.SpectralValuation
import Desingularization.LogResolution.AbhyankarInequality.SemilinearMaps
import Desingularization.LogResolution.LocalMonomialization.ValuationCharts
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasis
import Desingularization.LogResolution.AbhyankarInequality.HenselizationField
import Desingularization.LogResolution.AbhyankarInequality.ValuationCompletionEmbedding
import Desingularization.LogResolution.AbhyankarInequality.RankTrdegRestrict
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace PushedPoint
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem restrict_apply (K : IntermediateField k Ω) (f : K) : Desingularization.restrict (normValuation Ω) K f = ‖(f : Ω)‖₊ := rfl

theorem exists_multiplicativelyIndependentValues_maximal [Desingularization.LogResolution.IsPerfectPrimeField k] [IsAlgClosed Ω] (hw : Henselization.IsTrivialOn k Ω (normValuation Ω)) {K : IntermediateField k Ω}
    (hK : IsSmallFiniteTypeOverGround κg K) :
    ∃ x : Fin (Desingularization.rationalRank (Desingularization.restrict (normValuation Ω) K)) → K, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict (normValuation Ω) K) x ∧
      ∀ m (y : Fin m → K), Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict (normValuation Ω) K) y → m ≤ Desingularization.rationalRank (Desingularization.restrict (normValuation Ω) K) := by
  obtain ⟨x, hx1, hx⟩ := exists_multiplicativelyIndependentValues_norm_lt_one hK
  exact ⟨fun i => ⟨x i, (hx1 i).1⟩, (multiplicativelyIndependentValues_restrict_iff _).2 hx, fun m y hy =>
    le_rationalRank_of_multiplicativelyIndependentValues hK (fun i => (y i).2) ((multiplicativelyIndependentValues_restrict_iff y).1 hy)⟩

theorem exists_pow_nnnorm_eq_prod_of_maximal {K : IntermediateField k Ω} {r : ℕ} {x : Fin r → K} (hx : Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict (normValuation Ω) K) x)
    (hmax : ∀ (y : Fin (r + 1) → K), ¬ Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict (normValuation Ω) K) y) (h : K) (hh : h ≠ 0) :
    ∃ (N : ℕ) (α : Fin r → ℤ), 0 < N ∧ ‖(h : Ω)‖₊ ^ N = ∏ i, ‖(x i : Ω)‖₊ ^ α i := by
  have hy := hmax (Fin.snoc x h)
  simp only [Desingularization.MultiplicativelyIndependentValues, not_and, not_forall] at hy
  have hnz : ∀ i, (Fin.snoc x h : Fin (r+1) → K) i ≠ 0 := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using hh
    · simpa using hx.1 j
  obtain ⟨a, ha, ha0⟩ := hy hnz
  rw [Fin.prod_univ_castSucc] at ha
  simp only [Fin.snoc_castSucc, Fin.snoc_last, restrict_apply] at ha
  have hlast : a (Fin.last r) ≠ 0 := by
    intro h0
    rw [h0, zpow_zero, mul_one] at ha
    apply ha0
    have := hx.2 (fun i => a (Fin.castSucc i)) (by simpa [restrict_apply] using ha)
    funext i
    refine Fin.lastCases h0 (fun j => ?_) i
    exact congrFun this j
  have hpos : ∀ i, ‖((x i : K) : Ω)‖₊ ≠ 0 := fun i => by
    simpa using hx.1 i
  have hhpos : ‖(h : Ω)‖₊ ≠ 0 := by simpa using hh
  rcases lt_or_gt_of_ne hlast with hl | hl
  · refine ⟨(-a (Fin.last r)).toNat, fun i => a (Fin.castSucc i), by omega, ?_⟩
    have e : ((( -a (Fin.last r)).toNat : ℕ) : ℤ) = -a (Fin.last r) := Int.toNat_of_nonneg (by omega)
    rw [← zpow_natCast, e, zpow_neg]
    rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ (zpow_ne_zero _ hhpos)]
    exact ha
  · refine ⟨(a (Fin.last r)).toNat, fun i => -a (Fin.castSucc i), by omega, ?_⟩
    have e : (((a (Fin.last r)).toNat : ℕ) : ℤ) = a (Fin.last r) := Int.toNat_of_nonneg (by omega)
    rw [← zpow_natCast, e]
    simp only [zpow_neg, Finset.prod_inv_distrib]
    exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact ha)

theorem exists_radius_pow_ne_nnnorm [Desingularization.LogResolution.IsPerfectPrimeField k] [IsAlgClosed Ω] (hw : Henselization.IsTrivialOn k Ω (normValuation Ω)) {K : IntermediateField k Ω}
    (hK : IsValuedFunctionFieldOverGround κg K) {ρ : ℝ≥0} (hρ : 1 < ρ) :
    ∃ ru : ℝ≥0, 0 < ru ∧ ru < 1 ∧ 1 < ρ * ru ∧ ∀ m : ℕ, 0 < m → ∀ h ∈ K, ru ^ m ≠ ‖h‖₊ := by
  classical
  obtain ⟨x, hx, hmax⟩ := exists_multiplicativelyIndependentValues_maximal hw hK.1
  have hmax' : ∀ y : Fin (Desingularization.rationalRank (Desingularization.restrict (normValuation Ω) K) + 1) → K, ¬ Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict (normValuation Ω) K) y :=
    fun y hy => by have := hmax _ y hy; omega
  let c : (Fin (Desingularization.rationalRank (Desingularization.restrict (normValuation Ω) K)) → ℤ) → ℝ := fun α => ((∏ i, ‖((x i : K) : Ω)‖₊ ^ α i : ℝ≥0) : ℝ)
  let S : Set ℝ := ⋃ (N : ℕ) (α : Fin (Desingularization.rationalRank (Desingularization.restrict (normValuation Ω) K)) → ℤ), {t : ℝ | 0 ≤ t ∧ t ^ (N + 1) = c α}
  have hS : S.Countable := by
    refine Set.countable_iUnion fun N => Set.countable_iUnion fun α => Set.Subsingleton.countable ?_
    rintro t ⟨ht, ht'⟩ t' ⟨ht2, ht2'⟩
    exact (pow_left_inj₀ ht ht2 (Nat.succ_ne_zero N)).1 (ht'.trans ht2'.symm)
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (zero_lt_one.trans hρ)
  have hlt : (ρ : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hρ)
  obtain ⟨t, ⟨ht1, ht2⟩, htS⟩ : ∃ t ∈ Set.Ioo ((ρ : ℝ)⁻¹) 1, t ∉ S := by
    by_contra hcon
    push_neg at hcon
    have hc : (Set.Ioo ((ρ : ℝ)⁻¹) 1).Countable := hS.mono hcon
    have : Countable (Set.Ioo ((ρ : ℝ)⁻¹) 1) := hc.to_subtype
    have h1 := Cardinal.mk_le_aleph0 (α := Set.Ioo ((ρ : ℝ)⁻¹) 1)
    rw [Cardinal.mk_Ioo_real hlt] at h1
    exact absurd h1 (not_le.2 Cardinal.aleph0_lt_continuum)
  have ht0 : 0 < t := lt_trans (inv_pos.2 hρ0) ht1
  obtain ⟨ru, hru⟩ : ∃ ru : ℝ≥0, (ru : ℝ) = t := ⟨t.toNNReal, Real.coe_toNNReal _ ht0.le⟩
  refine ⟨ru, ?_, ?_, ?_, ?_⟩
  · rw [← NNReal.coe_lt_coe, hru]; exact ht0
  · rw [← NNReal.coe_lt_coe, hru]; exact ht2
  · rw [← NNReal.coe_lt_coe, NNReal.coe_mul, hru]
    have := mul_lt_mul_of_pos_left ht1 hρ0
    rw [mul_inv_cancel₀ hρ0.ne'] at this
    simpa using this
  · intro m hm h hh heq
    by_cases h0 : h = 0
    · subst h0
      have : ru ^ m = 0 := by simpa using heq
      have := congrArg (fun z : ℝ≥0 => (z : ℝ)) this
      simp [hru] at this
      exact absurd this.1 ht0.ne'
    obtain ⟨N, α, hN, hα⟩ := exists_pow_nnnorm_eq_prod_of_maximal hx hmax' ⟨h, hh⟩ (fun e => h0 (congrArg Subtype.val e))
    apply htS
    refine Set.mem_iUnion.2 ⟨m * N - 1, Set.mem_iUnion.2 ⟨α, ht0.le, ?_⟩⟩
    have e : m * N - 1 + 1 = m * N := Nat.sub_add_cancel (Nat.mul_pos hm hN)
    rw [e]
    have h2 : ru ^ (m * N) = ∏ i, ‖((x i : K) : Ω)‖₊ ^ α i := by
      rw [pow_mul, heq]; exact hα
    have h3 := congrArg (fun z : ℝ≥0 => (z : ℝ)) h2
    simp only [NNReal.coe_pow, hru] at h3
    rw [h3]

end PushedPoint
end Desingularization.LogResolution.PushedBall
