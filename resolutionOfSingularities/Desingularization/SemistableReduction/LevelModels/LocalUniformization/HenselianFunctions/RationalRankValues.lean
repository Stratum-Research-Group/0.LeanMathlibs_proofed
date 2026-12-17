import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PushedEmbeddings
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.ValuedFieldConsequences
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace PushedEmbedding
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem restrictValuation_apply (K : IntermediateField k Ω) (f : K) : restrictValuation (normValuation Ω) K f = ‖(f : Ω)‖₊ := rfl

theorem exists_valuesMulIndependent_card_rationalRank [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω] (hw : HenselianValuations.IsAdmissibleBase k Ω (normValuation Ω)) {K : IntermediateField k Ω}
    (hK : Algebra.EssFiniteType k K) :
    ∃ x : Fin (rationalRank k (restrictValuation (normValuation Ω) K)) → K, ValuesMulIndependent k (restrictValuation (normValuation Ω) K) x ∧
      ∀ m (y : Fin m → K), ValuesMulIndependent k (restrictValuation (normValuation Ω) K) y → m ≤ rationalRank k (restrictValuation (normValuation Ω) K) := by
  have hA := (HenselianValuations.HenselizationAndKrasner.abhyankarInequality hw) K hK hw
  have hne : (0 : ℕ) ∈ {m | ∃ x : Fin m → K, ValuesMulIndependent k (restrictValuation (normValuation Ω) K) x} :=
    ⟨Fin.elim0, fun i => i.elim0, fun a _ _ _ => funext fun i => i.elim0⟩
  obtain ⟨x, hx⟩ := Nat.sSup_mem ⟨0, hne⟩ hA.1
  exact ⟨x, hx, fun m y hy => le_csSup hA.1 ⟨y, hy⟩⟩

theorem exists_nnnorm_pow_eq_mul_prod_of_maximal {K : IntermediateField k Ω} {r : ℕ} {x : Fin r → K} (hx : ValuesMulIndependent k (restrictValuation (normValuation Ω) K) x)
    (hmax : ∀ (y : Fin (r + 1) → K), ¬ ValuesMulIndependent k (restrictValuation (normValuation Ω) K) y) (h : K) (hh : h ≠ 0) :
    ∃ (N : ℕ) (α : Fin r → ℤ) (γ : k), 0 < N ∧ γ ≠ 0 ∧
      ‖(h : Ω)‖₊ ^ N = ‖algebraMap k Ω γ‖₊ * ∏ i, ‖(x i : Ω)‖₊ ^ α i := by
  have hy := hmax (Fin.snoc x h)
  simp only [ValuesMulIndependent, Desingularization.SemistableReduction.PositiveCharUniformization.IsValueIndependent, not_and, not_forall] at hy
  have hnz : ∀ i, (Fin.snoc x h : Fin (r+1) → K) i ≠ 0 := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using hh
    · simpa using hx.1 j
  obtain ⟨a, γ, hγ, ha, ha0⟩ := hy hnz
  rw [Fin.prod_univ_castSucc] at ha
  simp only [Fin.snoc_castSucc, Fin.snoc_last, restrictValuation_apply] at ha
  have ha : (∏ i, ‖((x i : K) : Ω)‖₊ ^ a (Fin.castSucc i)) * ‖(h : Ω)‖₊ ^ a (Fin.last r) = ‖algebraMap k Ω γ‖₊ := ha
  have hlast : a (Fin.last r) ≠ 0 := by
    intro h0
    rw [h0, zpow_zero, mul_one] at ha
    apply ha0
    have := hx.2 (fun i => a (Fin.castSucc i)) γ hγ ha
    funext i
    refine Fin.lastCases h0 (fun j => ?_) i
    exact congrFun this j
  have hpos : ∀ i, ‖((x i : K) : Ω)‖₊ ≠ 0 := fun i => by
    simpa using hx.1 i
  have hhpos : ‖(h : Ω)‖₊ ≠ 0 := by simpa using hh
  have hP : (∏ i, ‖((x i : K) : Ω)‖₊ ^ a (Fin.castSucc i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hpos i)
  have hH := zpow_ne_zero (a (Fin.last r)) hhpos
  rcases lt_or_gt_of_ne hlast with hl | hl
  · refine ⟨(-a (Fin.last r)).toNat, fun i => a (Fin.castSucc i), γ⁻¹, by omega, inv_ne_zero hγ, ?_⟩
    have e : ((( -a (Fin.last r)).toNat : ℕ) : ℤ) = -a (Fin.last r) := Int.toNat_of_nonneg (by omega)
    rw [← zpow_natCast, e, zpow_neg]
    rw [map_inv₀, nnnorm_inv, ← ha]
    field_simp
  · refine ⟨(a (Fin.last r)).toNat, fun i => -a (Fin.castSucc i), γ, by omega, hγ, ?_⟩
    have e : (((a (Fin.last r)).toNat : ℕ) : ℤ) = a (Fin.last r) := Int.toNat_of_nonneg (by omega)
    rw [← zpow_natCast, e]
    simp only [zpow_neg, Finset.prod_inv_distrib]
    rw [← ha]
    field_simp

theorem exists_radius_pow_ne_nnnorm [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω] (hw : HenselianValuations.IsAdmissibleBase k Ω (normValuation Ω)) {K : IntermediateField k Ω}
    (hK : IsRankOneValuedFunctionField k (restrictValuation (normValuation Ω) K)) (hcnt : (Set.range fun γ : k => ‖algebraMap k Ω γ‖₊).Countable) {ρ : ℝ≥0} (hρ : 1 < ρ) :
    ∃ ru : ℝ≥0, 0 < ru ∧ ru < 1 ∧ 1 < ρ * ru ∧ ∀ m : ℕ, 0 < m → ∀ h ∈ K, ru ^ m ≠ ‖h‖₊ := by
  classical
  obtain ⟨x, hx, hmax⟩ := exists_valuesMulIndependent_card_rationalRank hw hK.1
  have hmax' : ∀ y : Fin (rationalRank k (restrictValuation (normValuation Ω) K) + 1) → K, ¬ ValuesMulIndependent k (restrictValuation (normValuation Ω) K) y :=
    fun y hy => by have := hmax _ y hy; omega
  let c : (Fin (rationalRank k (restrictValuation (normValuation Ω) K)) → ℤ) → ℝ := fun α => ((∏ i, ‖((x i : K) : Ω)‖₊ ^ α i : ℝ≥0) : ℝ)
  let S : Set ℝ := ⋃ (N : ℕ) (α : Fin (rationalRank k (restrictValuation (normValuation Ω) K)) → ℤ),
    ⋃ g ∈ Set.range (fun γ : k => ‖algebraMap k Ω γ‖₊), {t : ℝ | 0 ≤ t ∧ t ^ (N + 1) = (g : ℝ) * c α}
  have hS : S.Countable := by
    refine Set.countable_iUnion fun N => Set.countable_iUnion fun α => hcnt.biUnion fun g _ => Set.Subsingleton.countable ?_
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
    obtain ⟨N, α, γ, hN, -, hα⟩ := exists_nnnorm_pow_eq_mul_prod_of_maximal hx hmax' ⟨h, hh⟩ (fun e => h0 (congrArg Subtype.val e))
    apply htS
    refine Set.mem_iUnion.2 ⟨m * N - 1, Set.mem_iUnion.2 ⟨α, Set.mem_biUnion ⟨γ, rfl⟩ ⟨ht0.le, ?_⟩⟩⟩
    have e : m * N - 1 + 1 = m * N := Nat.sub_add_cancel (Nat.mul_pos hm hN)
    rw [e]
    have h2 : ru ^ (m * N) = ‖algebraMap k Ω γ‖₊ * ∏ i, ‖((x i : K) : Ω)‖₊ ^ α i := by
      rw [pow_mul, heq]; exact hα
    have h3 := congrArg (fun z : ℝ≥0 => (z : ℝ)) h2
    simp only [NNReal.coe_pow, NNReal.coe_mul, hru] at h3
    rw [h3]

end PushedEmbedding
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
