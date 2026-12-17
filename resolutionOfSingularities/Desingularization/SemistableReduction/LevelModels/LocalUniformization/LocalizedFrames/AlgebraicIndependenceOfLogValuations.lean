import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.PatchingAndBoundingIdeals
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.TrivialModel
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.LogUniformizerValue
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.AbhyankarInequalityForAllFrames
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u

theorem algebraicIndependent_of_linearIndependent_log_valuation {k S K : Type u} [Field k] [CommRing S] [CommRing K] [Algebra k K] (ι : S →+* K)
    (hι : Function.Injective ι) (c : k → S) (hc : ∀ a, ι (c a) = algebraMap k K a) (v : Valuation S NNReal) (r : ℕ)
    (f : Fin r → Sˣ) (γ : ℝ)
    (hk : ∀ a : k, a ≠ 0 → v (c a) ≠ 0 ∧ ∃ q : ℚ, Real.log (v (c a) : ℝ) = q * γ)
    (hf : LinearIndependent ℚ (Fin.cons γ (fun i => Real.log (v (f i) : ℝ)) : Fin (r + 1) → ℝ)) :
    AlgebraicIndependent k (fun i => ι (f i : S)) := by
  classical
  have hne : ∀ i, v (f i : S) ≠ 0 := fun i h => by
    have e := v.map_mul (f i : S) (↑(f i)⁻¹)
    rw [Units.mul_inv, v.map_one, h, zero_mul] at e
    exact one_ne_zero e
  rw [algebraicIndependent_iff]
  intro p hp
  by_contra hne'
  let T : (Fin r →₀ ℕ) → S := fun d => c (p.coeff d) * ∏ i, (f i : S) ^ d i
  have hpos : ∀ i, 0 < (v (f i) : ℝ) := fun i =>
    NNReal.coe_pos.2 (pos_iff_ne_zero.2 (hne i))
  have hcne : ∀ d ∈ p.support, v (c (p.coeff d)) ≠ 0 := fun d hd => (hk _ (MvPolynomial.mem_support_iff.1 hd)).1
  have hT : ∀ d, v (T d) = v (c (p.coeff d)) * ∏ i, v (f i) ^ d i := fun d => by
    simp only [T, map_mul, map_prod, map_pow]
  have hT0 : ∀ d ∈ p.support, v (T d) ≠ 0 := fun d hd => by
    rw [hT]
    exact mul_ne_zero (hcne d hd) (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hne i))
  have hlog : ∀ d ∈ p.support, Real.log (v (T d) : ℝ) =
      Real.log (v (c (p.coeff d)) : ℝ) + ∑ i, (d i : ℝ) * Real.log (v (f i) : ℝ) := fun d hd => by
    rw [hT d, NNReal.coe_mul, Real.log_mul (NNReal.coe_ne_zero.2 (hcne d hd))
      (NNReal.coe_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hne i))), NNReal.coe_prod,
      Real.log_prod (fun i _ => by rw [NNReal.coe_pow]; exact (pow_pos (hpos i) _).ne')]
    simp [Real.log_pow]
  have hsum : ∑ d ∈ p.support, T d = 0 := by
    apply hι
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq'] at hp
    rw [map_zero, ← hp, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [T, map_mul, map_prod, map_pow, hc]
  obtain ⟨d, hd, d', hd', hdd, e⟩ := exists_ne_valuation_eq_of_sum_eq_zero v p.support T (MvPolynomial.support_nonempty.2 hne') hT0 hsum
  obtain ⟨q, hq⟩ := (hk _ (MvPolynomial.mem_support_iff.1 hd)).2
  obtain ⟨q', hq'⟩ := (hk _ (MvPolynomial.mem_support_iff.1 hd')).2
  have e' := hlog d hd
  rw [e, hlog d' hd', hq, hq'] at e'
  have h := Fintype.linearIndependent_iff.1 hf (Fin.cons (q - q') (fun i => (d i : ℚ) - d' i)) (by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, sub_smul, Finset.sum_sub_distrib, Rat.smul_def, Rat.cast_natCast]
    linarith)
  apply hdd
  ext i
  have h2 := h i.succ
  rw [Fin.cons_succ] at h2
  exact_mod_cast sub_eq_zero.1 h2

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem toFun_zero (w : SeminormPoint vk K) : w.v 0 = 0 := (w.supp 0 w.R.zero_mem).2 (fun h => h.2.1 rfl)

noncomputable def valuation (w : SeminormPoint vk K) : Valuation w.R NNReal where
  toFun x := (⟨w.v x, w.nonneg _⟩ : NNReal)
  map_zero' := Subtype.ext (show w.v ((0 : w.R) : K) = (0 : ℝ) from toFun_zero w)
  map_one' := Subtype.ext (show w.v ((1 : w.R) : K) = (1 : ℝ) from w.one)
  map_mul' x y := Subtype.ext (show w.v ((x * y : w.R) : K) = w.v x * w.v y from w.mul x x.2 y y.2)
  map_add_le_max' x y := by
    have hs := w.add x x.2 y y.2
    rcases le_total (w.v x) (w.v y) with h | h
    · exact le_max_of_le_right (NNReal.coe_le_coe.1
        (show w.v ((x + y : w.R) : K) ≤ w.v y from hs.trans (max_le h le_rfl)))
    · exact le_max_of_le_left (NNReal.coe_le_coe.1
        (show w.v ((x + y : w.R) : K) ≤ w.v x from hs.trans (max_le le_rfl h)))

theorem coe_valuation (w : SeminormPoint vk K) (x : w.R) : ((valuation w x : NNReal) : ℝ) = w.v x := rfl

theorem toFun_algebraMap_pos_and_exists_rat_log_eq (w : SeminormPoint vk K) (a : k) (ha : a ≠ 0) :
    0 < w.v (algebraMap k K a) ∧ ∃ q : ℚ, Real.log (w.v (algebraMap k K a)) = q * logUniformizerValue vk := by
  rcases w.triv with h | h
  · rw [h a]
    exact ⟨base_valuation_pos vk ha, exists_rat_log_eq_mul_logUniformizerValue vk a ha⟩
  · rw [h a ha]
    exact ⟨one_pos, 0, by rw [Real.log_one, Rat.cast_zero, zero_mul]⟩

theorem algebraMap_mem_support (w : SeminormPoint vk K) (a : k) : algebraMap k K a ∈ w.R := by
  by_cases ha : a = 0
  · rw [ha, map_zero]; exact w.R.zero_mem
  · by_contra h
    exact (toFun_algebraMap_pos_and_exists_rat_log_eq w a ha).1.ne' (w.junk _ h)

def const (w : SeminormPoint vk K) (a : k) : w.R := ⟨algebraMap k K a, algebraMap_mem_support w a⟩

theorem valuation_const_ne_zero_and_exists_rat_log_eq (w : SeminormPoint vk K) (a : k) (ha : a ≠ 0) :
    valuation w (const w a) ≠ 0 ∧ ∃ q : ℚ, Real.log ((valuation w (const w a) : NNReal) : ℝ) = q * logUniformizerValue vk :=
  ⟨fun e => (toFun_algebraMap_pos_and_exists_rat_log_eq w a ha).1.ne' (congrArg NNReal.toReal e), (toFun_algebraMap_pos_and_exists_rat_log_eq w a ha).2⟩

noncomputable def unitOfPos (w : SeminormPoint vk K) {f : K} (hf : f ∈ w.R) (hp : 0 < w.v f) : w.Rˣ := by
  have h : IsUnitIn w.R f := by
    by_contra h; exact hp.ne' ((w.supp f hf).2 h)
  exact ⟨⟨f, hf⟩, ⟨f⁻¹, h.2.2⟩, by ext; simp [mul_inv_cancel₀ h.2.1], by ext; simp [inv_mul_cancel₀ h.2.1]⟩

theorem coe_unitOfPos (w : SeminormPoint vk K) {f : K} (hf : f ∈ w.R) (hp : 0 < w.v f) :
    ((unitOfPos w hf hp : w.R) : K) = f := rfl
end

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.AbhyankarInequalityForAllFrames
