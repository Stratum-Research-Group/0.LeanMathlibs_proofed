import Desingularization.SemistableReduction.LocalDominatingModels.LocalDominatingModels
import Desingularization.SemistableReduction.Patching.NormalizedBlowupModel
namespace Desingularization.SemistableReduction.Cubes.AbhyankarInequalityForAllFrames
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u

theorem algebraicIndependent_of_linearIndependent_log_valuation {k S : Type u} [Field k] [CommRing S] [Algebra k S] (v : Valuation S NNReal) (r : ℕ)
    (f : Fin r → Sˣ) (hk : ∀ a : k, a ≠ 0 → v (algebraMap k S a) = 1)
    (hf : LinearIndependent ℚ (fun i => Real.log (v (f i) : ℝ))) :
    AlgebraicIndependent k (fun i => (f i : S)) := by
  classical
  have hne : ∀ i, v (f i : S) ≠ 0 := fun i h => by
    have e := v.map_mul (f i : S) (↑(f i)⁻¹)
    rw [Units.mul_inv, v.map_one, h, zero_mul] at e
    exact one_ne_zero e
  rw [algebraicIndependent_iff]
  intro p hp
  by_contra hne'
  let T : (Fin r →₀ ℕ) → S := fun d => algebraMap k S (p.coeff d) * ∏ i, (f i : S) ^ d i
  have hpos : ∀ i, 0 < (v (f i) : ℝ) := fun i =>
    NNReal.coe_pos.2 (pos_iff_ne_zero.2 (hne i))
  have hT : ∀ d ∈ p.support, v (T d) = ∏ i, v (f i) ^ d i := fun d hd => by
    simp only [T, map_mul, map_prod, map_pow, hk _ (MvPolynomial.mem_support_iff.1 hd), one_mul]
  have hlog : ∀ d ∈ p.support, Real.log (v (T d) : ℝ) = ∑ i, (d i : ℝ) * Real.log (v (f i) : ℝ) :=
    fun d hd => by
    rw [hT d hd, NNReal.coe_prod, Real.log_prod (fun i _ => by
      rw [NNReal.coe_pow]; exact (pow_pos (hpos i) _).ne')]
    simp [Real.log_pow]
  have hinj : ∀ d ∈ p.support, ∀ d' ∈ p.support, v (T d) = v (T d') → d = d' := fun d hd d' hd' e => by
    have e' := hlog d hd
    rw [e, hlog d' hd'] at e'
    have := Fintype.linearIndependent_iff.1 hf (fun i => (d i : ℚ) - d' i) (by
      simp only [sub_smul, Finset.sum_sub_distrib, Rat.smul_def, Rat.cast_natCast]
      linarith)
    ext i
    exact_mod_cast sub_eq_zero.1 (this i)
  obtain ⟨d, hd, hmax⟩ := p.support.exists_max_image (fun d => v (T d)) (MvPolynomial.support_nonempty.2 hne')
  have hsum : v (∑ d ∈ p.support, T d) = v (T d) := by
    refine v.map_sum_eq_of_lt hd ?_
    intro d' hd'
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hd'
    exact lt_of_le_of_ne (hmax d' hd'.1) fun e => hd'.2 (hinj _ hd'.1 _ hd e)
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq'] at hp
  rw [show ∑ d ∈ p.support, T d = 0 from hp, map_zero, hT d hd] at hsum
  exact Finset.prod_ne_zero_iff.2 (fun i _ => pow_ne_zero _ (hne i)) hsum.symm

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem toFun_zero (w : Desingularization.LogRegularModels.SeminormPoint k K) : w.v 0 = 0 := (w.supp 0 w.R.zero_mem).2 (fun h => h.2.1 rfl)

noncomputable def valuation (w : Desingularization.LogRegularModels.SeminormPoint k K) : Valuation w.R NNReal where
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

theorem coe_valuation_apply (w : Desingularization.LogRegularModels.SeminormPoint k K) (x : w.R) : ((valuation w x : NNReal) : ℝ) = w.v x := rfl

theorem toFun_algebraMap (w : Desingularization.LogRegularModels.SeminormPoint k K) (a : k) (ha : a ≠ 0) : w.v (algebraMap k K a) = 1 := by
  have h1 := w.mul (algebraMap k K a) (w.R.algebraMap_mem a) (algebraMap k K a⁻¹) (w.R.algebraMap_mem _)
  rw [← map_mul, mul_inv_cancel₀ ha, map_one, w.one] at h1
  have := w.triv a
  have := w.triv a⁻¹
  have := w.nonneg (algebraMap k K a)
  have := w.nonneg (algebraMap k K a⁻¹)
  nlinarith

theorem valuation_algebraMap (w : Desingularization.LogRegularModels.SeminormPoint k K) (a : k) (ha : a ≠ 0) : valuation w (algebraMap k w.R a) = 1 := by
  ext; exact toFun_algebraMap w a ha

noncomputable def unitOfValuationPos (w : Desingularization.LogRegularModels.SeminormPoint k K) {f : K} (hf : f ∈ w.R) (hp : 0 < w.v f) : w.Rˣ := by
  have h : Desingularization.LogRegularModels.IsUnitIn w.R f := by
    by_contra h; exact hp.ne' ((w.supp f hf).2 h)
  exact ⟨⟨f, hf⟩, ⟨f⁻¹, h.2.2⟩, by ext; simp [mul_inv_cancel₀ h.2.1], by ext; simp [inv_mul_cancel₀ h.2.1]⟩

theorem coe_unitOfValuationPos (w : Desingularization.LogRegularModels.SeminormPoint k K) {f : K} (hf : f ∈ w.R) (hp : 0 < w.v f) :
    ((unitOfValuationPos w hf hp : w.R) : K) = f := rfl
end

end Desingularization.SemistableReduction.Cubes.AbhyankarInequalityForAllFrames
