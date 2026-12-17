import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.RationalFunctionEvaluation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussExtension
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
universe u

variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {s : ℕ}
  {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem norm_eq_of_isGaussTuple {L : IntermediateField k Ω} {u : Fin s → Ω} {c : Fin s → ℝ} (hc : ∀ a, 0 < c a)
    (hG : IsGaussTuple (normValuation Ω) L.val u (fun a => (c a).toNNReal)) (a : Fin s) : ‖u a‖ = c a := by
  have h := congrArg (fun x : ℝ≥0 => (x : ℝ)) (hG.1 a)
  simpa [Real.coe_toNNReal _ (hc a).le] using h

theorem norm_coeff_mul_prod_le_norm_eval₂ {P : K →ₐ[k] Ω} {L : IntermediateField k Ω} {u : Fin s → Ω} {c : Fin s → ℝ} (hc : ∀ a, 0 < c a)
    (hL : IsImageField P L) (hG : IsGaussTuple (normValuation Ω) L.val u (fun a => (c a).toNNReal)) (p : MvPolynomial (Fin s) K)
    (d : Fin s →₀ ℕ) : ‖P (p.coeff d)‖ * ∏ a, c a ^ d a ≤ ‖MvPolynomial.eval₂ (P : K →+* Ω) u p‖ := by
  let PL : K →+* L := (P : K →+* Ω).codRestrict L (fun f => (hL _).2 ⟨f, rfl⟩)
  have h := hG.2 (MvPolynomial.map PL p) d
  rw [MvPolynomial.coeff_map, MvPolynomial.eval₂_map] at h
  have hcomp : ((L.val : L →ₐ[k] Ω) : L →+* Ω).comp PL = (P : K →+* Ω) := RingHom.ext fun _ => rfl
  rw [hcomp] at h
  have h2 := NNReal.coe_le_coe.2 h
  simpa [Real.coe_toNNReal _ (hc _).le, PL] using h2

theorem exists_norm_eval₂_le_norm_coeff_mul_prod {P : K →ₐ[k] Ω} {L : IntermediateField k Ω} {u : Fin s → Ω} {c : Fin s → ℝ} (hc : ∀ a, 0 < c a)
    (hG : IsGaussTuple (normValuation Ω) L.val u (fun a => (c a).toNNReal)) {p : MvPolynomial (Fin s) K} (hp : p ≠ 0) :
    ∃ d ∈ p.support, ‖MvPolynomial.eval₂ (P : K →+* Ω) u p‖ ≤ ‖P (p.coeff d)‖ * ∏ a, c a ^ d a := by
  have hne : p.support.Nonempty := by rwa [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]
  rw [MvPolynomial.eval₂_eq']
  obtain ⟨d, hd, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne
    (fun d => (P : K →+* Ω) (p.coeff d) * ∏ a, u a ^ d a)
  refine ⟨d, hd, hle.trans (le_of_eq ?_)⟩
  simp [norm_prod, norm_pow, norm_eq_of_isGaussTuple hc hG]

theorem coeff_mul_prod_le_eval₂_of_isGaussExtension {i : K →ₐ[k] K'} {v : Fin s → K'} {c : Fin s → ℝ} {η : SeminormPoint vk K} {η' : SeminormPoint vk K'}
    (hR : η.R = ⊤) (hE : IsGaussExtension i v c η η') (p : MvPolynomial (Fin s) K) (d : Fin s →₀ ℕ) :
    η.v (p.coeff d) * ∏ a, c a ^ d a ≤ η'.v (MvPolynomial.eval₂ (i : K →+* K') v p) := by
  have h := hE.2.2.2 p (fun d => by simp [hR]) d
  rwa [radiusPow_eq_prod] at h

theorem exists_eval₂_le_coeff_mul_prod_of_isGaussExtension {i : K →ₐ[k] K'} {v : Fin s → K'} {c : Fin s → ℝ} {η : SeminormPoint vk K} {η' : SeminormPoint vk K'}
    (hR' : η'.R = ⊤) (hE : IsGaussExtension i v c η η') {p : MvPolynomial (Fin s) K} (hp : p ≠ 0) :
    ∃ d ∈ p.support, η'.v (MvPolynomial.eval₂ (i : K →+* K') v p) ≤ η.v (p.coeff d) * ∏ a, c a ^ d a := by
  have hne : p.support.Nonempty := by rwa [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]
  rw [MvPolynomial.eval₂_eq']
  obtain ⟨d, hd, hle⟩ := exists_mem_toFun_sum_le η' hR' hne (fun d => (i : K →+* K') (p.coeff d) * ∏ a, v a ^ d a)
  refine ⟨d, hd, hle.trans (le_of_eq ?_)⟩
  rw [toFun_mul η' hR', toFun_prod η' hR']
  simp only [toFun_pow η' hR', hE.2.2.1]
  rw [hE.1.2]
  rfl

theorem norm_eval₂_eq_toFun_eval₂ {i : K →ₐ[k] K'} {v : Fin s → K'} {c : Fin s → ℝ} {η : SeminormPoint vk K} {η' : SeminormPoint vk K'}
    {P : K →ₐ[k] Ω} {L : IntermediateField k Ω} {u : Fin s → Ω} (hc : ∀ a, 0 < c a)
    (hP : IsIsometricEmbedding η P) (hR' : η'.R = ⊤) (hL : IsImageField P L) (hE : IsGaussExtension i v c η η')
    (hG : IsGaussTuple (normValuation Ω) L.val u (fun a => (c a).toNNReal)) (p : MvPolynomial (Fin s) K) :
    ‖MvPolynomial.eval₂ (P : K →+* Ω) u p‖ = η'.v (MvPolynomial.eval₂ (i : K →+* K') v p) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [toFun_zero]
  apply le_antisymm
  · obtain ⟨d, -, h⟩ := exists_norm_eval₂_le_norm_coeff_mul_prod (P := P) hc hG hp
    refine h.trans ?_
    rw [hP.2.1]
    exact coeff_mul_prod_le_eval₂_of_isGaussExtension hP.1 hE p d
  · obtain ⟨d, -, h⟩ := exists_eval₂_le_coeff_mul_prod_of_isGaussExtension hR' hE hp
    refine h.trans ?_
    rw [← hP.2.1]
    exact norm_coeff_mul_prod_le_norm_eval₂ hc hL hG p d

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussExtension
