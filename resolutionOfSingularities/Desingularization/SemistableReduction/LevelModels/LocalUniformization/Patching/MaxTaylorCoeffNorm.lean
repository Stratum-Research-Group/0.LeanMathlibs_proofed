import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.SupOnBall
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogOrderNumericalProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : EquivariantVarietyWithBoundary vk K j}

theorem isPoint_of_mem_normalizedBlowup (L : AlgebraicLemmas vk) {s : IdealSheaf vk K} (hs : F.IsAdmissibleIdeal F.X s) {R : Subalgebra vk.integer K} (hR : R ∈ normalizedBlowup F.X s) :
    CommutativeAlgebra.IsPoint R := by
  obtain ⟨⟨S, -, -, hch, e⟩, -⟩ := (L.standing_hypotheses.nv K j F F.X s F.var F.inv hs.1 hs.2.1).1
  rw [e] at hR
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
  exact ⟨A, hch A hA, hRA⟩

theorem exists_isLogTranslation_hasCoeffsIn (L : AlgebraicLemmas vk) {s : IdealSheaf vk K} (hs : F.IsAdmissibleIdeal F.X s) {R : Subalgebra vk.integer K} (hR : R ∈ normalizedBlowup F.X s)
    (c : LogCoordinates R (pullback F.X F.π R)) :
    ∃ τ : K →ₐ[k] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K, (∀ f, constantCoeff (τ f) = f) ∧
      IsLogTranslation c 1 τ ∧ ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f) := by
  obtain ⟨τ, h0, hT, hR'⟩ := (L.taylorPt K (pullback F.X F.π) R (isPoint_of_mem_normalizedBlowup L hs hR) c).1 1
  exact ⟨τ, h0, hT, hR' (one_mem _)⟩

theorem mem_and_toFun_le_idealNorm_of_mem_pullback (H : StandingHypotheses vk) {R₀ R : Subalgebra vk.integer K} {w : SeminormPoint vk K} (C : HasUniqueCenterIn F w R₀) {s J : IdealSheaf vk K}
    (hcn : IsCenterOnModel F s w R) (hJ : F.IsAdmissibleIdeal F.X J) : ∀ f ∈ pullback F.X J R, f ∈ R ∧ w.v f ≤ idealNorm F.X J w := by
  obtain ⟨-, p, m⟩ := C.exists_toFun_eq_idealNorm_and_le H hJ
  rw [C.pullback_eq_span hcn.2 (C.le_of_center hcn)]
  exact toFun_le_of_mem_span hcn.2 (fun x hx => C.le_of_center hcn (apply_subset_of_isCoherentIdealSheaf F.inv hJ.1 C.mem hx)) p.le m

theorem exists_mem_pullback_toFun_eq_idealNorm (H : StandingHypotheses vk) {R₀ R : Subalgebra vk.integer K} {w : SeminormPoint vk K} (C : HasUniqueCenterIn F w R₀) {s J : IdealSheaf vk K}
    (hcn : IsCenterOnModel F s w R) (hJ : F.IsAdmissibleIdeal F.X J) : ∃ f ∈ pullback F.X J R, w.v f = idealNorm F.X J w := by
  obtain ⟨⟨f, hf, e⟩, -, -⟩ := C.exists_toFun_eq_idealNorm_and_le H hJ
  rw [C.pullback_eq_span hcn.2 (C.le_of_center hcn)]
  exact ⟨f, Submodule.subset_span hf, e⟩

theorem modelBoundsIdealAt_iff (L : AlgebraicLemmas vk) (T : TaylorMapComputesNorms vk) {s J : IdealSheaf vk K} (hs : F.IsAdmissibleIdeal F.X s) (hJ : F.IsAdmissibleIdeal F.X J) {w : SeminormPoint vk K}
    (hw : w ∈ F.tube F.X) : ModelBoundsIdealAt F s J w ↔ HasLogCoordinatesAtCenter F s w ∧ supNormOnBall F s J 1 w ≤ idealNorm F.X J w := by
  constructor
  · rintro ⟨R, hR, hc, c, τ, h0, hT, hP⟩
    have hcn : IsCenterOnModel F s w R := ⟨hR, hc⟩
    refine ⟨⟨R, hcn, ⟨c⟩⟩, ?_⟩
    obtain ⟨hb, f, hf, d, e⟩ := (T K j F s J hs hJ w hw R hcn c τ h0 hT).2 1 zero_le_one le_rfl
    rw [← e, one_pow, mul_one]
    refine le_trans ?_ (hP f hf)
    show _ ≤ ⨆ d, w.v (coeff d (τ f))
    refine le_ciSup (f := fun d => w.v (coeff d (τ f))) ⟨supNormOnBall F s J 1 w, ?_⟩ d
    rintro _ ⟨d', rfl⟩
    have := hb f hf d'
    rwa [one_pow, mul_one] at this
  · rintro ⟨⟨R, hcn, ⟨c⟩⟩, hle⟩
    obtain ⟨τ, h0, hT, -⟩ := exists_isLogTranslation_hasCoeffsIn L hs hcn.1 c
    refine ⟨R, hcn.1, hcn.2, c, τ, h0, hT, fun f hf => ?_⟩
    show (⨆ d, w.v (coeff d (τ f))) ≤ _
    refine (ciSup_le fun d => ?_).trans hle
    have := ((T K j F s J hs hJ w hw R hcn c τ h0 hT).2 1 zero_le_one le_rfl).1 f hf d
    rwa [one_pow, mul_one] at this

theorem maxTaylorCoeffNorm_properties_of_hasLogCoordinatesAtCenter (L : AlgebraicLemmas vk) (T : TaylorMapComputesNorms vk) {s J : IdealSheaf vk K} (hs : F.IsAdmissibleIdeal F.X s) (hJ : F.IsAdmissibleIdeal F.X J) {w : SeminormPoint vk K}
    (hw : w ∈ F.tube F.X) (hg : HasLogCoordinatesAtCenter F s w) :
    maxTaylorCoeffNorm F s J 0 w = idealNorm F.X J w ∧ 0 < idealNorm F.X J w ∧ Monotone (fun n => maxTaylorCoeffNorm F s J n w) ∧
    (∀ n, maxTaylorCoeffNorm F s J n w ≤ supNormOnBall F s J 1 w) ∧ supNormOnBall F s J 1 w ≤ 1 ∧ supNormOnBall F s J 0 w = idealNorm F.X J w ∧
    (∀ r, 0 ≤ r → r ≤ 1 → (∀ n, maxTaylorCoeffNorm F s J n w * r ^ n ≤ supNormOnBall F s J r w) ∧ ∃ n, maxTaylorCoeffNorm F s J n w * r ^ n = supNormOnBall F s J r w) ∧
    (∀ r r', 0 ≤ r → r ≤ r' → r' ≤ 1 → supNormOnBall F s J r w ≤ supNormOnBall F s J r' w) ∧
    (∀ t, (∀ r, 0 ≤ r → r < 1 → supNormOnBall F s J r w ≤ t) → supNormOnBall F s J 1 w ≤ t) := by
  obtain ⟨R₀, C⟩ := exists_hasUniqueCenterIn L.standing_hypotheses hw
  obtain ⟨R, hcn, ⟨c⟩⟩ := hg
  obtain ⟨τ, h0, hT, hco⟩ := exists_isLogTranslation_hasCoeffsIn L hs hcn.1 c
  have TT := T K j F s J hs hJ w hw R hcn c τ h0 hT
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := maxCoeff_supOnBall_properties_of_attained (pullback F.X J R) (fun f d => w.v (coeff d (τ f)))
    (fun f d => w.nonneg _) (fun n => maxTaylorCoeffNorm F s J n w) (fun r => supNormOnBall F s J r w) TT.1 TT.2
  have hP := mem_and_toFun_le_idealNorm_of_mem_pullback L.standing_hypotheses C hcn hJ
  obtain ⟨f₀, hf₀, e₀⟩ := exists_mem_pullback_toFun_eq_idealNorm L.standing_hypotheses C hcn hJ
  have D0 : maxTaylorCoeffNorm F s J 0 w = idealNorm F.X J w := by
    obtain ⟨f, hf, d, hd, e⟩ := (TT.1 0).2
    have hd0 : d = 0 := (Finsupp.degree_eq_zero_iff d).1 (Nat.le_zero.1 hd)
    subst hd0
    rw [coeff_zero_eq_constantCoeff_apply, h0] at e
    refine le_antisymm ?_ ?_
    · rw [← e]; exact (hP f hf).2
    · have := (TT.1 0).1 f₀ hf₀ 0 (by simp)
      rwa [coeff_zero_eq_constantCoeff_apply, h0, e₀] at this
  refine ⟨D0, (C.exists_toFun_eq_idealNorm_and_le L.standing_hypotheses hJ).2.1, m1, m2, ?_, m3.trans D0, m4, m5, m6⟩
  obtain ⟨f, hf, d, e⟩ := (TT.2 1 zero_le_one le_rfl).2
  rw [← e, one_pow, mul_one]
  exact (hcn.2.2 _ (hco f (hP f hf).1 d)).1

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogOrderNumericalProperties
