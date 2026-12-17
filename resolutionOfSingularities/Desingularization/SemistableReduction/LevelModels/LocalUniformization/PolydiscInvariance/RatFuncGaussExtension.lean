import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.RationalFunctionEmbedding
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfNotBallInvariant
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

local instance (priority := high) instAlgebraIntegerRatFunc : Algebra vk.integer (RatFunc K) := Algebra.ofSubsemiring vk.integer

structure IsRatFuncGaussExtension (η₁ : SeminormPoint vk K) (m₀ : ℝ) (η₁p : SeminormPoint vk (RatFunc K)) (R₁ : Subalgebra vk.integer (RatFunc K)) (R : Subalgebra vk.integer K) : Prop where
  gext : IsGaussExtension (toRatFunc k K) ![RatFunc.X] ![m₀] η₁ η₁p
  top : η₁p.R = ⊤
  top₁ : η₁.R = ⊤
  res : ∀ f, η₁p.v (toRatFunc k K f) = η₁.v f
  vX : η₁p.v RatFunc.X = m₀
  cen : η₁p.HasCenter R₁
  loc : IsLocalSubalgebra R₁
  dom : Dominates R₁ (R.map (toRatFunc k K))
  X_mem : RatFunc.X ∈ R₁
  m_pos : 0 < m₀

theorem isFamilyAt_extendPresentation (hGE : GaussExtensionProperties vk) (hAW : SeparableAlgebraicityOfWords vk) {η η₁ : SeminormPoint vk K} {m₀ : ℝ} {η₁p : SeminormPoint vk (RatFunc K)}
    {R₁ : Subalgebra vk.integer (RatFunc K)} {R S : Subalgebra vk.integer K} (hU : IsRatFuncGaussExtension η₁ m₀ η₁p R₁ R) (q : LocalPresentation vk K)
    (hq : IsFamilyAt η R S q) (hT1 : η₁.v q.T ≤ 1) (hfix : IsInvariantUnderUnitPolydisc η₁ q.τ) :
    IsFamilyAt η₁p R₁ (Algebra.adjoin vk.integer (toRatFunc k K '' (S : Set K) ∪ Set.range ![RatFunc.X])) (extendPresentation hGE isPurelyTranscendentalBy_toRatFunc_X q) := by
  have hx : IsExtensionFixing (toRatFunc k K) ![RatFunc.X] q.τ (exists_isExtensionFixing_presentation hGE isPurelyTranscendentalBy_toRatFunc_X q).choose :=
    (exists_isExtensionFixing_presentation hGE isPurelyTranscendentalBy_toRatFunc_X q).choose_spec.choose_spec.choose_spec.1
  refine ⟨extendPresentation_hasGroupLaw hGE isPurelyTranscendentalBy_toRatFunc_X q hq.grp, ?_, ?_, ?_, ?_⟩
  · show η₁p.v (toRatFunc k K q.T) ≤ 1
    rw [hU.res]; exact hT1
  · show IsInvariantUnderPolydisc η₁p (fun _ => 1) (exists_isExtensionFixing_presentation hGE isPurelyTranscendentalBy_toRatFunc_X q).choose
    exact (hGE.invariantWithRadius_iff q.τ _ isPurelyTranscendentalBy_toRatFunc_X hU.gext (fun _ => by simp [hU.m_pos.le]) (fun _ => zero_le_one) q.id0 hx).2 hfix
  · exact RationalFunctionExtension.isFractionSubalgebra_of_isPurelyTranscendentalBy (toRatFunc k K) ![RatFunc.X] isPurelyTranscendentalBy_toRatFunc_X S hq.frac _
      (fun f hf => Algebra.subset_adjoin (Or.inl ⟨f, hf, rfl⟩)) (fun a => Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩))
  · show IsInHenselization R₁ _ (exists_isExtensionFixing_presentation hGE isPurelyTranscendentalBy_toRatFunc_X q).choose
    exact hAW.car_ext (toRatFunc k K) ![RatFunc.X] q.τ _ hx hU.loc hU.dom
      (fun a => by rw [Fin.fin_one_eq_zero a]; exact hU.X_mem) hq.car isPurelyTranscendentalBy_toRatFunc_X

theorem torusPresentation_mem_polynomialSubalgebra (hPowerSeriesExtensionProperties : PowerSeriesExtensionProperties vk) (hlev : ∃ K₀ : Subfield K, IsFieldOfDefinition vk K₀) (A : Subalgebra vk.integer K) :
    ∀ f ∈ Algebra.adjoin vk.integer (toRatFunc k K '' (A : Set K) ∪ {RatFunc.X}), (torusPresentation hPowerSeriesExtensionProperties hlev isPurelyTranscendentalBy_toRatFunc_X).τ f ∈
      polynomialSubalgebra (Algebra.adjoin vk.integer (toRatFunc k K '' (A : Set K) ∪ {RatFunc.X})) (Fin 1) := by
  set A₁ := Algebra.adjoin vk.integer (toRatFunc k K '' (A : Set K) ∪ {RatFunc.X})
  have hle : A₁ ≤ (polynomialSubalgebra A₁ (Fin 1)).comap
      (((torusPresentation hPowerSeriesExtensionProperties hlev isPurelyTranscendentalBy_toRatFunc_X).τ : RatFunc K →ₐ[k] MvPowerSeries (Fin 1) (RatFunc K)).restrictScalars vk.integer) := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨a, ha, rfl⟩ | h)
    · show (torusPresentation hPowerSeriesExtensionProperties hlev isPurelyTranscendentalBy_toRatFunc_X).τ (toRatFunc k K a) ∈ polynomialSubalgebra A₁ (Fin 1)
      rw [torusPresentation_expansion_apply]
      exact Algebra.subset_adjoin (Or.inl ⟨_, Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩), rfl⟩)
    · rw [Set.mem_singleton_iff] at h; subst h
      show (torusPresentation hPowerSeriesExtensionProperties hlev isPurelyTranscendentalBy_toRatFunc_X).τ RatFunc.X ∈ polynomialSubalgebra A₁ (Fin 1)
      rw [torusPresentation_expansion_variable]
      refine Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl ⟨_, Algebra.subset_adjoin (Or.inr rfl), rfl⟩))
        (Subalgebra.add_mem _ (Subalgebra.one_mem _) (Algebra.subset_adjoin (Or.inr ⟨0, rfl⟩)))
  intro f hf; exact hle hf

theorem isFamilyAt_torusPresentation (hGE : GaussExtensionProperties vk) (hPowerSeriesExtensionProperties : PowerSeriesExtensionProperties vk) (hlev : ∃ K₀ : Subfield K, IsFieldOfDefinition vk K₀) {η₁ : SeminormPoint vk K} {m₀ : ℝ} {η₁p : SeminormPoint vk (RatFunc K)}
    {R₁ : Subalgebra vk.integer (RatFunc K)} {R : Subalgebra vk.integer K} (hU : IsRatFuncGaussExtension η₁ m₀ η₁p R₁ R) (A : Subalgebra vk.integer K)
    (hA₁ : Algebra.adjoin vk.integer (toRatFunc k K '' (A : Set K) ∪ {RatFunc.X}) ≤ R₁)
    (hfrac : IsFractionSubalgebra (Algebra.adjoin vk.integer (toRatFunc k K '' (A : Set K) ∪ {RatFunc.X})))
    {ι : Type} (x : ι → K) (hx : IsSeparablyGenerated vk x) :
    IsFamilyAt η₁p R₁ (Algebra.adjoin vk.integer (toRatFunc k K '' (A : Set K) ∪ {RatFunc.X})) (torusPresentation hPowerSeriesExtensionProperties hlev isPurelyTranscendentalBy_toRatFunc_X) := by
  refine ⟨?_, ?_, ?_, hfrac, isInHenselization_of_map_mem_polynomialSubalgebra hA₁ (torusPresentation_mem_polynomialSubalgebra hPowerSeriesExtensionProperties hlev A) (ExtensionFixing.exists_isFieldOfDefinition_of_isPurelyTranscendentalBy isPurelyTranscendentalBy_toRatFunc_X hlev)⟩
  · refine hPowerSeriesExtensionProperties.grp (torusPresentation hPowerSeriesExtensionProperties hlev isPurelyTranscendentalBy_toRatFunc_X) ![RatFunc.X] (fun a => toRatFunc k K (x a))
      (isSeparablyGenerated_sum_elim_swap (RationalFunctionExtension.isSeparablyGenerated_sumElim_of_isPurelyTranscendentalBy (toRatFunc k K) ![RatFunc.X] x isPurelyTranscendentalBy_toRatFunc_X hx)) (fun a => ?_) (fun b => torusPresentation_expansion_apply hPowerSeriesExtensionProperties hlev isPurelyTranscendentalBy_toRatFunc_X _)
    rw [Fin.fin_one_eq_zero a]
    simp only [Matrix.cons_val_fin_one, if_true]
    rw [torusPresentation_expansion_variable, map_one, one_mul]
  · show η₁p.v 1 ≤ 1
    rw [η₁p.one]
  · exact hGE.tor _ isPurelyTranscendentalBy_toRatFunc_X hU.gext (fun _ => by simp [hU.m_pos.le]) (torusPresentation_expansion_apply hPowerSeriesExtensionProperties hlev isPurelyTranscendentalBy_toRatFunc_X)
      (fun a => by rw [Fin.fin_one_eq_zero a]; exact scalesByUnit_torusPresentation hPowerSeriesExtensionProperties hlev isPurelyTranscendentalBy_toRatFunc_X)

theorem isFamilyAt_mk_of_isScaledExtension (hGE : GaussExtensionProperties vk) (hPowerSeriesExtensionProperties : PowerSeriesExtensionProperties vk) (hWeightedBoundProperties : WeightedBoundProperties vk) {η₁ : SeminormPoint vk K} {m₀ : ℝ} {η₁p : SeminormPoint vk (RatFunc K)}
    {R₁ : Subalgebra vk.integer (RatFunc K)} {R : Subalgebra vk.integer K} (hU : IsRatFuncGaussExtension η₁ m₀ η₁p R₁ R) (hm1 : m₀ ≤ 1) {n : ℕ}
    (qr : PowerSeriesHom vk K (Fin n)) (xr : Fin n → K) (εr : Fin n → Bool) (hb : IsTranslationBall vk qr xr εr)
    (hfix : IsInvariantUnderPolydisc η₁ (fun _ => m₀) qr) (S : Subalgebra vk.integer (RatFunc K)) (ψ : PowerSeriesHom vk (RatFunc K) (Fin n))
    (hψ : IsScaledExtension (toRatFunc k K) RatFunc.X qr ψ) (hcar : IsInHenselization R₁ S ψ) (hfrac : IsFractionSubalgebra S)
    (hψl : MapsFieldOfDefinitionToPowerSeries vk ψ) :
    IsFamilyAt η₁p R₁ S (LocalPresentation.mk n ψ hψ.1 RatFunc.X εr hψ.2.2 hψl) := by
  refine ⟨?_, ?_, ?_, hfrac, hcar⟩
  · refine hPowerSeriesExtensionProperties.grp _ (fun a => toRatFunc k K (xr a)) ![RatFunc.X] (RationalFunctionExtension.isSeparablyGenerated_sumElim_of_isPurelyTranscendentalBy (toRatFunc k K) ![RatFunc.X] xr isPurelyTranscendentalBy_toRatFunc_X hb.2.1)
      (isTranslationBy_of_isScaledExtension hψ hb.2.2.2.1) (fun b => ?_)
    rw [Fin.fin_one_eq_zero b]; exact hψ.2.2
  · show η₁p.v RatFunc.X ≤ 1
    rw [hU.vX]; exact hm1
  · obtain ⟨q1, hq1m, hq1⟩ := (hGE.extM isPurelyTranscendentalBy_toRatFunc_X).1 qr hb.1
    have e := isScaledExtension_eq_rescaleBy isPurelyTranscendentalBy_toRatFunc_X hψ hq1 hWeightedBoundProperties hq1m
    have hf1 : IsInvariantUnderPolydisc η₁p (fun _ => m₀) q1 :=
      (hGE.invariantWithRadius_iff qr q1 isPurelyTranscendentalBy_toRatFunc_X hU.gext (fun _ => by simp [hU.m_pos.le]) (fun _ => hU.m_pos.le) hb.1 hq1).2 hfix
    have hXu : IsUnitIn η₁p.R RatFunc.X := by
      rw [hU.top]; exact ExtensionFixing.isUnitIn_top RatFunc.X_ne_zero
    intro f hf
    show IsBoundedOnPolydisc η₁p (fun _ => 1) (ψ f) (η₁p.v f)
    rw [e f, rescaleBy, hWeightedBoundProperties.scl_iff (fun _ => hXu)]
    have hρ : (fun _ : Fin n => η₁p.v RatFunc.X * 1) = fun _ => m₀ := by
      funext; rw [hU.vX, mul_one]
    rw [hρ]
    exact hf1 f hf

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfNotBallInvariant
