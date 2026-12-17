import Desingularization.SemistableReduction.PolydiscInvariance.RationalFunctionField
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.DirectionConclusionOfNotInvariantBall
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

structure IsGaussExtensionToRatFunc (η₁ : Desingularization.LogRegularModels.SeminormPoint k K) (m₀ : ℝ) (η₁p : Desingularization.LogRegularModels.SeminormPoint k (RatFunc K)) (R₁ : Subalgebra k (RatFunc K)) (R : Subalgebra k K) : Prop where
  gext : IsGaussExtension (toRatFunc k K) ![RatFunc.X] ![m₀] η₁ η₁p
  top : η₁p.R = ⊤
  top₁ : η₁.R = ⊤
  res : ∀ f, η₁p.v (toRatFunc k K f) = η₁.v f
  vX : η₁p.v RatFunc.X = m₀
  cen : η₁p.HasCenter R₁
  loc : IsLocalSubalgebra R₁
  dom : Desingularization.LogRegularModels.Dominates R₁ (R.map (toRatFunc k K))
  X_mem : RatFunc.X ∈ R₁
  m_pos : 0 < m₀

theorem isFamilyAt_extendPresentation (hGE : GaussExtensionProperties k) (hAW : CarriedDeformationsSeparablyAlgebraic k) {η η₁ : Desingularization.LogRegularModels.SeminormPoint k K} {m₀ : ℝ} {η₁p : Desingularization.LogRegularModels.SeminormPoint k (RatFunc K)}
    {R₁ : Subalgebra k (RatFunc K)} {R S : Subalgebra k K} (hU : IsGaussExtensionToRatFunc η₁ m₀ η₁p R₁ R) (q : LocalPresentation k K)
    (hq : IsFamilyAt η R S q) (hT1 : η₁.v q.T ≤ 1) (hfix : IsInvariantUnderUnitPolydisc η₁ q.τ) :
    IsFamilyAt η₁p R₁ (Algebra.adjoin k (toRatFunc k K '' (S : Set K) ∪ Set.range ![RatFunc.X])) (extendPresentation hGE isPureTranscendentalExtension_toRatFunc q) := by
  have hx : ExtendsFixing (toRatFunc k K) ![RatFunc.X] q.τ (exists_extendsFixing_localPresentation hGE isPureTranscendentalExtension_toRatFunc q).choose :=
    (exists_extendsFixing_localPresentation hGE isPureTranscendentalExtension_toRatFunc q).choose_spec.choose_spec.choose_spec.1
  refine ⟨extendPresentation_isGroupLaw hGE isPureTranscendentalExtension_toRatFunc q hq.grp, ?_, ?_, ?_, ?_⟩
  · show η₁p.v (toRatFunc k K q.T) ≤ 1
    rw [hU.res]; exact hT1
  · show IsInvariantUnderPolydisc η₁p (fun _ => 1) (exists_extendsFixing_localPresentation hGE isPureTranscendentalExtension_toRatFunc q).choose
    exact (hGE.invariantRadius_iff q.τ _ isPureTranscendentalExtension_toRatFunc hU.gext (fun _ => by simp [hU.m_pos.le]) (fun _ => zero_le_one) q.id0 hx).2 hfix
  · exact PureTranscendentalExtension.spansFractionField_of_isPureTranscendentalExtension (toRatFunc k K) ![RatFunc.X] isPureTranscendentalExtension_toRatFunc S hq.frac _
      (fun f hf => Algebra.subset_adjoin (Or.inl ⟨f, hf, rfl⟩)) (fun a => Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩))
  · show InHenselization R₁ _ (exists_extendsFixing_localPresentation hGE isPureTranscendentalExtension_toRatFunc q).choose
    exact hAW.car_ext (toRatFunc k K) ![RatFunc.X] q.τ _ hx hU.loc hU.dom
      (fun a => by rw [Fin.fin_one_eq_zero a]; exact hU.X_mem) hq.car

theorem torusPresentation_expand_mem_polynomialSubalgebra (hDeformationExtensionProperties : DeformationExtensionProperties k) (A : Subalgebra k K) :
    ∀ f ∈ Algebra.adjoin k (toRatFunc k K '' (A : Set K) ∪ {RatFunc.X}), (torusPresentation hDeformationExtensionProperties isPureTranscendentalExtension_toRatFunc).τ f ∈
      polynomialSubalgebra (Algebra.adjoin k (toRatFunc k K '' (A : Set K) ∪ {RatFunc.X})) (Fin 1) := by
  set A₁ := Algebra.adjoin k (toRatFunc k K '' (A : Set K) ∪ {RatFunc.X})
  have hle : A₁ ≤ (polynomialSubalgebra A₁ (Fin 1)).comap ((torusPresentation hDeformationExtensionProperties isPureTranscendentalExtension_toRatFunc).τ : RatFunc K →ₐ[k] MvPowerSeries (Fin 1) (RatFunc K)) := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨a, ha, rfl⟩ | h)
    · show (torusPresentation hDeformationExtensionProperties isPureTranscendentalExtension_toRatFunc).τ (toRatFunc k K a) ∈ polynomialSubalgebra A₁ (Fin 1)
      rw [torusPresentation_expand_algHom]
      exact Algebra.subset_adjoin (Or.inl ⟨_, Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩), rfl⟩)
    · rw [Set.mem_singleton_iff] at h; subst h
      show (torusPresentation hDeformationExtensionProperties isPureTranscendentalExtension_toRatFunc).τ RatFunc.X ∈ polynomialSubalgebra A₁ (Fin 1)
      rw [torusPresentation_expand_var]
      refine Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl ⟨_, Algebra.subset_adjoin (Or.inr rfl), rfl⟩))
        (Subalgebra.add_mem _ (Subalgebra.one_mem _) (Algebra.subset_adjoin (Or.inr ⟨0, rfl⟩)))
  intro f hf; exact hle hf

theorem isFamilyAt_torusPresentation (hGE : GaussExtensionProperties k) (hDeformationExtensionProperties : DeformationExtensionProperties k) {η₁ : Desingularization.LogRegularModels.SeminormPoint k K} {m₀ : ℝ} {η₁p : Desingularization.LogRegularModels.SeminormPoint k (RatFunc K)}
    {R₁ : Subalgebra k (RatFunc K)} {R : Subalgebra k K} (hU : IsGaussExtensionToRatFunc η₁ m₀ η₁p R₁ R) (A : Subalgebra k K)
    (hA₁ : Algebra.adjoin k (toRatFunc k K '' (A : Set K) ∪ {RatFunc.X}) ≤ R₁)
    (hfrac : SpansFractionField (Algebra.adjoin k (toRatFunc k K '' (A : Set K) ∪ {RatFunc.X})))
    {ι : Type} (x : ι → K) (hx : IsSeparablyGenerated k x) :
    IsFamilyAt η₁p R₁ (Algebra.adjoin k (toRatFunc k K '' (A : Set K) ∪ {RatFunc.X})) (torusPresentation hDeformationExtensionProperties isPureTranscendentalExtension_toRatFunc) := by
  refine ⟨?_, ?_, ?_, hfrac, inHenselization_of_mem_polynomialSubalgebra hA₁ (torusPresentation_expand_mem_polynomialSubalgebra hDeformationExtensionProperties A)⟩
  · refine hDeformationExtensionProperties.grp (torusPresentation hDeformationExtensionProperties isPureTranscendentalExtension_toRatFunc) ![RatFunc.X] (fun a => toRatFunc k K (x a))
      (isSeparablyGenerated_sum_swap (PureTranscendentalExtension.isSeparablyGenerated_sumElim (toRatFunc k K) ![RatFunc.X] x isPureTranscendentalExtension_toRatFunc hx)) (fun a => ?_) (fun b => torusPresentation_expand_algHom hDeformationExtensionProperties isPureTranscendentalExtension_toRatFunc _)
    rw [Fin.fin_one_eq_zero a]
    simp only [Matrix.cons_val_fin_one, if_true]
    rw [torusPresentation_expand_var, map_one, one_mul]
  · show η₁p.v 1 ≤ 1
    rw [η₁p.one]
  · exact hGE.tor _ isPureTranscendentalExtension_toRatFunc hU.gext (fun _ => by simp [hU.m_pos.le]) (torusPresentation_expand_algHom hDeformationExtensionProperties isPureTranscendentalExtension_toRatFunc)
      (fun a => by rw [Fin.fin_one_eq_zero a]; exact torusPresentation_mapsToUnitMultiple hDeformationExtensionProperties isPureTranscendentalExtension_toRatFunc)

theorem isFamilyAt_mk_of_isScaledExtension (hGE : GaussExtensionProperties k) (hDeformationExtensionProperties : DeformationExtensionProperties k) (hWeightedBoundProperties : WeightedBoundProperties k) {η₁ : Desingularization.LogRegularModels.SeminormPoint k K} {m₀ : ℝ} {η₁p : Desingularization.LogRegularModels.SeminormPoint k (RatFunc K)}
    {R₁ : Subalgebra k (RatFunc K)} {R : Subalgebra k K} (hU : IsGaussExtensionToRatFunc η₁ m₀ η₁p R₁ R) (hm1 : m₀ ≤ 1) {n : ℕ}
    (qr : SeriesAlgHom k K (Fin n)) (xr : Fin n → K) (εr : Fin n → Bool) (hb : IsCoordinateBall k qr xr εr)
    (hfix : IsInvariantUnderPolydisc η₁ (fun _ => m₀) qr) (S : Subalgebra k (RatFunc K)) (ψ : SeriesAlgHom k (RatFunc K) (Fin n))
    (hψ : IsScaledExtension (toRatFunc k K) RatFunc.X qr ψ) (hcar : InHenselization R₁ S ψ) (hfrac : SpansFractionField S) :
    IsFamilyAt η₁p R₁ S (LocalPresentation.mk n ψ hψ.1 RatFunc.X εr hψ.2.2) := by
  refine ⟨?_, ?_, ?_, hfrac, hcar⟩
  · refine hDeformationExtensionProperties.grp _ (fun a => toRatFunc k K (xr a)) ![RatFunc.X] (PureTranscendentalExtension.isSeparablyGenerated_sumElim (toRatFunc k K) ![RatFunc.X] xr isPureTranscendentalExtension_toRatFunc hb.2.1)
      (translatesCoords_of_isScaledExtension hψ hb.2.2.2.1) (fun b => ?_)
    rw [Fin.fin_one_eq_zero b]; exact hψ.2.2
  · show η₁p.v RatFunc.X ≤ 1
    rw [hU.vX]; exact hm1
  · obtain ⟨q1, hq1m, hq1⟩ := (hGE.extM isPureTranscendentalExtension_toRatFunc).1 qr hb.1
    have e := isScaledExtension_eq_rescaleSeries isPureTranscendentalExtension_toRatFunc hψ hq1 hWeightedBoundProperties hq1m
    have hf1 : IsInvariantUnderPolydisc η₁p (fun _ => m₀) q1 :=
      (hGE.invariantRadius_iff qr q1 isPureTranscendentalExtension_toRatFunc hU.gext (fun _ => by simp [hU.m_pos.le]) (fun _ => hU.m_pos.le) hb.1 hq1).2 hfix
    have hXu : Desingularization.LogRegularModels.IsUnitIn η₁p.R RatFunc.X := by
      rw [hU.top]; exact ExtendedPresentation.isUnitIn_top RatFunc.X_ne_zero
    intro f hf
    show IsBoundedOnPolydisc η₁p (fun _ => 1) (ψ f) (η₁p.v f)
    rw [e f, rescaleSeries, hWeightedBoundProperties.scl_iff (fun _ => hXu)]
    have hρ : (fun _ : Fin n => η₁p.v RatFunc.X * 1) = fun _ => m₀ := by
      funext; rw [hU.vX, mul_one]
    rw [hρ]
    exact hf1 f hf

end Desingularization.SemistableReduction.CubeTranslations.DirectionConclusionOfNotInvariantBall
