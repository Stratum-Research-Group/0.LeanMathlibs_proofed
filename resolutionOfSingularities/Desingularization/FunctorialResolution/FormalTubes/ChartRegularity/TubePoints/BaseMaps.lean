import Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.TubePoints.Compatibility
import Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.ReducedCharts
import Desingularization.FunctorialResolution.JetCoversAndArcLifts
import Desingularization.FunctorialResolution.AdicRegularityDescent.CompletionDescent
import Desingularization.FunctorialResolution.FormalTubes.TubeTheorem
import Desingularization.FunctorialResolution.FormalTubes.NormalCharts.FiniteTypeNormal
import Desingularization.FunctorialResolution.FormalTubes.NoetherianCharts.IntegralClosure
import Desingularization.FunctorialResolution.FormalTubes.NonZeroDivisors
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.FormalTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution Desingularization.FunctorialResolution.FormalTubes.ChartRegularity Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.TubePoints

noncomputable section

attribute [local instance] Desingularization.FunctorialResolution.JetTubes.JetSetup.chartAlgebra Desingularization.FunctorialResolution.JetTubes.JetSetup.tubeRingAlgebra

theorem ChartRegularity.TubePoints.map_determinantPolynomial {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
    {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m) (B : Type u) [CommRing B]
    [Algebra k B] : MvPolynomial.map (algebraMap k B) (S.frameDeterminant k) = S.frameDeterminant B := by
  rw [JetSetup.frameDeterminant, JetSetup.frameDeterminant, map_mul, MvPolynomial.map_X, RingHom.map_det]
  congr 2
  ext a b
  simp [MvPolynomial.map_X]

theorem ChartRegularity.TubePoints.exists_eval_determinantPolynomial_ne_zero {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
    {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m) :
    ∃ z₀ : S.FrameVariables → k, MvPolynomial.eval z₀ (S.frameDeterminant k) ≠ 0 := by
  refine ⟨Sum.elim (fun ij => if ij.1 = ij.2 then 1 else 0) (Sum.elim (fun _ => 1) (fun _ => 0)), ?_⟩
  have hm : (MvPolynomial.eval (Sum.elim (fun ij : Fin S.jetData.rank × Fin S.jetData.rank => if ij.1 = ij.2 then (1 : k) else 0)
      (Sum.elim (fun _ => 1) (fun _ => 0)))).mapMatrix (Matrix.of fun i j : Fin S.jetData.rank =>
      (MvPolynomial.X (Sum.inl (i, j)) : MvPolynomial S.FrameVariables k)) = 1 := by
    ext a b; simp [Matrix.one_apply]
  rw [JetSetup.frameDeterminant, map_mul, RingHom.map_det, hm, Matrix.det_one, MvPolynomial.eval_X]
  simp

theorem ChartRegularity.TubePoints.regularOverNormalizedCharts_of_reduced : ∀ (k : Type u) [Field k] [PerfectField k] (B₁ A₁ : Type u) [CommRing B₁] [CommRing A₁] [Algebra k B₁] [Algebra k A₁]
    (TB : B₁) (TA : A₁) (c : ℕ) (θ : B₁ →ₐ[k] AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)})
      (MvPolynomial (Fin c) A₁)),
    IsNoetherianRing A₁ → IsReduced A₁ → IsIntegrallyClosed A₁ → Algebra.FiniteType k A₁ → TA ∈ nonZeroDivisors A₁ →
    IsNoetherianRing B₁ → TB ∈ nonZeroDivisors B₁ →
    θ TB = algebraMap (MvPolynomial (Fin c) A₁) (AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁)) (MvPolynomial.C TA) →
    (∀ n : ℕ, (∀ x : (AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁)), ∃ b : B₁, x - θ b ∈ Ideal.span {algebraMap (MvPolynomial (Fin c) A₁) (AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁)) (MvPolynomial.C TA) ^ n}) ∧
      ∀ b : B₁, θ b ∈ Ideal.span {algebraMap (MvPolynomial (Fin c) A₁) (AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁)) (MvPolynomial.C TA) ^ n} → b ∈ Ideal.span {TB ^ n}) →
    ∀ (σZ : Type) [Fintype σZ] (s : MvPolynomial σZ k) (k₀ : ℕ), (∃ z₀ : σZ → k, MvPolynomial.eval z₀ s ≠ 0) →
    ∀ (x : MvPolynomial σZ B₁), MvPolynomial.map (algebraMap k B₁) s = x →
    ∀       (JB : Ideal (Localization.Away x))
      (JFF : Ideal A₁),
      algebraMap (MvPolynomial σZ B₁) (Localization.Away x) (MvPolynomial.C TB) ^ k₀ ∈ JB → TA ^ k₀ ∈ JFF →
      RegularOverParameter JB (algebraMap (MvPolynomial σZ B₁) (Localization.Away x) (MvPolynomial.C TB)) →
      (∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
        ∀ (η : Localization.Away (MvPolynomial.map (algebraMap k (MvPolynomial (Fin c) A₁)) s) →ₐ[k] HahnRing κ)
          (ηC : AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁) →ₐ[k] HahnRing κ)
          (ξ : Localization.Away x →ₐ[k] HahnRing κ),
          (∀ x : MvPolynomial (Fin c) A₁, ηC (algebraMap (MvPolynomial (Fin c) A₁) _ x) = η (algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁)) _ (MvPolynomial.C x))) →
          (∀ b : B₁, ξ (algebraMap (MvPolynomial σZ B₁) _ (MvPolynomial.C b)) = ηC (θ b)) →
          (∀ z : σZ, ξ (algebraMap (MvPolynomial σZ B₁) _ (MvPolynomial.X z)) = η (algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁)) _ (MvPolynomial.X z))) →
          0 < hahnNorm (η (algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁)) _ (MvPolynomial.C (MvPolynomial.C TA)))) →
          hahnNorm (η (algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁)) _ (MvPolynomial.C (MvPolynomial.C TA)))) < 1 →
          setNorm ξ (JB : Set _) = setNorm η ((JFF.map ((algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁))
            (Localization.Away (MvPolynomial.map (algebraMap k (MvPolynomial (Fin c) A₁)) s))).comp
            (MvPolynomial.C.comp MvPolynomial.C)) : Set _))) →
      NormalizedBlowupRegularOver JFF TA := by
  intro k _ _ B₁ A₁ _ _ _ _ TB TA c θ hNA hRA hIA hFA hTA hNB hTB hθT hθ σZ _ s k₀ hs x hx
  subst hx
  exact chart_regular_reduced_of_domain chart_regularity_descends_from_completion k B₁ A₁ TB TA c θ hNA hRA hIA hFA hTA hNB hTB hθT hθ σZ s k₀ hs

def ChartRegularity.TubePoints.algHomOfIsTheta {k B A : Type u} [Field k] [CommRing B] [Algebra k B] [CommRing A] [Algebra k A] {F : GenericallySmoothFamily k B}
    (E : EtaleCoordinateChart F A) (N M₄ M : ℕ) (g : Fin E.codim → A) (J : Fin E.codim ↪ Fin E.numCoords) (θ : E.ambientChartAt N M₄ M g J →+* E.completedChartPolynomials g J)
    (hθ : E.IsTaylorShift N M₄ M g J θ) :
    letI : Algebra k (E.ambientChartAt N M₄ M g J) := ((algebraMap A (E.ambientChartAt N M₄ M g J)).comp (algebraMap k A)).toAlgebra
    letI : Algebra k (E.fittingChartAt g J) := ((algebraMap B (E.fittingChartAt g J)).comp (algebraMap k B)).toAlgebra
    E.ambientChartAt N M₄ M g J →ₐ[k] AdicCompletion (Ideal.span {(MvPolynomial.C (algebraMap B (E.fittingChartAt g J) (E.restriction E.parameter)) :
      MvPolynomial (Fin E.codim) (E.fittingChartAt g J))}) (MvPolynomial (Fin E.codim) (E.fittingChartAt g J)) :=
  letI : Algebra k (E.ambientChartAt N M₄ M g J) := ((algebraMap A (E.ambientChartAt N M₄ M g J)).comp (algebraMap k A)).toAlgebra
  letI : Algebra k (E.fittingChartAt g J) := ((algebraMap B (E.fittingChartAt g J)).comp (algebraMap k B)).toAlgebra
  { θ with
    commutes' := fun r => by
      have h1 := hθ.1 r
      show (θ.comp (algebraMap A (E.ambientChartAt N M₄ M g J))) (algebraMap k A r) = _
      rw [h1, AdicCompletion.algebraMap_apply, MvPolynomial.algebraMap_apply]
      show AdicCompletion.of _ _ (MvPolynomial.C (algebraMap B (E.fittingChartAt g J) (E.restriction (algebraMap k A r)))) = _
      rw [E.restriction.commutes]; rfl }

def ChartRegularity.TubePoints.baseAlgHom {k : Type u} [Field k] {B : Type u} [CommRing B] [Algebra k B] {σ : Type}
    (x : MvPolynomial σ B) {κ : Type u} [Field κ] [Algebra k κ] (ξ : Localization.Away x →ₐ[k] HahnRing κ) :
    @AlgHom k (Localization.Away x) (HahnRing κ) _ _ _
      (((algebraMap (MvPolynomial σ B) (Localization.Away x)).comp (MvPolynomial.C.comp (algebraMap k B))).toAlgebra)
      _ :=
  @AlgHom.mk k _ _ _ _ _
    (((algebraMap (MvPolynomial σ B) (Localization.Away x)).comp (MvPolynomial.C.comp (algebraMap k B))).toAlgebra) _
    ξ.toRingHom (fun c => by
      have h := ξ.commutes c
      rw [IsScalarTower.algebraMap_apply k (MvPolynomial σ B) (Localization.Away x),
        MvPolynomial.algebraMap_apply] at h
      exact h)

def ChartRegularity.TubePoints.constantsAlgHom {k : Type u} [Field k] {A₁ : Type u} [CommRing A₁] [Algebra k A₁] (c : ℕ) {σ : Type}
    (s : MvPolynomial σ k) {κ : Type u} [Field κ] [Algebra k κ]
    (η : Localization.Away (MvPolynomial.map (algebraMap k (MvPolynomial (Fin c) A₁)) s) →ₐ[k] HahnRing κ) :
    A₁ →ₐ[k] HahnRing κ :=
  { η.toRingHom.comp ((algebraMap (MvPolynomial σ (MvPolynomial (Fin c) A₁))
      (Localization.Away (MvPolynomial.map (algebraMap k (MvPolynomial (Fin c) A₁)) s))).comp
      (MvPolynomial.C.comp MvPolynomial.C)) with
    commutes' := fun r => by
      have h := η.commutes r
      rw [IsScalarTower.algebraMap_apply k (MvPolynomial σ (MvPolynomial (Fin c) A₁)),
        MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_apply] at h
      exact h }

theorem ChartRegularity.TubePoints.baseAlgHom_apply {k : Type u} [Field k] {B : Type u} [CommRing B] [Algebra k B] {σ : Type}
    (x : MvPolynomial σ B) {κ : Type u} [Field κ] [Algebra k κ] (ξ : Localization.Away x →ₐ[k] HahnRing κ)
    (y : Localization.Away x) : ChartRegularity.TubePoints.baseAlgHom x ξ y = ξ y := rfl

theorem ChartRegularity.TubePoints.supNorm_baseAlgHom {k : Type u} [Field k] {B : Type u} [CommRing B] [Algebra k B] {σ : Type}
    (x : MvPolynomial σ B) {κ : Type u} [Field κ] [Algebra k κ] (ξ : Localization.Away x →ₐ[k] HahnRing κ)
    (I : Set (Localization.Away x)) : setNorm ξ I = @setNorm k (Localization.Away x) _ _
      (((algebraMap (MvPolynomial σ B) (Localization.Away x)).comp (MvPolynomial.C.comp (algebraMap k B))).toAlgebra)
      κ _ _ (ChartRegularity.TubePoints.baseAlgHom x ξ) I := rfl

theorem ChartRegularity.TubePoints.constantsAlgHom_apply {k : Type u} [Field k] {A₁ : Type u} [CommRing A₁] [Algebra k A₁] (c : ℕ) {σ : Type}
    (s : MvPolynomial σ k) {κ : Type u} [Field κ] [Algebra k κ]
    (η : Localization.Away (MvPolynomial.map (algebraMap k (MvPolynomial (Fin c) A₁)) s) →ₐ[k] HahnRing κ) (a : A₁) :
    ChartRegularity.TubePoints.constantsAlgHom c s η a = η (algebraMap (MvPolynomial σ (MvPolynomial (Fin c) A₁)) _
      (MvPolynomial.C (MvPolynomial.C a))) := rfl

set_option maxHeartbeats 3200000 in
theorem regular_over_tube_charts : Desingularization.FunctorialResolution.ArcsLiftToCharts.{u} := by
  intro k _ _ A K _ _ _ _ Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d hP i j a' b' hi hj h₁ h₂
  dsimp only
  intro g Jm hg JS hJS hfun
  letI : Algebra k ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.fittingChartAt g Jm) := ((algebraMap (Q.Chart h₁ h₂) ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.fittingChartAt g Jm)).comp (algebraMap k (Q.Chart h₁ h₂))).toAlgebra
  have hact := hP.1
  have hch := hP.2.1
  have hcf := hP.2.2.1
  have hcov := hP.2.2.2.1
  have hco := hP.2.2.2.2.1
  have hER := hP.2.2.2.2.2.1
  have h12 := hP.2.2.2.2.2.2.2.2.1
  have hcoh := hP.2.2.2.2.2.2.2.2.2.2 hco
  letI : Algebra k ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm) :=
    ((algebraMap (S.TubeRing i j) ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm)).comp (algebraMap k (S.TubeRing i j))).toAlgebra
  refine (h12 i j a' b' hi hj h₁ h₂ g Jm hg).elim fun JB hJB => ?_
  refine (tube_step_three_of_consts k (Q.Chart h₁ h₂) (T6.chart i j a' b' hi hj h₁ h₂).fiberData S.h₃ (T6.chart i j a' b' hi hj h₁ h₂).bound_constant (S.TubeRing i j) (T6.chart i j a' b' hi hj h₁ h₂).embeddingData S.innerBound S.M S.tubeLevel
    (by rw [(T6.chart i j a' b' hi hj h₁ h₂).fiberData_height]; exact S.consts) g Jm hg).elim fun θ hθ => ?_
  have e : algebraMap (Q.Chart h₁ h₂) ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.fittingChartAt g Jm) ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.restriction (T6.chart i j a' b' hi hj h₁ h₂).embeddingData.parameter) = algebraMap (Q.Chart h₁ h₂) ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.fittingChartAt g Jm) (T6.chart i j a' b' hi hj h₁ h₂).fiberData.parameter :=
    congrArg _ (T6.chart i j a' b' hi hj h₁ h₂).embeddingData.restriction_parameter
  have hNC := charts_isNoetherianRing k (Q.Chart h₁ h₂) (T6.chart i j a' b' hi hj h₁ h₂).fiberData (S.TubeRing i j) (T6.chart i j a' b' hi hj h₁ h₂).embeddingData S.tubeLevel S.innerBound S.M g Jm
  have hFN := chartsFiniteTypeAndNormal k (Q.Chart h₁ h₂) (T6.chart i j a' b' hi hj h₁ h₂).fiberData (S.TubeRing i j) (T6.chart i j a' b' hi hj h₁ h₂).embeddingData S.tubeLevel S.innerBound S.M ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.jacobianDet g Jm)
  have hRA : IsReduced ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.fittingChartAt g Jm) := by
    haveI := (T6.chart i j a' b' hi hj h₁ h₂).fiberData.reduced
    exact isReduced_of_injective ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.fittingChartAt g Jm).val Subtype.val_injective
  have hTA : algebraMap (Q.Chart h₁ h₂) ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.fittingChartAt g Jm) ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.restriction (T6.chart i j a' b' hi hj h₁ h₂).embeddingData.parameter) ∈ nonZeroDivisors ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.fittingChartAt g Jm) := by
    rw [e]; exact EtaleCoordinateChart.algebraMap_T_mem_nonZeroDivisors_targetChart (T6.chart i j a' b' hi hj h₁ h₂).embeddingData g Jm
  have hJS' : algebraMap (Q.Chart h₁ h₂) ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.fittingChartAt g Jm) ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.restriction (T6.chart i j a' b' hi hj h₁ h₂).embeddingData.parameter) ^ (k₀ * d) ∈ JS := by rw [e]; exact hJS
  let θk := ChartRegularity.TubePoints.algHomOfIsTheta (T6.chart i j a' b' hi hj h₁ h₂).embeddingData S.tubeLevel S.innerBound S.M g Jm θ hθ.1
  have H := ChartRegularity.TubePoints.regularOverNormalizedCharts_of_reduced k ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm) ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.fittingChartAt g Jm)
    (algebraMap (S.TubeRing i j) ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm) (T6.chart i j a' b' hi hj h₁ h₂).embeddingData.parameter) (algebraMap (Q.Chart h₁ h₂) ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.fittingChartAt g Jm) ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.restriction (T6.chart i j a' b' hi hj h₁ h₂).embeddingData.parameter))
    (T6.chart i j a' b' hi hj h₁ h₂).embeddingData.codim θk hNC.2 hRA hFN.2.2.2 hFN.2.2.1 hTA hNC.1 (EtaleCoordinateChart.algebraMap_T_mem_nonZeroDivisors_sourceChart (T6.chart i j a' b' hi hj h₁ h₂).embeddingData S.tubeLevel S.innerBound S.M g Jm) hθ.1.2.1
    hθ.2 S.FrameVariables (S.frameDeterminant k) (k₀ * d) (ChartRegularity.TubePoints.exists_eval_determinantPolynomial_ne_zero S) _ (ChartRegularity.TubePoints.map_determinantPolynomial S _)
  rw [← e]
  refine H JB JS hJB.1 hJS' hJB.2.1 fun κ _ _ hκ η ηC ξ hηC hξθ hξZ ht0 ht1 => ?_
  have q : ChartRegularity.TubePoints.constantsAlgHom (T6.chart i j a' b' hi hj h₁ h₂).embeddingData.codim (S.frameDeterminant k) η (algebraMap (Q.Chart h₁ h₂) ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.fittingChartAt g Jm) (T6.chart i j a' b' hi hj h₁ h₂).fiberData.parameter) =
      η (algebraMap (MvPolynomial S.FrameVariables (MvPolynomial (Fin (T6.chart i j a' b' hi hj h₁ h₂).embeddingData.codim) ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.fittingChartAt g Jm))) _ (MvPolynomial.C (MvPolynomial.C
        (algebraMap (Q.Chart h₁ h₂) ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.fittingChartAt g Jm) ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.restriction (T6.chart i j a' b' hi hj h₁ h₂).embeddingData.parameter))))) :=
    (ChartRegularity.TubePoints.constantsAlgHom_apply _ _ η _).trans (congrArg (fun z : ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.fittingChartAt g Jm) => η (algebraMap (MvPolynomial S.FrameVariables
      (MvPolynomial (Fin (T6.chart i j a' b' hi hj h₁ h₂).embeddingData.codim) ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.fittingChartAt g Jm))) _ (MvPolynomial.C (MvPolynomial.C z)))) e.symm)
  have ht0' := ht0.trans_eq (congrArg hahnNorm q.symm)
  have ht1' := (congrArg hahnNorm q).trans_lt ht1
  have hC : ∀ a, ηC.toRingHom (algebraMap ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.chartPolynomials g Jm) ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.completedChartPolynomials g Jm) (MvPolynomial.C a)) =
      ChartRegularity.TubePoints.constantsAlgHom (T6.chart i j a' b' hi hj h₁ h₂).embeddingData.codim (S.frameDeterminant k) η a := fun a => (hηC (MvPolynomial.C a)).trans (ChartRegularity.TubePoints.constantsAlgHom_apply _ _ η a).symm
  have hξ : ∀ x, ChartRegularity.TubePoints.baseAlgHom (S.frameDeterminant ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm)) ξ (ChartRegularity.TubePoints.toAwayDeterminant S (T6.chart i j a' b' hi hj h₁ h₂) g Jm x) =
      ChartRegularity.TubePoints.correctedPoint (T6.chart i j a' b' hi hj h₁ h₂).embeddingData θ ηC.toRingHom x := fun x => (ChartRegularity.TubePoints.baseAlgHom_apply _ ξ _).trans (hξθ _)
  have hc := tube_chart_compatible S (T6.chart i j a' b' hi hj h₁ h₂) g Jm hρ F Ach ci cj hh J d hact hch hcf hcov hco hER hcoh θ hθ.1 hκ ηC.toRingHom
    (ChartRegularity.TubePoints.constantsAlgHom (T6.chart i j a' b' hi hj h₁ h₂).embeddingData.codim (S.frameDeterminant k) η) (ChartRegularity.TubePoints.baseAlgHom (S.frameDeterminant ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm)) ξ) JB JS
    hC hξ ht0' ht1' (hJB.2.2 κ hκ) (hfun κ hκ)
  exact ((ChartRegularity.TubePoints.supNorm_baseAlgHom _ ξ _).trans hc).trans
    (TubeChartPoints.homSupNorm_map _ η (ChartRegularity.TubePoints.constantsAlgHom (T6.chart i j a' b' hi hj h₁ h₂).embeddingData.codim (S.frameDeterminant k) η) (ChartRegularity.TubePoints.constantsAlgHom_apply _ _ η) JS).symm

end

end Desingularization.FunctorialResolution.FormalTubes
