import Desingularization.FunctorialResolution.TorusInvariantDescent.TorusInvariance
import Desingularization.FunctorialResolution.OrbitCongruences.RescaledPoints
import Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.GroupInvariance
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.TorusRescaling

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution Desingularization.FunctorialResolution.ChainConstruction Desingularization.FunctorialResolution.FormalTubes.HahnNorm Desingularization.FunctorialResolution.FormalTubes.ChartRegularity

noncomputable section

attribute [local instance] Desingularization.FunctorialResolution.JetTubes.JetSetup.chartAlgebra Desingularization.FunctorialResolution.JetTubes.JetSetup.tubeRingAlgebra

section

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)]

def groupCoordinates (S : JetSetup k A K Q q m) {κ : Type u} [Field κ] (g₀ : GL (Fin S.jetData.rank) (HahnRing κ)) (u v : (HahnRing κ)ˣ)
    (t₁ : Fin S.L → HahnRing κ) (tx : Fin S.jetData.rank → HahnRing κ) : Desingularization.FunctorialResolution.VectorExtensionGroup.Coordinate S.jetData.rank (S.L + S.jetData.rank) → HahnRing κ
  | .linear a b => (g₀ : Matrix (Fin S.jetData.rank) (Fin S.jetData.rank) (HahnRing κ)) a b
  | .firstTorus => u
  | .secondTorus => v
  | .translation l => Sum.elim t₁ tx (finSumFinEquiv.symm l)

theorem isUnit_groupCoordinates (S : JetSetup k A K Q q m) {κ : Type u} [Field κ] (g₀ : GL (Fin S.jetData.rank) (HahnRing κ)) (u v : (HahnRing κ)ˣ)
    (t₁ : Fin S.L → HahnRing κ) (tx : Fin S.jetData.rank → HahnRing κ) :
    IsUnit ((Matrix.of fun a b => _root_.Desingularization.FunctorialResolution.TorusRescaling.groupCoordinates S g₀ u v t₁ tx (Desingularization.FunctorialResolution.VectorExtensionGroup.Coordinate.linear a b)).det * _root_.Desingularization.FunctorialResolution.TorusRescaling.groupCoordinates S g₀ u v t₁ tx .firstTorus *
      _root_.Desingularization.FunctorialResolution.TorusRescaling.groupCoordinates S g₀ u v t₁ tx .secondTorus) := by
  show IsUnit ((g₀ : Matrix (Fin S.jetData.rank) (Fin S.jetData.rank) (HahnRing κ)).det * (u : HahnRing κ) * (v : HahnRing κ))
  exact ((Matrix.isUnits_det_units g₀).mul u.isUnit).mul v.isUnit

theorem eval_groupAction_chart (S : JetSetup k A K Q q m) (hρ : IsRepresentation S.ρ) {ι : Type} (Ach : ι → Subalgebra k S.AmbientFunctionField)
    (hco : ∀ i v, S.ambientCoordinate v ∈ Ach i) (i : ι) (hw : Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField)
    {κ : Type u} [Field κ] [Algebra k κ] (y' : Ach i →ₐ[k] HahnRing κ) (p : Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank → HahnRing κ)
    (g₀ : GL (Fin S.jetData.rank) (HahnRing κ)) (u v : (HahnRing κ)ˣ) (t₁ : Fin S.L → HahnRing κ) (tx : Fin S.jetData.rank → HahnRing κ)
    (hy' : ∀ w, y' ⟨_, hco i w⟩ = p w)
    (ev : Desingularization.FunctorialResolution.VectorExtensionGroup.localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (Ach i) hw →ₐ[k] HahnRing κ)
    (h1 : ∀ (a : Ach i) (ha : algebraMap S.AmbientFunctionField (Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) a ∈
      Desingularization.FunctorialResolution.VectorExtensionGroup.localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (Ach i) hw), ev ⟨_, ha⟩ = y' a)
    (h2 : ∀ (x : Desingularization.FunctorialResolution.VectorExtensionGroup.Coordinate S.jetData.rank (S.L + S.jetData.rank)) (hx : algebraMap (MvPolynomial (Desingularization.FunctorialResolution.VectorExtensionGroup.Coordinate S.jetData.rank
        (S.L + S.jetData.rank)) S.AmbientFunctionField) (Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (MvPolynomial.X x) ∈
        Desingularization.FunctorialResolution.VectorExtensionGroup.localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (Ach i) hw), ev ⟨_, hx⟩ = _root_.Desingularization.FunctorialResolution.TorusRescaling.groupCoordinates S g₀ u v t₁ tx x)
    (v' : Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank)
    (hv : extendedCoaction S.ρ hρ S.M (S.ambientCoordinate v') ∈ Desingularization.FunctorialResolution.VectorExtensionGroup.localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (Ach i) hw) :
    ev ⟨_, hv⟩ = S.actOnPoint g₀ u v t₁ tx p v' := by
  have hle := parameterAlgebra_le_chart S Ach hco i
  have hR : Desingularization.FunctorialResolution.VectorExtensionGroup.coordinateRing S.jetData.rank (S.L + S.jetData.rank)
      (Desingularization.FunctorialResolution.JetTubes.WeightComponents.polynomialSubalgebra k S.L S.jetData.rank) ≤
      Desingularization.FunctorialResolution.VectorExtensionGroup.localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (Ach i) hw := by
    intro x hx
    unfold Desingularization.FunctorialResolution.VectorExtensionGroup.localizedCoordinateRing
    apply Algebra.subset_adjoin
    left
    unfold Desingularization.FunctorialResolution.VectorExtensionGroup.coordinateRing at hx ⊢
    exact Algebra.adjoin_mono (Set.union_subset_union_left _ (Set.union_subset_union_left _ (Set.image_mono hle))) hx
  have key := S.coaction_eq_actionOnPoints hρ hR ev (MvPolynomial.X v')
  rw [MvPolynomial.aeval_X] at key
  have hg : Desingularization.FunctorialResolution.JetTubes.WeightComponents.groupPoint hR ev = g₀ := by
    refine Units.ext (Matrix.ext fun a b => ?_)
    rw [Desingularization.FunctorialResolution.JetTubes.WeightComponents.groupPoint_apply]
    exact h2 (.linear a b) _
  have hu : Desingularization.FunctorialResolution.JetTubes.WeightComponents.firstUnitPoint hR ev = u := by
    refine Units.ext ?_
    rw [Desingularization.FunctorialResolution.JetTubes.WeightComponents.firstUnitPoint_val]
    exact h2 .firstTorus _
  have hv2 : Desingularization.FunctorialResolution.JetTubes.WeightComponents.secondUnitPoint hR ev = v := by
    refine Units.ext ?_
    rw [Desingularization.FunctorialResolution.JetTubes.WeightComponents.secondUnitPoint_val]
    exact h2 .secondTorus _
  have ht1 : Desingularization.FunctorialResolution.JetTubes.WeightComponents.firstTranslationPoint hR ev = t₁ := by
    funext l
    unfold Desingularization.FunctorialResolution.JetTubes.WeightComponents.firstTranslationPoint
    refine (h2 (.translation (Fin.castAdd S.jetData.rank l)) (Desingularization.FunctorialResolution.JetTubes.WeightComponents.translationInRing hR _).2).trans ?_
    show Sum.elim t₁ tx (finSumFinEquiv.symm (Fin.castAdd S.jetData.rank l)) = t₁ l
    simp
  have htx : Desingularization.FunctorialResolution.JetTubes.WeightComponents.secondTranslationPoint hR ev = tx := by
    funext l
    unfold Desingularization.FunctorialResolution.JetTubes.WeightComponents.secondTranslationPoint
    refine (h2 (.translation (Fin.natAdd S.L l)) (Desingularization.FunctorialResolution.JetTubes.WeightComponents.translationInRing hR _).2).trans ?_
    show Sum.elim t₁ tx (finSumFinEquiv.symm (Fin.natAdd S.L l)) = tx l
    simp
  have hp : Desingularization.FunctorialResolution.JetTubes.WeightComponents.coordinatePoint hR ev = p := by
    funext w
    rw [Desingularization.FunctorialResolution.JetTubes.WeightComponents.coordinatePoint_apply, ← hy' w]
    exact h1 ⟨_, hco i w⟩ _
  rw [hg, hu, hv2, ht1, htx, hp] at key
  exact key

end

theorem norm_invariant_under_rescaling : Desingularization.FunctorialResolution.TorusInvariantDescent.PsiNormTorusInvariant.{u} := by
  intro k _ A K _ _ _ _ Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d hP κ _ _ hκ P P' t a b hG hA hgen hG' i₀ y hy
  obtain ⟨hact, hch, hcf, hcov, hco, hER, -, -, -, -, hcoh⟩ := hP
  obtain ⟨g₀, u', vv, t₁, tx, horb⟩ :=
    Desingularization.FunctorialResolution.OrbitCongruences.rescaled_point_mem_orbit S (κ := κ) P P' t a b hG hA hgen hG'
  have hyp : ∀ w, y ⟨_, hco i₀ w⟩ = S.basePointCoordinates P t w := fun w => hy w _
  obtain ⟨w, hw, ev, h1, h2⟩ := Desingularization.FunctorialResolution.PointEvaluation.exists_chart_evaluation hch i₀ y
    (groupCoordinates S g₀ u' vv t₁ tx) (isUnit_groupCoordinates S g₀ u' vv t₁ tx)
  subst hw
  have hbr : ∀ v' (hv : extendedCoaction S.ρ hρ S.M (S.ambientCoordinate v') ∈
      Desingularization.FunctorialResolution.VectorExtensionGroup.localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (Ach (ci w)) (hh w)),
      ev ⟨_, hv⟩ = S.basePointCoordinates P' (↑a * ↑b⁻¹ * t) v' := by
    intro v' hv
    rw [eval_groupAction_chart S hρ Ach hco (ci w) (hh w) y _ g₀ u' vv t₁ tx hyp ev h1 h2 v' hv, horb]
  have hnew : ∀ v' (hv : S.ambientCoordinate v' ∈ Ach (cj w)),
      pointOnTargetChart S hρ hch w ev ⟨S.ambientCoordinate v', hv⟩ = S.basePointCoordinates P' (↑a * ↑b⁻¹ * t) v' := by
    intro v' hv
    rw [pointOnTargetChart_apply]
    exact hbr v' _
  refine ⟨cj w, pointOnTargetChart S hρ hch w ev, hnew, ?_⟩
  have hG'' := hG'
  unfold Desingularization.FunctorialResolution.JetTubes.JetSetup.IsGoodPoint at hG''
  have hT : S.basePointCoordinates P' (↑a * ↑b⁻¹ * t) (Sum.inr (Sum.inl ())) = ↑a * ↑b⁻¹ * t := rfl
  have hT' : S.basePointCoordinates P t (Sum.inr (Sum.inl ())) = t := rfl
  have key := supNorm_sections_eq_of_transition S hρ F Ach ci cj hh J hact hch hcf hcov hco hER (hcoh hco) hκ (cj w) w
    (pointOnTargetChart S hρ hch w ev) y ev h1 _ hbr (fun v' => hnew v' (hco (cj w) v'))
  have hnT := hnew (Sum.inr (Sum.inl ())) (hco (cj w) (Sum.inr (Sum.inl ())))
  rw [hT] at hnT
  refine key ?_ ?_ ?_
  · rw [hnT, hyp, hT', hahnNorm_mul, hahnNorm_mul, isUnit_iff_hahnNorm_eq_one.1 a.isUnit,
      isUnit_iff_hahnNorm_eq_one.1 b⁻¹.isUnit, one_mul, one_mul]
  · rw [hnT]
    exact hG''.2.2.2.1
  · rw [hnT]
    exact hG''.2.2.2.2

end

end Desingularization.FunctorialResolution.TorusRescaling
