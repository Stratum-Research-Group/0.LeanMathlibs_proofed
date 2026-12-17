import Mathlib
import Foliation.EquivariantResolution.AmbientTowerLift
import Foliation.EquivariantResolution.StrictTransformPreserves
import ResolutionCharZero.Principalization.DivisorReduction.DivisorRedHardAssembly
import ResolutionCharZero.Principalization.DivisorReduction.DivisorRedUntwisted
import ResolutionCharZero.Principalization.DivisorReduction.DivisorRedCenterFacts

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite

set_option linter.style.haveILetI false

namespace Foliation.EquivariantResolution

open Statement Hironaka

private theorem divisorReductionDescend_lifts (hB : ExistsUniqueLiftAlongBlowup.{u}) (hT : LiftPreservesBlowupTransforms.{u})
    (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u}) (n : ℕ) (L : Principalization.{u})
    (hL : MaxOrderReductionLiftsDerivations (fun d => d < n) L) (T : MarkedTriple.{u}) (hdim : T.dim ≤ n) (j : ℕ)
    (hj : j < T.boundary.length) (θ : SchemeDerivation T.base T.scheme T.structMap)
    (hEj : θ.Preserves (T.boundary.get ⟨j, hj⟩))
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (pre : BlowupData T.scheme → BlowupData T.scheme)
    (hI₀ : θ.Preserves I₀) (hE₀ : ∀ D ∈ E₀, θ.Preserves D)
    (hval : (DivisorRedStep.lowerTriple T j hj I₀ E₀).Valid)
    (hpre : ∀ d : BlowupData T.scheme, LiftsAlongBlowupSeq d.toSeq T.structMap θ →
      LiftsAlongBlowupSeq (pre d).toSeq T.structMap θ) :
    LiftsAlongBlowupSeq (DivisorRedStep.descend hres blowupOfNoetherianIsNoetherian T (fun S _ => L S) j hj I₀ E₀
      pre).toBlowupSeq T.structMap θ := by
  unfold DivisorRedStep.descend
  split_ifs with hdn hpr hmk
  · letI := hdn.2
    apply hpre
    obtain ⟨θbar, hθbar, -⟩ := existsUniqueInducedOnSubscheme T.base T.scheme T.structMap θ (T.boundary.get ⟨j, hj⟩) hEj
    have hlow := hL (DivisorRedStep.lowerTriple T j hj I₀ E₀) hval (lt_of_lt_of_le hdn.1 hdim) θbar
      (preservesComapOfLift T.base T.scheme _ T.structMap _ (T.boundary.get ⟨j, hj⟩).subschemeι θ θbar I₀ hθbar hI₀)
      (by
        intro D hD
        obtain ⟨D0, hD0, rfl⟩ := List.mem_map.mp hD
        exact preservesComapOfLift T.base T.scheme _ T.structMap _ (T.boundary.get ⟨j, hj⟩).subschemeι θ θbar D0 hθbar
          (hE₀ D0 (List.mem_of_mem_eraseIdx (List.mem_of_mem_take hD0))))
    exact liftsAlongAmbientTower_of_liftPreservesBlowupTransforms hB hT hres blowupOfNoetherianIsNoetherian T.base _ T.scheme T.structMap
      (T.boundary.get ⟨j, hj⟩).subschemeι _ hpr θ θbar hθbar hlow
  · exact liftsAlongEmptyBlowupSeq _ _ _ θ
  · exact liftsAlongEmptyBlowupSeq _ _ _ θ
  · exact liftsAlongEmptyBlowupSeq _ _ _ θ

theorem divisorReductionLiftsOfLowerMaxOrder_of_liftPreservesBlowupTransforms (hT : LiftPreservesBlowupTransforms.{u}) : DivisorReductionLiftsOfLowerMaxOrder.{u} := by
  intro hres n hL j T hV hdim hOB hDB hj θ hI hE
  have hB : ExistsUniqueLiftAlongBlowup.{u} := existsUniqueLiftAlongBlowup_of_existsUniqueDerGlueOfAffineBasis existsUniqueDerGlueOfAffineBasis
  have hEj : θ.Preserves (T.boundary.get ⟨j, hj⟩) := hE _ (List.get_mem _ _)
  change LiftsAlongBlowupSeq (DivisorRedStep.step hres blowupOfNoetherianIsNoetherian T
    (fun S _ => ((kollarRules hres).stageIn n).maxOrderRed S) j).toBlowupSeq T.structMap θ
  by_cases hcs : coSupport T.ideal T.mult = (∅ : Set ↥T.scheme)
  · rw [DivisorRedStep.step_eq_empty_of_coSupport_empty _ _ _ _ _ hj hcs]
    exact liftsAlongEmptyBlowupSeq _ _ _ θ
  by_cases hZ : DivisorRedStep.preIdeal T j hj = ⊤
  · rw [DivisorRedStep.step_eq_descend_of_eq_top _ _ _ _ _ hj hcs hZ]
    refine divisorReductionDescend_lifts hB hT hres n _ hL T hdim j hj θ hEj _ _ id ?_ ?_
      (DivisorRedStep.valid_lowerTop_of_untwisted T hV hOB hDB j hj hZ) (fun d hd => hd)
    · rw [Scheme.IdealSheafData.comap_id]
      exact hI
    · intro D hD
      obtain ⟨D0, hD0, rfl⟩ := List.mem_map.mp hD
      rw [Scheme.IdealSheafData.comap_id]
      exact hE D0 hD0
  by_cases hb : Desingularization.Blowup.IsBlowupAlongIdealSheaf (𝟙 T.scheme) (DivisorRedStep.preIdeal T j hj)
  · rw [DivisorRedStep.step_eq_descend_of_isBlowup _ _ _ _ _ hj hcs hZ hb]
    have hP : θ.Preserves (DivisorRedStep.preIdeal T j hj) := divisorReductionPreIdealPreserved T hV j hj θ hEj
    refine divisorReductionDescend_lifts hB hT hres n _ hL T hdim j hj θ hEj _ _ _ ?_ ?_
      ((divisorRedStepHard_of_laws hres blowupOfNoetherianIsNoetherian).valid_lowerPre T hV hOB hDB j hj hZ)
      (fun d hd => liftsAlongPrependIdentityBlowup T.base T.scheme T.structMap _ hb d θ hP hd)
    · obtain ⟨J, hJ⟩ := exists_mul_pow_preIdeal_eq_ideal T hV j hj
      have hex : ∃ B : T.scheme.IdealSheafData,
          Desingularization.Blowup.exceptionalIdeal (𝟙 T.scheme) (DivisorRedStep.preIdeal T j hj) ^ T.mult * B =
            (T.ideal.comap (𝟙 T.scheme)).comap (𝟙 T.scheme) :=
        ⟨J, by rw [exceptionalIdeal_id, Scheme.IdealSheafData.comap_id, Scheme.IdealSheafData.comap_id]; exact hJ⟩
      have hEC : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (Desingularization.Blowup.exceptionalIdeal (𝟙 T.scheme) (DivisorRedStep.preIdeal T j hj)) := by
        have h1 := hb.1
        rw [Scheme.IdealSheafData.comap_id] at h1
        rw [exceptionalIdeal_id]
        exact h1
      have hθE : θ.Preserves (Desingularization.Blowup.exceptionalIdeal (𝟙 T.scheme) (DivisorRedStep.preIdeal T j hj)) := by
        rw [exceptionalIdeal_id]
        exact hP
      refine preservedOfEffectiveCartierPowMulPreserved T.base T.scheme T.structMap θ _ _ T.mult hEC hθE ?_
      rw [pow_mul_twist _ _ _ hex, Scheme.IdealSheafData.comap_id, Scheme.IdealSheafData.comap_id]
      exact hI
    · intro D hD
      rcases List.mem_append.mp hD with hD | hD
      · obtain ⟨D1, hD1, rfl⟩ := List.mem_map.mp hD
        obtain ⟨D0, hD0, rfl⟩ := List.mem_map.mp hD1
        have hD0' : θ.Preserves (D0.comap (𝟙 T.scheme)) := by
          rw [Scheme.IdealSheafData.comap_id]
          exact hE D0 hD0
        have := (hT T.base T.scheme T.scheme T.structMap (𝟙 T.scheme) _ hb θ (derivationIdComp T.structMap θ) hP
          (isLift_derivationIdComp_id T.structMap θ)).2.2 _ hD0'
        exact preserves_congr_der rfl this
      · rw [List.mem_singleton.mp hD, exceptionalIdeal_id]
        exact hP
  · rw [DivisorRedStep.step_eq_empty_of_not_isBlowup _ _ _ _ _ hj hcs hZ hb]
    exact liftsAlongEmptyBlowupSeq _ _ _ θ

theorem liftsAlongAmbientTower : LiftsAlongAmbientTower.{u} := liftsAlongAmbientTower_of_liftPreservesBlowupTransforms (existsUniqueLiftAlongBlowup_of_existsUniqueDerGlueOfAffineBasis existsUniqueDerGlueOfAffineBasis) liftPreservesBlowupTransforms

theorem divisorReductionLiftsOfLowerMaxOrder : DivisorReductionLiftsOfLowerMaxOrder.{u} := divisorReductionLiftsOfLowerMaxOrder_of_liftPreservesBlowupTransforms liftPreservesBlowupTransforms

end Foliation.EquivariantResolution
