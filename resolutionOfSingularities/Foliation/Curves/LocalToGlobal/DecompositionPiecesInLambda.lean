import Foliation.Curves.LocalToGlobal.DecompositionPieces
import Foliation.Curves.LocalToGlobal.HenselizationInMinimality
import Foliation.Curves.LocalToGlobal.GoodPerturbation

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.ThickTowers Local.BoundedCase LocalToGlobal

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

variable {S : StrictHenselianSetting k Ω E}

theorem derivationToFun_zero {L : IntermediateField k Ω} (a : Ω) : derivationToFun (0 : Derivation k L L) a = 0 := by
  unfold derivationToFun; split_ifs <;> simp

theorem derivation_finsetSum_apply {A Mo : Type*} [CommRing A] [Algebra k A] [AddCommGroup Mo] [Module A Mo] [Module k Mo]
    {ι : Type*} (s : Finset ι) (D : ι → Derivation k A Mo) (a : A) :
    (∑ i ∈ s, D i) a = ∑ i ∈ s, D i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, Derivation.add_apply, ih]

theorem derivationToFun_sum_smul {L : IntermediateField k Ω} {ι : Type*} (s : Finset ι) (f : ι → L)
    (θ : ι → Derivation k L L) {a : Ω} (ha : a ∈ L) :
    derivationToFun (∑ i ∈ s, f i • θ i) a = ∑ i ∈ s, (f i : Ω) * derivationToFun (θ i) a := by
  rw [derivationToFun_eq_of_mem _ ha, derivation_finsetSum_apply]
  simp only [Derivation.smul_apply, smul_eq_mul]
  push_cast
  exact Finset.sum_congr rfl fun i _ => by rw [derivationToFun_eq_of_mem _ ha]

namespace GoodnessData

variable {Ch : ExpansionChoices S} {Cq : Ω → ℝ} {c : TowerChart S.frame S.extendedTower} {s0 M γT : ℝ}
variable (H : GoodnessData S Ch Cq c s0 M γT)
include H

theorem forall_Mv_mem_divisibleValueGroup : ∀ i, S.scaleExponent s0 M i ∈ divisibleValueGroup S.residueField := fun i => (H.Mv_mem_divisibleValueGroup_and_Lat i).1

theorem R_Mv_eq_henselizationIn : S.chartScaledHenselization c (S.scaleExponent s0 M) = henselizationIn S.strictHenselization S.positiveValuationSet (S.chartRing c ∪ Set.range (S.scaledParam (S.scaleExponent s0 M))) := rfl

theorem ev_mem_R_J_of_mem_R {h : E} (hh : h ∈ S.chartScaledHenselization c (S.scaleExponent s0 M)) : S.residueEval h ∈ c.stageRing S.extendedTower.numBlocks := by
  refine Foliation.Curves.LocalToGlobal.residueEval_mem_of_mem_henselizationIn H.isStd (isDominatedHenselianSubring_R_J H.isStd H.c1L7 H.isChart) H.isHenselianLocalAt_R_Mv H.R_Mv_le_Osh ?_ h hh
  rintro x (hx | ⟨i, rfl⟩)
  · exact hx.2
  · rw [ev_omega_eq_zero H.b2L2 H.b2D5 H.isChart H.Mv_mem_divisibleValueGroup_and_Lat i]; exact (c.stageRing S.extendedTower.numBlocks).zero_mem

theorem derivation_mapsTo_R_of_generators (D : Derivation k E E) (hRT : ∀ h ∈ S.chartRing c, D h ∈ S.chartScaledHenselization c (S.scaleExponent s0 M))
    (hω : ∀ i, D (S.scaledParam (S.scaleExponent s0 M) i) ∈ S.chartScaledHenselization c (S.scaleExponent s0 M)) :
    ∀ h ∈ S.chartScaledHenselization c (S.scaleExponent s0 M), D h ∈ S.chartScaledHenselization c (S.scaleExponent s0 M) := by
  refine Foliation.Curves.LocalToGlobal.derivation_mem_of_mem_henselizationIn H.isHenselianLocalAt_R_Mv H.R_Mv_le_Osh D _ (S.chartScaledHenselization c (S.scaleExponent s0 M)).zero_mem
    (fun a ha b hb => (S.chartScaledHenselization c (S.scaleExponent s0 M)).add_mem ha hb) (fun r hr j hj => (S.chartScaledHenselization c (S.scaleExponent s0 M)).mul_mem hr hj) ?_
  rintro x (hx | ⟨i, rfl⟩)
  · exact hRT x hx
  · exact hω i

theorem derivation_eq_zero_on_R_of_generators (D : Derivation k E E) (hRT : ∀ h ∈ S.chartRing c, D h = 0)
    (hω : ∀ i, D (S.scaledParam (S.scaleExponent s0 M) i) = 0) : ∀ h ∈ S.chartScaledHenselization c (S.scaleExponent s0 M), D h = 0 := by
  have := Foliation.Curves.LocalToGlobal.derivation_mem_of_mem_henselizationIn H.isHenselianLocalAt_R_Mv H.R_Mv_le_Osh D {0} rfl
    (fun a ha b hb => by rw [Set.mem_singleton_iff] at ha hb ⊢; rw [ha, hb, add_zero])
    (fun r _ j hj => by rw [Set.mem_singleton_iff] at hj ⊢; rw [hj, mul_zero]) (by
      rintro x (hx | ⟨i, rfl⟩)
      · exact hRT x hx
      · exact hω i)
  exact fun h hh => this h hh

theorem scaledParamDerivation_Mv_spec (l : Fin S.dim) :
    S.ActsViaResidueEval (S.scaledParamDerivation (S.scaleExponent s0 M) l) 0 ∧ ∀ j, S.scaledParamDerivation (S.scaleExponent s0 M) l (S.scaledParam (S.scaleExponent s0 M) j) = if l = j then 1 else 0 :=
  scaledParamDerivation_spec H.b2D6Der H.forall_Mv_mem_divisibleValueGroup l

theorem scaledParamDerivation_apply_of_mem_liftFieldAlgClosure (l : Fin S.dim) {h : E} (hh : h ∈ S.liftFieldAlgClosure) : S.scaledParamDerivation (S.scaleExponent s0 M) l h = 0 :=
  apply_eq_zero_of_actsViaResidueEval_zero H.isStd H.b2L1 (H.scaledParamDerivation_Mv_spec l).1 hh

theorem scaledParamDerivation_mem_R (l : Fin S.dim) : ∀ h ∈ S.chartScaledHenselization c (S.scaleExponent s0 M), S.scaledParamDerivation (S.scaleExponent s0 M) l h ∈ S.chartScaledHenselization c (S.scaleExponent s0 M) := by
  refine H.derivation_mapsTo_R_of_generators _ (fun h hh => by rw [H.scaledParamDerivation_apply_of_mem_liftFieldAlgClosure l hh.1]; exact (S.chartScaledHenselization c _).zero_mem) fun i => ?_
  rw [(H.scaledParamDerivation_Mv_spec l).2 i]; split_ifs
  · exact (S.chartScaledHenselization c _).one_mem
  · exact (S.chartScaledHenselization c _).zero_mem

theorem chartMonomialCoord_mem_liftFieldAlgClosure (i : Fin S.frame.valueRank) : S.chartMonomialCoord c i ∈ S.liftFieldAlgClosure :=
  X_mem_liftFieldAlgClosure H.isStd H.b2L1 (H.isChart.isBaseChart.exponent_mem i)

theorem scaledParamDerivation_mem_chartLogDerivations {l : Fin S.dim} (hl : S.numRoots ≤ (l : ℕ)) : S.scaledParamDerivation (S.scaleExponent s0 M) l ∈ S.chartLogDerivations c (S.scaleExponent s0 M) := by
  refine ⟨H.scaledParamDerivation_mem_R l, ?_⟩
  rintro x (⟨i, rfl⟩ | ⟨i, hi, rfl⟩)
  · exact ⟨0, (S.chartScaledHenselization c _).zero_mem, by rw [H.scaledParamDerivation_apply_of_mem_liftFieldAlgClosure l (H.chartMonomialCoord_mem_liftFieldAlgClosure i), mul_zero]⟩
  · refine ⟨0, (S.chartScaledHenselization c _).zero_mem, ?_⟩
    rw [(H.scaledParamDerivation_Mv_spec l).2 i, if_neg (by rintro rfl; omega), mul_zero]

theorem omegaEulerDerivation_mem_chartLogDerivations {i : Fin S.dim} (_hi : (i : ℕ) < S.numRoots) : omegaEulerDerivation S s0 M i ∈ S.chartLogDerivations c (S.scaleExponent s0 M) := by
  refine ⟨fun h hh => ?_, ?_⟩
  · show S.scaledParam (S.scaleExponent s0 M) i * S.scaledParamDerivation (S.scaleExponent s0 M) i h ∈ _
    exact (S.chartScaledHenselization c _).mul_mem (LocalToGlobal.omega_mem_R c _ i) (H.scaledParamDerivation_mem_R i h hh)
  · rintro x (⟨j, rfl⟩ | ⟨j, hj, rfl⟩)
    · refine ⟨0, (S.chartScaledHenselization c _).zero_mem, ?_⟩
      show S.scaledParam (S.scaleExponent s0 M) i * S.scaledParamDerivation (S.scaleExponent s0 M) i (S.chartMonomialCoord c j) = _
      rw [H.scaledParamDerivation_apply_of_mem_liftFieldAlgClosure i (H.chartMonomialCoord_mem_liftFieldAlgClosure j), mul_zero, mul_zero]
    · show ∃ g ∈ S.chartScaledHenselization c _, S.scaledParam (S.scaleExponent s0 M) i * S.scaledParamDerivation (S.scaleExponent s0 M) i (S.scaledParam (S.scaleExponent s0 M) j) = _
      rw [(H.scaledParamDerivation_Mv_spec i).2 j]
      split_ifs with hij
      · subst hij; exact ⟨1, (S.chartScaledHenselization c _).one_mem, by ring⟩
      · exact ⟨0, (S.chartScaledHenselization c _).zero_mem, by ring⟩

theorem mem_chartLogDerivations_of_isLiftOfResidueMap {D : Derivation k E E} {θ : Derivation k (S.extendedTower.stageField S.frame S.extendedTower.numBlocks) (S.extendedTower.stageField S.frame S.extendedTower.numBlocks)}
    (hD : IsLiftOfResidueMap S D (derivationToFun θ)) (hθ : θ ∈ c.logDerivations) (hDω : ∀ i, D (S.scaledParam (S.scaleExponent s0 M) i) = 0) :
    D ∈ S.chartLogDerivations c (S.scaleExponent s0 M) := by
  refine mem_chartLogDerivations_of_isLiftOfResidueMap_of_mapsTo H.isStd H.c1L7 H.isChart H.b2L1 hD hθ _ hDω (H.derivation_mapsTo_R_of_generators D (fun h hh => ?_) fun i => ?_)
  · exact chartRing_subset_R c _ (isLiftOfResidueMap_mapsTo_chartRing H.isStd H.c1L7 H.isChart H.b2L1 hD hθ hh)
  · rw [hDω]; exact (S.chartScaledHenselization c _).zero_mem

theorem coordDerivationScaled_Mv_spec (p : S.CoordIndex) :
    S.ActsViaResidueEval (S.coordDerivationScaled (S.scaleExponent s0 M) p) (S.coordDerivation p) ∧ ∀ j, S.coordDerivationScaled (S.scaleExponent s0 M) p (S.scaledParam (S.scaleExponent s0 M) j) = 0 :=
  coordDerivationScaled_spec H.b2D6Der H.forall_Mv_mem_divisibleValueGroup p

theorem residueDerivationLift_isLiftOfResidueMap : IsLiftOfResidueMap S (residueDerivationLift S s0 M) (derivationToFun S.residueDerivation) := by
  intro h hh
  have hevh : S.residueEval h ∈ algClosureInCompletion S.residueField := ev_mem_Ka_of_mem_liftFieldAlgClosure H.b2L1 H.isStd hh
  have hfpK : ∀ p, S.residueEval (S.derivCoordCoeff p) ∈ algClosureInCompletion S.residueField := fun p => mem_Ka_of_mem_residueField (ev_fp_mem_residueField H.isStd p)
  have hterm : ∀ p, S.residueEvalInv (S.residueEval (S.derivCoordCoeff p)) * S.coordDerivationScaled (S.scaleExponent s0 M) p h ∈ S.liftFieldAlgClosure := fun p =>
    mul_mem_liftFieldAlgClosure' H.b2L1 (up_mem_liftFieldAlgClosure H.b2L1 (hfpK p)) ((H.coordDerivationScaled_Mv_spec p).1 h hh).1
  have hval : residueDerivationLift S s0 M h = ∑ p, S.residueEvalInv (S.residueEval (S.derivCoordCoeff p)) * S.coordDerivationScaled (S.scaleExponent s0 M) p h := by
    unfold residueDerivationLift
    rw [derivation_finsetSum_apply]
    simp only [Derivation.smul_apply, smul_eq_mul]
  refine ⟨by rw [hval]; exact sum_mem_liftFieldAlgClosure H.b2L1 _ _ fun p _ => hterm p, ?_⟩
  rw [hval, ev_sum H.isStd _ _ fun p _ => (hterm p).1]
  unfold StrictHenselianSetting.residueDerivation
  rw [derivationToFun_sum_smul _ _ _ hevh]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [H.isStd.residueEval_mul _ (up_mem_liftFieldAlgClosure H.b2L1 (hfpK p)).1 _ ((H.coordDerivationScaled_Mv_spec p).1 h hh).1.1, ev_up H.b2L1 (hfpK p),
    ((H.coordDerivationScaled_Mv_spec p).1 h hh).2]
  congr 1
  unfold toAlgClosureInCompletion; rw [dif_pos (hfpK p)]

theorem residueDerivationLift_apply_omega (j : Fin S.dim) : residueDerivationLift S s0 M (S.scaledParam (S.scaleExponent s0 M) j) = 0 := by
  unfold residueDerivationLift
  rw [derivation_finsetSum_apply]
  simp [(H.coordDerivationScaled_Mv_spec _).2 j]

end GoodnessData

end Foliation.Curves.LocalToGlobal
