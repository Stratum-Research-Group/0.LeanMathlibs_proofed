import Foliation.Curves.LocalToGlobal.GaloisActionRootsOfUnity
import Foliation.Curves.LocalToGlobal.MonomialFormsInHenselRing

universe u

namespace Foliation.Curves.LocalToGlobal

open LocalToGlobal StrictHenselianSetting

open Local.Derivations Local.ThickTowers Local.BoundedCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

section

variable {S : StrictHenselianSetting k Ω E}

theorem mem_kummerExtension_of_mem_baseField (c : TowerChart S.frame S.extendedTower) {z : E} (hz : z ∈ S.functionField) : z ∈ S.kummerExtension c :=
  (S.kummerExtension c).algebraMap_mem ⟨z, hz⟩

theorem chartMonomialCoord_mem_kummerExtension (c : TowerChart S.frame S.extendedTower) (i : Fin S.frame.valueRank) : S.chartMonomialCoord c i ∈ S.kummerExtension c :=
  IntermediateField.subset_adjoin _ _ (Or.inl (Or.inr ⟨i, rfl⟩))

theorem root_of_minpoly_mem_kummerExtension (hS : S.IsStandard) (h1 : CoefficientFieldLifts S) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) (p : S.extendedTower.Index) {v : E}
    (hv : Polynomial.aeval v (minpoly (S.lowerTowerFieldLift p.1.val) (S.residueEvalInv (c.center p))) = 0) : v ∈ S.kummerExtension c := by
  let K := S.lowerTowerFieldLift p.1.val
  letI : Algebra K E := K.toAlgebra
  letI : Module.IsTorsionFree K E := DivisionSemiring.to_moduleIsTorsionFree
  exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨p, Polynomial.mem_rootSet.2
    ⟨minpoly.ne_zero (Foliation.Curves.LocalToGlobal.isIntegral_residueEvalInv_towerChart_center hS h1 hc p), hv⟩⟩)

theorem liftedCentre_mem_kummerExtension (hS : S.IsStandard) (h1 : CoefficientFieldLifts S) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) (p : S.extendedTower.Index) :
    S.residueEvalInv (c.center p) ∈ S.kummerExtension c :=
  root_of_minpoly_mem_kummerExtension hS h1 hc p (minpoly.aeval _ _)

theorem x_mem_kummerExtension_of_mem_Lat (hS : S.IsStandard) (h1 : CoefficientFieldLifts S) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {γ : ℝ} (hγ : γ ∈ c.lattice) :
    S.liftedMonomial γ ∈ S.kummerExtension c := by
  obtain ⟨b, hb⟩ := exists_X_eq_prod_chartMonomialCoord_zpow h1 hS c hc hγ
  rw [hb]
  exact prod_mem fun i _ => zpow_mem (chartMonomialCoord_mem_kummerExtension c i) _

theorem normalBasis_mem_kummerExtension (hS : S.IsStandard) (c : TowerChart S.frame S.extendedTower) (l : Fin S.dim) : S.regularParams l ∈ S.kummerExtension c := by
  obtain ⟨c0, hc0, a, ha, e⟩ := hS.regularParams_homogeneous l
  rw [e]
  refine mul_mem (mem_kummerExtension_of_mem_baseField c hc0) (prod_mem fun i _ => ?_)
  by_cases hi : (i : ℕ) < S.numRoots
  · exact zpow_mem (show S.regularParams i ∈ S.kummerExtension c from
      IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl (Or.inr ⟨i, hi, rfl⟩)))) _
  · rw [ha i (not_lt.1 hi), zpow_zero]; exact one_mem _

theorem omega_mem_kummerExtension (hS : S.IsStandard) (h1 : CoefficientFieldLifts S) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {M : Fin S.dim → ℝ}
    (hM : ∀ i, M i ∈ c.lattice) (i : Fin S.dim) : S.scaledParam M i ∈ S.kummerExtension c :=
  div_mem (normalBasis_mem_kummerExtension hS c i) (x_mem_kummerExtension_of_mem_Lat hS h1 hc (hM i))

theorem mem_chartInterKummer_iff_mem_henselRing_and_kummerExtension {c : TowerChart S.frame S.extendedTower} {M : Fin S.dim → ℝ} {x : E} :
    x ∈ S.chartInterKummer c M ↔ x ∈ S.chartScaledHenselization c M ∧ x ∈ S.kummerExtension c := Iff.rfl

theorem galoisAction_on_chartCoordinates (hS : S.IsStandard) (h1 : CoefficientFieldLifts S) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {Ch : ExpansionChoices S} {Cq : Ω → ℝ}
    {c : TowerChart S.frame S.extendedTower} {s0 M γT : ℝ} (hCM : S.IsScaleChoice Ch Cq c s0 M γT) (hMB : S.ChartMeetsRequirements Ch Cq c s0 M γT)
    (σ : E ≃ₐ[S.functionField] E) :
      (∀ j, σ (S.residueEvalInv (S.frame.residueCoord j)) = S.residueEvalInv (S.frame.residueCoord j)) ∧
      (∀ i, ∃ ζ : E, (∃ N : ℕ, 0 < N ∧ ζ ^ N = 1) ∧ σ (S.chartMonomialCoord c i) = ζ * S.chartMonomialCoord c i) ∧
      (∀ i, ∃ ζ : E, (∃ N : ℕ, 0 < N ∧ ζ ^ N = 1) ∧
        σ (S.scaledParam (S.scaleExponent s0 M) i) = ζ * S.scaledParam (S.scaleExponent s0 M) i) ∧
      ∀ p : S.extendedTower.Index, ∃ ζ : E, (∃ N : ℕ, 0 < N ∧ ζ ^ N = 1) ∧
        σ (S.residueEvalInv (c.normalizedCoord p)) = ζ⁻¹ * (S.residueEvalInv (c.normalizedCoord p) + S.liftedMonomial (-(c.radius p)) * (S.residueEvalInv (c.center p) - σ (S.residueEvalInv (c.center p)))) ∧
        (S.liftedMonomial (-(c.radius p)) * (S.residueEvalInv (c.center p) - σ (S.residueEvalInv (c.center p))) = 0 ∨
          IsUnitMulLaurentMonomial (S.chartInterKummer c (S.scaleExponent s0 M)) (S.chartMonomialCoord c)
            (S.liftedMonomial (-(c.radius p)) * (S.residueEvalInv (c.center p) - σ (S.residueEvalInv (c.center p))))) ∧
        (S.liftedMonomial (-(c.radius p)) * (S.residueEvalInv (c.center p) - σ (S.residueEvalInv (c.center p))) ∈ S.chartInterKummer c (S.scaleExponent s0 M) ∨
          (S.liftedMonomial (-(c.radius p)) * (S.residueEvalInv (c.center p) - σ (S.residueEvalInv (c.center p))))⁻¹ ∈ S.chartInterKummer c (S.scaleExponent s0 M)) := by
  have hc : c.IsTowerChart := hMB.1
  have hM := mv_mem_divisibleValueGroup_and_Lat hCM hMB
  let σ' : E →ₐ[S.functionField] E := σ.toAlgHom
  have hσ : ∀ z, σ' z = σ z := fun _ => rfl
  have hNL := (NL_pos_and_mul_mem_valueClosure hS hc).1
  refine ⟨fun j => ?_, fun i => ?_, fun i => ?_, fun p => ?_⟩
  · rw [show S.frame.residueCoord j = S.residueCoord (.inr (.inl j)) from rfl, Foliation.Curves.LocalToGlobal.residueEvalInv_residueCoord hS h1]
    exact apply_eq_self_of_mem_base σ' (Foliation.Curves.LocalToGlobal.mem_functionField_of_mem_liftField hS h1 (Foliation.Curves.LocalToGlobal.residueCoordLift_mem_liftField _))
  · exact exists_rootOfUnity_mul_of_isRootOfUnityMultiple σ' hNL (isRootOfUnityMultiple_chartMonomialCoord hS h1 hc σ' i)
  · exact exists_rootOfUnity_mul_of_isRootOfUnityMultiple σ' (Nat.mul_pos hS.rootDegree_pos hNL) (isRootOfUnityMultiple_omega hS h1 hc σ' (fun i => (hM i).2) i)
  · have hρ : c.radius p ∈ c.lattice := hc.radius_mem_lattice p
    have hρQ := lat_subset_divisibleValueGroup hc _ hρ
    obtain ⟨ζ, hζ, eζ⟩ := isRootOfUnityMultiple_X hS h1 hc σ' hρ
    have hζ0 : ζ ≠ 0 := by
      intro h; rw [h, zero_pow hNL.ne'] at hζ; exact zero_ne_one hζ
    have hyK : S.extendedTower.elemAt p ∈ algClosureInCompletion S.residueField := Foliation.Curves.LocalToGlobal.mem_algClosureInCompletion_of_mem_residueField (Foliation.Curves.LocalToGlobal.residueCoord_mem_residueField hS h1 (.inr (.inr p)))
    have haK := Foliation.Curves.LocalToGlobal.towerChart_center_mem_algClosureInCompletion hS h1 hc p
    have hxρK : S.frame.valuePow (c.radius p) ∈ algClosureInCompletion S.residueField := hS.frame_standard.2.valuePow_mem _ hρQ
    have hX0 : S.liftedMonomial (c.radius p) ≠ 0 := LiftAlgebra.X_ne_zero h1 hS hρQ
    have hu : S.residueEvalInv (c.normalizedCoord p) = (S.residueEvalInv (S.extendedTower.elemAt p) - S.residueEvalInv (c.center p)) * (S.liftedMonomial (c.radius p))⁻¹ := by
      show S.residueEvalInv ((S.extendedTower.elemAt p - c.center p) / S.frame.valuePow (c.radius p)) = _
      rw [div_eq_mul_inv, LiftAlgebra.up_mul h1 hS (sub_mem hyK haK) (inv_mem hxρK), LiftAlgebra.up_sub h1 hS hyK haK,
        LiftAlgebra.up_inv h1 hS hxρK]
      rfl
    have hly : S.residueEvalInv (S.extendedTower.elemAt p) ∈ S.functionField := by
      rw [show S.extendedTower.elemAt p = S.residueCoord (.inr (.inr p)) from rfl, Foliation.Curves.LocalToGlobal.residueEvalInv_residueCoord hS h1]
      exact Foliation.Curves.LocalToGlobal.mem_functionField_of_mem_liftField hS h1 (Foliation.Curves.LocalToGlobal.residueCoordLift_mem_liftField _)
    refine ⟨ζ, ⟨_, hNL, hζ⟩, ?_, ?_⟩
    · rw [hu, map_mul, map_sub, map_inv₀, ← hσ, ← hσ (S.liftedMonomial _), apply_eq_self_of_mem_base σ' hly, eζ, LiftAlgebra.X_neg h1 hS hρQ]
      field_simp
      ring

    have hbroot : Polynomial.aeval (σ (S.residueEvalInv (c.center p))) (minpoly (S.lowerTowerFieldLift p.1.val) (S.residueEvalInv (c.center p))) = 0 := by
      rw [← hσ, ← Foliation.Curves.LocalToGlobal.algHom_aeval_of_lowerTowerFieldLift hS h1 _ σ', minpoly.aeval, map_zero]
    obtain ⟨hbF, hconj, hupb⟩ := Foliation.Curves.LocalToGlobal.mem_liftFieldAlgClosure_and_residueEval_mem_conjugates_of_minpoly_root hS h1 hc p hbroot
    have hc0K : S.liftedMonomial (-(c.radius p)) * (S.residueEvalInv (c.center p) - σ (S.residueEvalInv (c.center p))) ∈ S.kummerExtension c :=
      mul_mem (x_mem_kummerExtension_of_mem_Lat hS h1 hc (neg_mem hρ))
        (sub_mem (liftedCentre_mem_kummerExtension hS h1 hc p) (root_of_minpoly_mem_kummerExtension hS h1 hc p hbroot))
    by_cases heq : S.residueEval (σ (S.residueEvalInv (c.center p))) = c.center p
    · have h0 : S.liftedMonomial (-(c.radius p)) * (S.residueEvalInv (c.center p) - σ (S.residueEvalInv (c.center p))) = 0 := by
        rw [← hupb, heq, sub_self, mul_zero]
      rw [h0]
      exact ⟨Or.inl rfl, Or.inl (zero_mem _)⟩
    · obtain ⟨hmu, hlat, habs⟩ := hMB.2.2.2.2.1 p _ hconj heq
      obtain ⟨hne, hγL, he, he', -⟩ := hmu
      set a'' := S.residueEval (σ (S.residueEvalInv (c.center p))) with ha''
      set γ := addValReal (c.center p - a'') with hγdef
      have hγQ := lat_subset_divisibleValueGroup hc _ hγL
      have ha''K : a'' ∈ algClosureInCompletion S.residueField := hS.residueEval_mem _ hbF.1
      have hdK : c.center p - a'' ∈ algClosureInCompletion S.residueField := sub_mem haK ha''K
      have heK : S.frame.valuePow (-γ) * (c.center p - a'') ∈ algClosureInCompletion S.residueField := mul_mem (hS.frame_standard.2.valuePow_mem _ (neg_mem hγQ)) hdK
      have he'K : S.frame.valuePow γ * (c.center p - a'')⁻¹ ∈ algClosureInCompletion S.residueField := mul_mem (hS.frame_standard.2.valuePow_mem _ hγQ) (inv_mem hdK)
      have heR : S.residueEvalInv (S.frame.valuePow (-γ) * (c.center p - a'')) ∈ S.chartScaledHenselization c (S.scaleExponent s0 M) :=
        up_mem_henselRing h1 hS h7 hc _ (towerRing_mono c (le_of_lt p.1.isLt) he)
      have he'R : S.residueEvalInv (S.frame.valuePow γ * (c.center p - a'')⁻¹) ∈ S.chartScaledHenselization c (S.scaleExponent s0 M) :=
        up_mem_henselRing h1 hS h7 hc _ (towerRing_mono c (le_of_lt p.1.isLt) he')
      have hprod : S.residueEvalInv (S.frame.valuePow (-γ) * (c.center p - a'')) * S.residueEvalInv (S.frame.valuePow γ * (c.center p - a'')⁻¹) = 1 := by
        rw [← LiftAlgebra.up_mul h1 hS heK he'K]
        have : S.frame.valuePow (-γ) * (c.center p - a'') * (S.frame.valuePow γ * (c.center p - a'')⁻¹) = 1 := by
          have e0 := hS.frame_standard.2.valuePow_add (-γ) (neg_mem hγQ) γ hγQ
          rw [neg_add_cancel, LiftAlgebra.xpow_zero hS] at e0
          calc _ = (S.frame.valuePow (-γ) * S.frame.valuePow γ) * ((c.center p - a'') * (c.center p - a'')⁻¹) := by ring
            _ = 1 := by rw [← e0, mul_inv_cancel₀ hne, one_mul]
        rw [this, LiftAlgebra.up_one h1 hS]
      set v := S.residueEvalInv (S.frame.valuePow (-γ) * (c.center p - a'')) with hv
      have hv0 : v ≠ 0 := by intro h; rw [h, zero_mul] at hprod; exact zero_ne_one hprod
      have hvinv : v⁻¹ = S.residueEvalInv (S.frame.valuePow γ * (c.center p - a'')⁻¹) := (eq_inv_of_mul_eq_one_right hprod).symm
      have hNL' : γ - c.radius p ∈ c.lattice := hlat
      have hNQ := lat_subset_divisibleValueGroup hc _ hNL'
      have hc0 : S.liftedMonomial (-(c.radius p)) * (S.residueEvalInv (c.center p) - σ (S.residueEvalInv (c.center p))) = S.liftedMonomial (γ - c.radius p) * v := by
        have hd : c.center p - a'' = S.frame.valuePow γ * (S.frame.valuePow (-γ) * (c.center p - a'')) := by
          rw [← mul_assoc, ← hS.frame_standard.2.valuePow_add _ hγQ _ (neg_mem hγQ), add_neg_cancel, LiftAlgebra.xpow_zero hS, one_mul]
        rw [← hupb, ← LiftAlgebra.up_sub h1 hS haK ha''K, hd, LiftAlgebra.up_mul h1 hS (hS.frame_standard.2.valuePow_mem _ hγQ) heK,
          show S.residueEvalInv (S.frame.valuePow γ) = S.liftedMonomial γ from rfl, ← mul_assoc, ← LiftAlgebra.X_add h1 hS (neg_mem hρQ) hγQ]
        congr 2; ring
      have hXN0 : S.liftedMonomial (γ - c.radius p) ≠ 0 := LiftAlgebra.X_ne_zero h1 hS hNQ
      have hvK : v ∈ S.kummerExtension c := by
        have : v = (S.liftedMonomial (-(c.radius p)) * (S.residueEvalInv (c.center p) - σ (S.residueEvalInv (c.center p)))) * (S.liftedMonomial (γ - c.radius p))⁻¹ := by
          rw [hc0]; field_simp
        rw [this]; exact mul_mem hc0K (inv_mem (x_mem_kummerExtension_of_mem_Lat hS h1 hc hNL'))
      have hvS : v ∈ S.chartInterKummer c (S.scaleExponent s0 M) := ⟨heR, hvK⟩
      have hviS : v⁻¹ ∈ S.chartInterKummer c (S.scaleExponent s0 M) := ⟨by rw [hvinv]; exact he'R, (show v⁻¹ ∈ S.kummerExtension c from inv_mem hvK)⟩
      refine ⟨Or.inr ?_, ?_⟩
      · obtain ⟨b, hb⟩ := exists_X_eq_prod_chartMonomialCoord_zpow h1 hS c hc hNL'
        exact ⟨v, hvS, hv0, hviS, b, by rw [hc0, hb, mul_comm]⟩
      · rw [hc0]
        rcases le_or_gt 0 (γ - c.radius p) with h0 | h0
        · left
          have hX : S.liftedMonomial (γ - c.radius p) ∈ S.chartScaledHenselization c (S.scaleExponent s0 M) := by
            refine x_mem_henselRing_of_xpow_mem h1 hS h7 hc _ ?_
            rw [← abs_of_nonneg h0]; exact habs
          exact ⟨mul_mem hX hvS.1, (show S.liftedMonomial (γ - c.radius p) * v ∈ S.kummerExtension c from mul_mem (x_mem_kummerExtension_of_mem_Lat hS h1 hc hNL') hvK)⟩
        · right
          have hX : S.liftedMonomial (-(γ - c.radius p)) ∈ S.chartScaledHenselization c (S.scaleExponent s0 M) := by
            refine x_mem_henselRing_of_xpow_mem h1 hS h7 hc _ ?_
            rw [← abs_of_neg h0]; exact habs
          rw [mul_inv, ← LiftAlgebra.X_neg h1 hS hNQ]
          exact ⟨mul_mem hX hviS.1, (show S.liftedMonomial (-(γ - c.radius p)) * v⁻¹ ∈ S.kummerExtension c from
            mul_mem (x_mem_kummerExtension_of_mem_Lat hS h1 hc (neg_mem hNL')) hviS.2)⟩

end

end Foliation.Curves.LocalToGlobal
