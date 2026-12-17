import Foliation.Curves.Local.NormalModule.AnnihilatorRestriction
import Foliation.Curves.Local.NormalModule.RelativeAlgebraicClosure

universe u

namespace Foliation.Curves.Local.NormalModule

open Derivations

noncomputable section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

section

variable (S : DenseBlockData F)

theorem extendedBasisDerivation_mem_boundedDerivations_and_eq_theta (hstd : S.IsStandard) (hC15 : MaxThickTowerDerivationStructure K F) (e : S.FlatCoordIndex) :
    S.extendedBasisDerivation e ∈ boundedDerivations k Ω ∧ ∀ a : S.towerTopField, S.extendedBasisDerivation e a = ((S.basisDerivation e a : S.towerTopField) : Ω) := by
  obtain ⟨θ, hθ, -⟩ := (hC15.2.2.1 S.tower hstd.tower_maxThick).1 ((Algebra.linearMap S.towerTopField Ω).compDer (S.basisDerivation e))
  have hex : ∃ θ : Derivation k Ω Ω, θ ∈ boundedDerivations k Ω ∧ ∀ a : S.towerTopField, θ a = ((S.basisDerivation e a : S.towerTopField) : Ω) :=
    ⟨θ, hθ.1, fun a => hθ.2 a⟩
  unfold DenseBlockData.extendedBasisDerivation; rw [dif_pos hex]; exact hex.choose_spec

theorem theta_isBasisDerivation (hstd : S.IsStandard) (hC10 : ChartDerivationLatticeBasis K F) (e : S.FlatCoordIndex) : S.flatChart.IsBasisDerivation e (S.basisDerivation e) := by
  have h := (hC10 S.tower hstd.tower_maxThick.1 S.flatChart hstd.flatChart_isChart).1 e
  unfold DenseBlockData.basisDerivation TowerChart.basisDerivation; rw [dif_pos h.exists]; exact h.exists.choose_spec

theorem coord_mem_towerTopField_of_isStandard (hstd : S.IsStandard) (hB : TowerFieldsBasicFacts K F) (e : S.FlatCoordIndex) : S.flatChart.coord e ∈ S.towerTopField := by
  have hfr := hstd.standard.2
  have hL0 : frameFieldAlgClosure F ≤ S.towerTopField := (hB.2.2.2.1 S.tower hstd.tower_maxThick.1 0 S.tower.numBlocks (Nat.zero_le _)).1
  rcases e with i | j | p
  · exact hL0 (hB.1 _ (hstd.flatChart_isChart.isBaseChart.exponent_mem i))
  · exact hL0 (DenseBlockData.t_mem_frameFieldAlgClosure hB j)
  · exact (hB.2.2.2.2 S.tower hstd.tower_maxThick.1 S.flatChart hstd.flatChart_isChart p).2.2

theorem coord_inl_ne_zero (hstd : S.IsStandard) (i : Fin F.valueRank) : S.flatChart.coord (.inl i) ≠ 0 :=
  hstd.standard.2.valuePow_ne_zero _ (hstd.flatChart_isChart.isBaseChart.exponent_mem i)

def coordKa (hstd : S.IsStandard) (hB : TowerFieldsBasicFacts K F) (e : S.FlatCoordIndex) : algClosureInCompletion K :=
  ⟨S.flatChart.coord e, towerTopField_le_Ka_of_isStandard S hstd hB (coord_mem_towerTopField_of_isStandard S hstd hB e)⟩

def dualCoordForm (e : S.FlatCoordIndex) : DerivationDual k (algClosureInCompletion K) Ω :=
  (if e.isLeft then (S.flatChart.coord e)⁻¹ else 1) • differentialOf K (S.flatChart.coord e)

theorem evalAt_coe_eq_dform (a : algClosureInCompletion K) : differentialOf K (a : Ω) = dform (k := k) (KK := Ω) a := by
  unfold differentialOf; rw [dif_pos a.2]

theorem evalAt_apply (a : algClosureInCompletion K) (θ : Derivation k (algClosureInCompletion K) Ω) : differentialOf K (a : Ω) θ = θ a := by
  rw [evalAt_coe_eq_dform]; rfl

theorem dualCoordForm_extendedBasisDerivation (hstd : S.IsStandard) (hC15 : MaxThickTowerDerivationStructure K F) (hB : TowerFieldsBasicFacts K F) (hC10 : ChartDerivationLatticeBasis K F)
    (e e' : S.FlatCoordIndex) : dualCoordForm S e (derivationRestrictKa K (S.extendedBasisDerivation e')) = if e = e' then 1 else 0 := by
  unfold dualCoordForm
  rw [LinearMap.smul_apply, show S.flatChart.coord e = ((coordKa S hstd hB e : algClosureInCompletion K) : Ω) from rfl, evalAt_apply,
    derivationRestrictKa_apply, show ((coordKa S hstd hB e : algClosureInCompletion K) : Ω) = ((⟨S.flatChart.coord e, coord_mem_towerTopField_of_isStandard S hstd hB e⟩ : S.towerTopField) : Ω)
      from rfl, (extendedBasisDerivation_mem_boundedDerivations_and_eq_theta S hstd hC15 e').2,
    theta_isBasisDerivation S hstd hC10 e' e _ rfl, smul_eq_mul]
  by_cases h : e = e'
  · subst h
    rcases e with i | j | p
    · simp [coord_inl_ne_zero S hstd i]
    · simp
    · simp
  · rw [if_neg (Ne.symm h), if_neg h, mul_zero]

def pairRestrict (ω : DerivationDual k (algClosureInCompletion K) Ω) : Derivation k Ω Ω →ₗ[Ω] Ω := ω ∘ₗ derivationRestrictKa K

theorem pairRestrict_apply (ω : DerivationDual k (algClosureInCompletion K) Ω) (θ : Derivation k Ω Ω) : pairRestrict ω θ = ω (derivationRestrictKa K θ) := rfl

theorem kills_boundedDerivations_of_kills_extendedBasisDerivation (hstd : S.IsStandard) (hC15 : MaxThickTowerDerivationStructure K F) (hB : TowerFieldsBasicFacts K F) (hC10 : ChartDerivationLatticeBasis K F)
    (ω : DerivationDual k (algClosureInCompletion K) Ω) (hω : ∀ e, ω (derivationRestrictKa K (S.extendedBasisDerivation e)) = 0) : ω ∈ normalSubmodule K := by
  obtain ⟨hfin, hrank⟩ := hC15.2.2.2.1 S.tower hstd.tower_maxThick
  let v : S.FlatCoordIndex → boundedDerivations k Ω := fun e => ⟨S.extendedBasisDerivation e, (extendedBasisDerivation_mem_boundedDerivations_and_eq_theta S hstd hC15 e).1⟩
  have hli : LinearIndependent Ω v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg e0
    have h1 := congrArg (fun x : boundedDerivations k Ω => pairRestrict (dualCoordForm S e0) (x : Derivation k Ω Ω)) hg
    simp only [Submodule.coe_sum, Submodule.coe_smul, ZeroMemClass.coe_zero, map_sum, map_smul,
      map_zero, v] at h1
    simpa [pairRestrict_apply, dualCoordForm_extendedBasisDerivation S hstd hC15 hB hC10, smul_eq_mul, mul_ite] using h1
  have hcard : Fintype.card S.FlatCoordIndex = Module.finrank Ω (boundedDerivations k Ω) := by
    rw [hrank]; simp [DenseBlockData.FlatCoordIndex, Fintype.card_sum, BlockTower.numElems]; ring
  unfold normalSubmodule
  rw [Submodule.mem_dualAnnihilator]
  rintro x ⟨θ, hθ, rfl⟩
  rcases isEmpty_or_nonempty S.FlatCoordIndex with hI | hI
  · have h0 : Module.finrank Ω (boundedDerivations k Ω) = 0 := by rw [← hcard]; exact Fintype.card_eq_zero
    have hbot : boundedDerivations k Ω = ⊥ := Submodule.finrank_eq_zero.mp h0
    have hθ0 : θ = 0 := by
      have : θ ∈ (⊥ : Submodule Ω (Derivation k Ω Ω)) := hbot ▸ hθ
      exact (Submodule.mem_bot Ω).mp this
    rw [hθ0, map_zero, map_zero]
  let b := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hsum := b.sum_repr ⟨θ, hθ⟩
  have h2 := congrArg (fun y : boundedDerivations k Ω => pairRestrict ω (y : Derivation k Ω Ω)) hsum
  simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul] at h2
  rw [← pairRestrict_apply, ← h2]
  refine Finset.sum_eq_zero fun e _ => ?_
  simp [b, coe_basisOfLinearIndependentOfCardEqFinrank, v, pairRestrict_apply, hω e]

def normalDz (l : Fin S.trdeg) : DerivationDual k (algClosureInCompletion K) Ω :=
  differentialOf K (S.denseBlock l) - ∑ e, S.extendedBasisDerivation e (S.denseBlock l) • dualCoordForm S e

theorem normalDz_mem_normalSubmodule (hstd : S.IsStandard) (hC15 : MaxThickTowerDerivationStructure K F) (hB : TowerFieldsBasicFacts K F) (hC10 : ChartDerivationLatticeBasis K F)
    (l : Fin S.trdeg) : normalDz S l ∈ normalSubmodule K := by
  refine kills_boundedDerivations_of_kills_extendedBasisDerivation S hstd hC15 hB hC10 _ fun e' => ?_
  unfold normalDz
  rw [LinearMap.sub_apply, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, dualCoordForm_extendedBasisDerivation S hstd hC15 hB hC10, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [show S.denseBlock l = ((zKa S hstd l : algClosureInCompletion K) : Ω) from rfl, evalAt_apply, derivationRestrictKa_apply, sub_self]

def coeffKa (hstd : S.IsStandard) (hB : TowerFieldsBasicFacts K F) (e : S.FlatCoordIndex) : algClosureInCompletion K :=
  if e.isLeft then S.derivation (coordKa S hstd hB e) * (coordKa S hstd hB e)⁻¹ else S.derivation (coordKa S hstd hB e)

theorem coeffKa_coe (hstd : S.IsStandard) (hB : TowerFieldsBasicFacts K F) (e : S.FlatCoordIndex) : ((coeffKa S hstd hB e : algClosureInCompletion K) : Ω) = S.coeff e := by
  rcases e with i | j | p
  · simp only [coeffKa, Sum.isLeft_inl, if_true]
    show ((S.derivation (coordKa S hstd hB (.inl i)) : algClosureInCompletion K) : Ω) * ((coordKa S hstd hB (.inl i) : algClosureInCompletion K) : Ω)⁻¹ =
      S.derivationFn (S.flatChart.monomial i) / S.flatChart.monomial i
    rw [← Df_coe_Ka, div_eq_mul_inv]; rfl
  · simp only [coeffKa, Sum.isLeft_inr, Bool.false_eq_true, if_false]
    rw [← Df_coe_Ka]; rfl
  · simp only [coeffKa, Sum.isLeft_inr, Bool.false_eq_true, if_false]
    rw [← Df_coe_Ka]; rfl

theorem lieDeriv_dualCoordForm (hstd : S.IsStandard) (hB : TowerFieldsBasicFacts K F) (hext : ExtendsDerivation S.derivation S.extendedDerivation) (e : S.FlatCoordIndex) :
    lieDeriv hext (dualCoordForm S e) = differentialOf K (S.coeff e) := by
  rw [← coeffKa_coe S hstd hB e, evalAt_coe_eq_dform]
  unfold dualCoordForm
  rw [show S.flatChart.coord e = ((coordKa S hstd hB e : algClosureInCompletion K) : Ω) from rfl, evalAt_coe_eq_dform]
  rcases e with i | j | p
  · simp only [Sum.isLeft_inl, if_true]
    ext θ
    simp only [lieDeriv_apply, LinearMap.smul_apply, dform_apply, derivationBracket_apply, smul_eq_mul, coeffKa,
      Sum.isLeft_inl, if_true]
    set c := coordKa S hstd hB (.inl i) with hcdef
    have hc0' : (c : Ω) ≠ 0 := coord_inl_ne_zero S hstd i
    have hDc : S.extendedDerivation (c : Ω) = ((S.derivation c : algClosureInCompletion K) : Ω) := hext c
    rw [Derivation.leibniz, Derivation.leibniz_inv, Derivation.leibniz θ, Derivation.leibniz_inv θ, hDc]
    simp only [smul_eq_mul, Algebra.smul_def, IntermediateField.algebraMap_apply]
    push_cast
    field_simp
    ring
  · simp only [Sum.isLeft_inr, Bool.false_eq_true, if_false, one_smul, coeffKa]
    exact lieDeriv_dform hext _
  · simp only [Sum.isLeft_inr, Bool.false_eq_true, if_false, one_smul, coeffKa]
    exact lieDeriv_dform hext _

theorem restrictToRelative_dualCoordForm (hstd : S.IsStandard) (hB : TowerFieldsBasicFacts K F) (e : S.FlatCoordIndex) : S.restrictToRelative (dualCoordForm S e) = 0 := by
  apply LinearMap.ext
  rintro ⟨θ, hθ⟩
  show dualCoordForm S e θ = 0
  unfold dualCoordForm
  rw [LinearMap.smul_apply, show S.flatChart.coord e = ((coordKa S hstd hB e : algClosureInCompletion K) : Ω) from rfl, evalAt_apply,
    hθ _ (coord_mem_towerTopField_of_isStandard S hstd hB e), smul_zero]

theorem restrictToRelative_eq_dualMap (ω : DerivationDual k (algClosureInCompletion K) Ω) : S.restrictToRelative ω = S.relativeDerivations.subtype.dualMap ω := rfl

theorem restrictToRelative_evalAt_eq_sum_dz (hstd : S.IsStandard) (hB : TowerFieldsBasicFacts K F) (hdz : S.PartialDenseExists) (a : algClosureInCompletion K) :
    S.restrictToRelative (differentialOf K (a : Ω)) = ∑ q, S.partialDenseFn q a • S.relativeDifferentialDense q := by
  apply LinearMap.ext
  rintro ⟨θ, hθ⟩
  show differentialOf K (a : Ω) θ = _
  rw [evalAt_apply, LinearMap.sum_apply]
  conv_lhs => rw [eq_sum_partialDenseDerivation_of_mem_Wz S hstd hB hdz θ hθ]
  rw [sum_derivation_apply_Ka]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [LinearMap.smul_apply, Derivation.smul_apply, smul_eq_mul, smul_eq_mul, partialDenseDerivation_apply]
  have h1 : S.relativeDifferentialDense q ⟨θ, hθ⟩ = θ (zKa S hstd q) := by
    show differentialOf K (S.denseBlock q) θ = _
    rw [show S.denseBlock q = ((zKa S hstd q : algClosureInCompletion K) : Ω) from rfl, evalAt_apply]
  have h2 : S.partialDenseFn q (a : Ω) = ((S.partialDense q a : algClosureInCompletion K) : Ω) := derivationToFun_coe_Ka _ a
  rw [h1, h2, mul_comm]

end

namespace DenseBlockData

variable (S : DenseBlockData F)

theorem normalConnection_relativeDifferentialDense_eq_sum_B (hC15 : MaxThickTowerDerivationStructure K F) (hB : TowerFieldsBasicFacts K F) (hC10 : ChartDerivationLatticeBasis K F) : S.NablaDzEqMatrix := by
  intro hstd _ hext l
  have hdz := S.partialDenseExists_of_isStandard hstd hB
  have hc := (derivationRestrictKa_injOn_boundedDerivations_and_isCompl_Wz S hstd hC15 hB).2
  have hnn := normalDz_mem_normalSubmodule S hstd hC15 hB hC10 l
  have hres : S.restrictToRelative (normalDz S l) = S.relativeDifferentialDense l := by
    unfold normalDz
    rw [restrictToRelative_eq_dualMap, map_sub, map_sum]
    simp [map_smul, ← restrictToRelative_eq_dualMap, restrictToRelative_dualCoordForm S hstd hB, relativeDifferentialDense]
  unfold normalConnection
  rw [← hres, liftToNormal_restrictToRelative S hc _ hnn]
  unfold normalDz
  change S.restrictToRelative (lieDerivHom hext (differentialOf K (S.denseBlock l) - ∑ e, S.extendedBasisDerivation e (S.denseBlock l) • dualCoordForm S e)) = _
  rw [map_sub, map_sum]
  simp only [show ∀ x, lieDerivHom hext x = lieDeriv hext x from fun _ => rfl, lieDeriv_smul, lieDeriv_dualCoordForm S hstd hB hext]
  rw [show S.denseBlock l = ((zKa S hstd l : algClosureInCompletion K) : Ω) from rfl, evalAt_coe_eq_dform, lieDeriv_dform, ← evalAt_coe_eq_dform]
  rw [restrictToRelative_eq_dualMap, map_sub, map_sum]
  simp only [map_add, map_smul, ← restrictToRelative_eq_dualMap, restrictToRelative_dualCoordForm S hstd hB, smul_zero, zero_add]
  rw [restrictToRelative_evalAt_eq_sum_dz S hstd hB hdz]
  simp only [← coeffKa_coe S hstd hB, restrictToRelative_evalAt_eq_sum_dz S hstd hB hdz, Finset.smul_sum, smul_smul]
  unfold connectionEntry
  simp only [sub_smul, Finset.sum_sub_distrib, Finset.sum_smul]
  congr 1
  · refine Finset.sum_congr rfl fun q _ => ?_
    congr 2
    show _ = S.derivationFn (S.denseBlock l)
    exact (Df_coe_Ka S (zKa S hstd l)).symm
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun q _ => ?_
    rw [coeffKa_coe]; rfl

end DenseBlockData

end

end Foliation.Curves.Local.NormalModule
