import Foliation.Curves.Local.NormalModule.ConnectionMatrixOnDz

universe u

namespace Foliation.Curves.Local.NormalModule

open Derivations

noncomputable section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

section

variable (S : DenseBlockData F)

theorem eq_sum_dualCoordForm_smul_extendedBasisDerivation (hstd : S.IsStandard) (hC15 : MaxThickTowerDerivationStructure K F) (hB : TowerFieldsBasicFacts K F) (hC10 : ChartDerivationLatticeBasis K F)
    (θ : Derivation k Ω Ω) (hθ : θ ∈ boundedDerivations k Ω) :
    θ = ∑ e, dualCoordForm S e (derivationRestrictKa K θ) • S.extendedBasisDerivation e := by
  obtain ⟨hfin, hrank⟩ := hC15.2.2.2.1 S.tower hstd.tower_maxThick
  set δ := θ - ∑ e, dualCoordForm S e (derivationRestrictKa K θ) • S.extendedBasisDerivation e with hδ
  have hδDD : δ ∈ boundedDerivations k Ω := sub_mem hθ (Submodule.sum_mem _ fun e _ =>
    Submodule.smul_mem _ _ (extendedBasisDerivation_mem_boundedDerivations_and_eq_theta S hstd hC15 e).1)
  have hpair : ∀ e0, pairRestrict (dualCoordForm S e0) δ = 0 := by
    intro e0
    rw [hδ, map_sub, map_sum]
    simp only [map_smul, pairRestrict_apply, dualCoordForm_extendedBasisDerivation S hstd hC15 hB hC10, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, sub_self]
  rw [← sub_eq_zero]
  change δ = 0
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
  rcases isEmpty_or_nonempty S.FlatCoordIndex with hI | hI
  · have h0 : Module.finrank Ω (boundedDerivations k Ω) = 0 := by rw [← hcard]; exact Fintype.card_eq_zero
    have hbot : boundedDerivations k Ω = ⊥ := Submodule.finrank_eq_zero.mp h0
    have : δ ∈ (⊥ : Submodule Ω (Derivation k Ω Ω)) := hbot ▸ hδDD
    exact (Submodule.mem_bot Ω).mp this
  let b := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hsum := b.sum_repr ⟨δ, hδDD⟩
  have hcoef : ∀ e0, b.repr ⟨δ, hδDD⟩ e0 = 0 := by
    intro e0
    have h2 := congrArg (fun y : boundedDerivations k Ω => pairRestrict (dualCoordForm S e0) (y : Derivation k Ω Ω)) hsum
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul] at h2
    rw [hpair e0] at h2
    simpa [b, coe_basisOfLinearIndependentOfCardEqFinrank, v, pairRestrict_apply,
      dualCoordForm_extendedBasisDerivation S hstd hC15 hB hC10, smul_eq_mul, mul_ite] using h2
  have : (⟨δ, hδDD⟩ : boundedDerivations k Ω) = 0 := by
    rw [← hsum]; simp [hcoef]
  exact congrArg Subtype.val this

theorem extendedDerivation_eq_sum_f_smul_extendedBasisDerivation (hstd : S.IsStandard) (hC15 : MaxThickTowerDerivationStructure K F) (hB : TowerFieldsBasicFacts K F) (hC10 : ChartDerivationLatticeBasis K F) :
    S.extendedDerivation = ∑ e, S.coeff e • S.extendedBasisDerivation e := by
  obtain ⟨hDD, hDhat⟩ := extendedDerivation_mem_boundedDerivations_and_eq_Df S hstd hC15 hB
  conv_lhs => rw [eq_sum_dualCoordForm_smul_extendedBasisDerivation S hstd hC15 hB hC10 _ hDD]
  refine Finset.sum_congr rfl fun e _ => ?_
  congr 1
  unfold dualCoordForm
  rw [LinearMap.smul_apply, show S.flatChart.coord e = ((coordKa S hstd hB e : algClosureInCompletion K) : Ω) from rfl, evalAt_apply,
    derivationRestrictKa_apply, smul_eq_mul]
  have h1 : S.extendedDerivation ((coordKa S hstd hB e : algClosureInCompletion K) : Ω) = S.derivationFn (S.flatChart.coord e) :=
    hDhat ⟨S.flatChart.coord e, coord_mem_towerTopField_of_isStandard S hstd hB e⟩
  rw [h1]
  rcases e with i | j | p
  · simp only [Sum.isLeft_inl, if_true]
    show (S.flatChart.monomial i)⁻¹ * S.derivationFn (S.flatChart.monomial i) = S.derivationFn (S.flatChart.monomial i) / S.flatChart.monomial i
    rw [div_eq_mul_inv, mul_comm]
  · simp only [Sum.isLeft_inr, Bool.false_eq_true, if_false, one_mul]; rfl
  · simp only [Sum.isLeft_inr, Bool.false_eq_true, if_false, one_mul]; rfl

theorem sum_derivation_apply_self {ι : Type*} (s : Finset ι) (f : ι → Derivation k Ω Ω) (a : Ω) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

theorem symm_mem_decompositionGroup {σ : algClosureInCompletion K ≃ₐ[k] algClosureInCompletion K} (hσ : σ ∈ decompositionGroup K) : σ.symm ∈ decompositionGroup K := by
  refine ⟨fun a ha => ?_, fun a => ?_⟩
  · have h1 := hσ.1 a ha
    calc σ.symm a = σ.symm (σ a) := by rw [h1]
      _ = a := σ.symm_apply_apply a
  · have h2 := hσ.2 (σ.symm a)
    rw [σ.apply_symm_apply] at h2
    exact h2.symm

theorem dz_zKa (hstd : S.IsStandard) (hdz : S.PartialDenseExists) (q l : Fin S.trdeg) :
    S.partialDense q (zKa S hstd l) = if l = q then 1 else 0 := by
  apply Subtype.val_injective
  have := partialDenseDerivation_zKa S hstd hdz q l
  rw [partialDenseDerivation_apply] at this
  rw [this]; split_ifs <;> rfl

theorem dz_eq_zero_of_mem_towerTopField (hdz : S.PartialDenseExists) (q : Fin S.trdeg) (a : algClosureInCompletion K) (ha : (a : Ω) ∈ S.towerTopField) : S.partialDense q a = 0 := by
  apply Subtype.val_injective
  have := partialDenseDerivation_eq_zero_of_mem_towerTopField S hdz q a ha
  rw [partialDenseDerivation_apply] at this
  rw [this]; rfl

theorem dz_comm_decompositionGroup (hstd : S.IsStandard) (hB : TowerFieldsBasicFacts K F) (hdz : S.PartialDenseExists) (hst : S.IsTowerTopGaloisStable)
    (σ : algClosureInCompletion K ≃ₐ[k] algClosureInCompletion K) (hσ : σ ∈ decompositionGroup K) (q : Fin S.trdeg) (y : algClosureInCompletion K) :
    S.partialDense q (σ y) = σ (S.partialDense q y) := by
  obtain ⟨D', hD'⟩ := ThickTowers.exists_derivation_transport_algEquiv σ (S.partialDense q)
  set δ : Derivation k (algClosureInCompletion K) Ω := (Algebra.linearMap (algClosureInCompletion K) Ω).compDer (D' - S.partialDense q) with hδ
  have hval : ∀ a, δ a = ((D' a : algClosureInCompletion K) : Ω) - ((S.partialDense q a : algClosureInCompletion K) : Ω) := fun a => by
    simp [hδ]
  have hW : δ ∈ S.relativeDerivations := by
    intro a ha
    have h1 : (((σ.symm a) : algClosureInCompletion K) : Ω) ∈ S.towerTopField := hst σ.symm (symm_mem_decompositionGroup hσ) a ha
    have h2 : D' a = 0 := by
      have := hD' (σ.symm a)
      rw [σ.apply_symm_apply, dz_eq_zero_of_mem_towerTopField S hdz q _ h1, map_zero] at this
      exact this
    rw [hval, h2, dz_eq_zero_of_mem_towerTopField S hdz q a ha]; simp
  have hz : ∀ l, δ (zKa S hstd l) = 0 := by
    intro l
    have hfix : σ (zKa S hstd l) = zKa S hstd l := hσ.1 _ (hstd.denseBlock_mem_field l)
    have h3 : D' (zKa S hstd l) = S.partialDense q (zKa S hstd l) := by
      have := hD' (zKa S hstd l)
      rw [hfix] at this
      rw [this, dz_zKa S hstd hdz q l]
      split_ifs <;> simp
    rw [hval, h3, sub_self]
  have h0 := eq_zero_of_kills_towerTopField_and_z S hstd hB δ hW hz
  have h4 : D' (σ y) = S.partialDense q (σ y) := by
    have := congrArg (fun θ : Derivation k (algClosureInCompletion K) Ω => θ (σ y)) h0
    simp only [Derivation.zero_apply] at this
    rw [hval] at this
    exact Subtype.val_injective (sub_eq_zero.mp this)
  rw [← h4, hD']

def approxB (hstd : S.IsStandard) (l q : Fin S.trdeg) (b : algClosureInCompletion K) : algClosureInCompletion K := S.partialDense q (S.derivation (zKa S hstd l - b))

theorem B_sub_approxB (hstd : S.IsStandard) (hC15 : MaxThickTowerDerivationStructure K F) (hB : TowerFieldsBasicFacts K F) (hC10 : ChartDerivationLatticeBasis K F)
    (hdz : S.PartialDenseExists) (l q : Fin S.trdeg) (b : algClosureInCompletion K) (hb : (b : Ω) ∈ S.towerTopField) :
    S.connectionEntry l q - ((approxB S hstd l q b : algClosureInCompletion K) : Ω) =
      -∑ e, S.extendedBasisDerivation e (S.denseBlock l - b) * S.partialDenseFn q (S.coeff e) := by
  have hle := towerTopField_le_Ka_of_isStandard S hstd hB
  have hmem : ∀ e, S.extendedBasisDerivation e b ∈ algClosureInCompletion K := fun e => by
    rw [(extendedBasisDerivation_mem_boundedDerivations_and_eq_theta S hstd hC15 e).2 ⟨b, hb⟩]; exact hle (S.basisDerivation e ⟨b, hb⟩).2
  let tK : S.FlatCoordIndex → algClosureInCompletion K := fun e => ⟨S.extendedBasisDerivation e b, hmem e⟩
  have htK : ∀ e, S.partialDense q (tK e) = 0 := fun e => by
    refine dz_eq_zero_of_mem_towerTopField S hdz q _ ?_
    show S.extendedBasisDerivation e b ∈ S.towerTopField
    rw [(extendedBasisDerivation_mem_boundedDerivations_and_eq_theta S hstd hC15 e).2 ⟨b, hb⟩]; exact (S.basisDerivation e ⟨b, hb⟩).2
  have hDb : S.derivation b = ∑ e, coeffKa S hstd hB e * tK e := by
    apply Subtype.val_injective
    have h1 : ((S.derivation b : algClosureInCompletion K) : Ω) = S.extendedDerivation b := by
      rw [← Df_coe_Ka, (extendedDerivation_mem_boundedDerivations_and_eq_Df S hstd hC15 hB).2 ⟨b, hb⟩]
    rw [h1, extendedDerivation_eq_sum_f_smul_extendedBasisDerivation S hstd hC15 hB hC10]
    rw [sum_derivation_apply_self]
    simp only [Derivation.smul_apply, smul_eq_mul]
    push_cast
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [coeffKa_coe]
  have hdzDb : ((S.partialDense q (S.derivation b) : algClosureInCompletion K) : Ω) = ∑ e, S.extendedBasisDerivation e b * S.partialDenseFn q (S.coeff e) := by
    rw [hDb, map_sum]
    push_cast
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Derivation.leibniz, htK, smul_zero, zero_add, smul_eq_mul, ← coeffKa_coe S hstd hB e]
    show ((tK e : algClosureInCompletion K) : Ω) * ((S.partialDense q (coeffKa S hstd hB e) : algClosureInCompletion K) : Ω) = _
    rw [show S.partialDenseFn q ((coeffKa S hstd hB e : algClosureInCompletion K) : Ω) = _ from derivationToFun_coe_Ka (S.partialDense q) _]
  have hAb : ((approxB S hstd l q b : algClosureInCompletion K) : Ω) = S.partialDenseFn q (S.denseCoeff l) - ∑ e, S.extendedBasisDerivation e b * S.partialDenseFn q (S.coeff e) := by
    unfold approxB
    rw [map_sub, map_sub]
    push_cast
    rw [hdzDb]
    congr 1
    show _ = derivationToFun (S.partialDense q) (S.derivationFn (S.denseBlock l))
    rw [show S.denseBlock l = ((zKa S hstd l : algClosureInCompletion K) : Ω) from rfl, Df_coe_Ka, derivationToFun_coe_Ka]
  rw [hAb]
  unfold DenseBlockData.connectionEntry
  simp only [map_sub, sub_mul, Finset.sum_sub_distrib]
  ring

end

namespace DenseBlockData

variable (S : DenseBlockData F)

theorem fixedByDecompositionGroup_eq_completionIn_and_B_mem_completionIn (hC2 : HenselisationFixedFieldAveraging K) (hC15 : MaxThickTowerDerivationStructure K F) (hB : TowerFieldsBasicFacts K F) (hC10 : ChartDerivationLatticeBasis K F) :
    S.GaloisFixedEqKhatMatrixEntries := by
  intro hstd _
  have hdz := S.partialDenseExists_of_isStandard hstd hB
  have hst := S.isTowerTopGaloisStable_of_isStandard hstd hB
  have hKG := hC2.2.1
  refine ⟨hKG, fun l q => ?_⟩
  rw [← hKG]
  intro σ hσ ε hε
  have hL : ∀ e, ∃ L : ℝ, 0 < L ∧ ∀ x, ‖S.extendedBasisDerivation e x‖ ≤ L * ‖x‖ := fun e =>
    lipschitz_of_bdd_derivation _ (bdd_of_mem_boundedDerivations hC15 (extendedBasisDerivation_mem_boundedDerivations_and_eq_theta S hstd hC15 e).1)
  choose L hLpos hLb using hL
  set M := ∑ e, L e * ‖S.partialDenseFn q (S.coeff e)‖ with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun e _ => mul_nonneg (hLpos e).le (norm_nonneg _)
  have hbound : ∀ b : algClosureInCompletion K, (b : Ω) ∈ S.towerTopField →
      ‖S.connectionEntry l q - ((approxB S hstd l q b : algClosureInCompletion K) : Ω)‖ ≤ M * ‖S.denseBlock l - b‖ := by
    intro b hb
    rw [B_sub_approxB S hstd hC15 hB hC10 hdz l q b hb, norm_neg]
    refine (norm_sum_le _ _).trans ?_
    rw [hM, Finset.sum_mul]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [norm_mul]
    calc ‖S.extendedBasisDerivation e (S.denseBlock l - b)‖ * ‖S.partialDenseFn q (S.coeff e)‖
        ≤ (L e * ‖S.denseBlock l - b‖) * ‖S.partialDenseFn q (S.coeff e)‖ := by gcongr; exact hLb e _
      _ = L e * ‖S.partialDenseFn q (S.coeff e)‖ * ‖S.denseBlock l - b‖ := by ring
  have hdense : Dense (S.towerTopField : Set Ω) := hC15.2.1 S.tower hstd.tower_maxThick
  obtain ⟨b0, hb0, hd⟩ := hdense.exists_dist_lt (S.denseBlock l) (show 0 < ε / (M + 1) by positivity)
  rw [dist_eq_norm] at hd
  have hle := towerTopField_le_Ka_of_isStandard S hstd hB
  set b : algClosureInCompletion K := ⟨b0, hle hb0⟩ with hbdef
  have hfin : M * ‖S.denseBlock l - b0‖ < ε := by
    calc M * ‖S.denseBlock l - b0‖ ≤ M * (ε / (M + 1)) := by gcongr
      _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  refine ⟨approxB S hstd l q b, lt_of_le_of_lt (hbound b hb0) hfin, ?_⟩
  have hzfix : σ (zKa S hstd l) = zKa S hstd l := hσ.1 _ (hstd.denseBlock_mem_field l)
  have hσA : σ (approxB S hstd l q b) = approxB S hstd l q (σ b) := by
    unfold approxB
    rw [← dz_comm_decompositionGroup S hstd hB hdz hst σ hσ, ← D_comm_decompositionGroup S hstd σ hσ, map_sub, hzfix]
  have hσb : ((σ b : algClosureInCompletion K) : Ω) ∈ S.towerTopField := hst σ hσ b hb0
  have hnorm : ‖S.denseBlock l - ((σ b : algClosureInCompletion K) : Ω)‖ = ‖S.denseBlock l - b0‖ := by
    have := hσ.2 (zKa S hstd l - b)
    rw [map_sub, hzfix] at this
    exact this
  rw [hσA]
  calc ‖S.connectionEntry l q - ((approxB S hstd l q (σ b) : algClosureInCompletion K) : Ω)‖ ≤ M * ‖S.denseBlock l - ((σ b : algClosureInCompletion K) : Ω)‖ :=
        hbound _ hσb
    _ = M * ‖S.denseBlock l - b0‖ := by rw [hnorm]
    _ < ε := hfin

end DenseBlockData

end

end Foliation.Curves.Local.NormalModule
