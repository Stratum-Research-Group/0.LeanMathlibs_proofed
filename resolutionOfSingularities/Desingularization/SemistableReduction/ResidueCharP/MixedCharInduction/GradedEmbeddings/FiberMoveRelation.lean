import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GroupMovingSeriesExistence
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystemExistence
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GroupMovingSeries
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.FixingFlatRank
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GradedClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Move
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Twist
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.RelationStabilizerNilpotence
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LeastMissingCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.CoefficientAutomorphism
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ResidueFieldOfClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GaussPointIndependence
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ResidueFieldFiniteRank
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ResidueFieldOfPoint
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.IsometryCharacter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.StabilizerFlatRank
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open Set
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.CompatibleResidueGround
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField RealHahnSeriesField.C RealHahnSeriesField.coeff_C_zero RealHahnSeriesField.norm_C_le_one SupportInValueGroup ExistsConcreteSystem FiniteSupportAndConnectedSubgroupsNilpotent CoeffsInBaseField CoeffsInBaseField.isRkFinite_gradedEmbeddingResidueField CoeffsInBaseField.gradedEmbeddingResidueField_gradedClass_pointClass CoeffsInBaseField.MoveRel CoeffsInBaseField.MoveRel.moveClass_eq CoeffsInBaseField.exists_isFlat_eRk_le_of_fixing_smul_eq CoeffsInBaseField.isGaussPoint_of_algebraicIndependent CoeffsInBaseField.algebraicIndependent_of_isGaussPoint CoeffsInBaseField.exists_isometry_smul_eq_residueAutHom_eq CoeffsInBaseField.residueIntermediateField_le_of_isMove CoeffsInBaseField.exists_gradedTrivial_smul_eq_pointClass_coeff_mem CoeffsInBaseField.residueAutHom_conj_of_mem_gradedTrivial CoeffsInBaseField.moveSystem CoeffsInBaseField.moveSystem_connectedSubgroupsNilpotent CoeffsInBaseField.exists_isometry_smul_eq GradedEmbedding PointClass pointsOverValuation existsConcreteSystem finiteSupportAndConnectedSubgroupsNilpotent pointClass
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass hiding smul_eq_of_mem_gradedTrivial coe_smul exists_mem_gradedTrivial_smul_toNearQuotient_eq mem_pointsOverValuation_of_isMove isMove_comp exists_isMove isGaussPoint_of_isMove isNear_of_isMove isMove_symm gradedClass gradedClass_pointClass_eq_iff gradedClass_smul gradedClass_pointClass exists_eq_pointClass
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists
universe u v

variable {k₀ k : Type u} {K : Type*} {κ : Type v} [Field k₀] [Field k] [Field K] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k K]
  [Algebra k (OfResidueField κ)] [Algebra k₀ κ] [hT : CompatibleResidueGround k₀ k κ] {n N : ℕ}
  {v : AbsoluteValue K ℝ} {I : Type*} {E : I → Type*} [∀ i, NormedField (E i)]
  [∀ i, Algebra k (E i)] (T : ∀ i, GaussPointFamily k (E i) v N)

def MoveRel (l : I × Bool) (a : Fin N → κ) (y y' : PointClass k κ v) : Prop :=
  ∃ (a' : Fin N → OfResidueField κ) (Q Q' : K →ₐ[k] OfResidueField κ), (T l.1).IsMove l.2 a' Q Q' ∧
    (∀ j, (a' j).coeff 0 = a j) ∧ y.1 = toNearQuotient Q ∧ y'.1 = toNearQuotient Q'

open Classical in
noncomputable def move (l : I × Bool) (a : Fin N → κ) (y : PointClass k κ v) : PointClass k κ v :=
  if h : ∃ y', MoveRel T l a y y' then h.choose else y

variable {T} {l : I × Bool} {a : Fin N → κ} {y y' y'' : PointClass k κ v}

theorem MoveRel.unique (h : MoveRel T l a y y') (h' : MoveRel T l a y y'') : y' = y'' := by
  obtain ⟨a₁, Q, Q', h1, h2, h3, h4⟩ := h
  obtain ⟨a₂, P, P', g1, g2, g3, g4⟩ := h'
  refine Subtype.ext (h4.trans ((toNearQuotient_eq_iff.2 ?_).trans g4.symm))
  exact Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.isNear_of_isMove h1 g1 (toNearQuotient_eq_iff.1 (h3.symm.trans g3)) fun i => (g2 i).trans (h2 i).symm

theorem MoveRel.move_eq (h : MoveRel T l a y y') : move T l a y = y' := by
  have h' : ∃ y', MoveRel T l a y y' := ⟨y', h⟩
  rw [move, dif_pos h']
  exact h'.choose_spec.unique h

theorem MoveRel.smul (h : MoveRel T l a y y') (g : isometries k (OfResidueField κ)) :
    MoveRel T l (fun j => hT.residueAut g (a j)) (g • y) (g • y') := by
  obtain ⟨a', Q, Q', h1, h2, h3, h4⟩ := h
  exact ⟨_, _, _, Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.isMove_comp h1 g, fun j => (hT.residueAut_coeff_zero g ((Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.isGaussPoint_of_isMove h1).1 j)).symm.trans (congrArg (hT.residueAut g) (h2 j)),
    by rw [Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.coe_smul, h3, smul_toNearQuotient], by rw [Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.coe_smul, h4, smul_toNearQuotient]⟩

theorem MoveRel.symm {i : I} {b : Bool} (h : MoveRel T (i, b) a y y') : MoveRel T (i, !b) a y' y :=
  let ⟨a', Q, Q', h1, h2, h3, h4⟩ := h
  ⟨a', Q', Q, Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.isMove_symm h1, h2, h4, h3⟩

theorem MoveRel.elim (h : MoveRel T l a y y') : ∃ (a' : Fin N → OfResidueField κ) (Q Q' : K →ₐ[k] OfResidueField κ),
    (T l.1).IsMove l.2 a' Q Q' ∧ (fun j => (a' j).coeff 0) = a ∧ hT.residueFieldOfClass (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.gradedClass y) = hT.residueFieldOfPoint Q ∧
      hT.residueFieldOfClass (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.gradedClass y') = hT.residueFieldOfPoint Q' := by
  obtain ⟨a', Q, Q', h1, h2, h3, h4⟩ := h
  refine ⟨a', Q, Q', h1, funext h2, ?_, ?_⟩
  · rw [← CompatibleResidueGround.residueFieldOfClass_gradedClass_toPointClass Q (mem_pointsOver_of_isMove (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.isMove_symm h1))]
    exact congrArg (fun y => hT.residueFieldOfClass (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.gradedClass y)) (Subtype.ext h3)
  · rw [← CompatibleResidueGround.residueFieldOfClass_gradedClass_toPointClass Q' (mem_pointsOver_of_isMove h1)]
    exact congrArg (fun y => hT.residueFieldOfClass (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.gradedClass y)) (Subtype.ext h4)

variable [∀ i, IsUltrametricDist (E i)]

theorem moveRel_move_of_algebraicIndependent (l : I × Bool) (h : AlgebraicIndependent (hT.residueFieldOfClass (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.gradedClass y)) a) :
    MoveRel T l a y (move T l a y) := by
  obtain ⟨Q, hQ, rfl⟩ := exists_eq_toPointClass y
  rw [CompatibleResidueGround.residueFieldOfClass_gradedClass_toPointClass] at h
  obtain ⟨Q', h'⟩ := Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.exists_isMove (T l.1) l.2 hQ (CompatibleResidueGround.isGaussPoint_of_algebraicIndependent (a := fun j => TeichmullerSeries.teichmullerHom (a j))
    (fun j => TeichmullerSeries.norm_teichmullerHom_le_one _) (by simpa using h))
  have : MoveRel T l a (toPointClass Q hQ) (toPointClass Q' (mem_pointsOver_of_isMove h')) :=
    ⟨_, Q, Q', h', fun j => TeichmullerSeries.coeff_teichmullerHom_zero _, rfl, rfl⟩
  rwa [this.move_eq]

section
variable [ExponentsInValueGroup k κ] [IsAlgClosed κ]

noncomputable def moveSystem (T : ∀ i, GaussPointFamily k (E i) v N) (hn : Algebra.trdeg k K ≤ n)
    (hinf : ¬ (AlgebraicIndependent.matroid k₀ κ).IsRkFinite univ) :
    MoveSystem k₀ κ (isometries k (OfResidueField κ)) (PointClass k κ v) (GradedEmbedding k κ v) I N n where
  res := hT.residueAut
  xi := Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.gradedClass
  L := hT.residueFieldOfClass
  Gp := (gradedTrivial k (OfResidueField κ)).subgroupOf (isometries k (OfResidueField κ))
  mv := move T
  xi_smul := Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.gradedClass_smul
  L_smul := hT.residueAut_mem_residueFieldOfClass_smul
  L_fin := CompatibleResidueGround.residueFieldOfClass_isRkFinite hn
  residueAction_apply_eq_of_mem_residueField := hT.residueAut_apply_eq_of_smul_eq
  Gp_normal := instNormalGradedTrivialSubgroupOfIsometries
  Gp_res _ hg := hT.residueAut_eq_one_of_mem_gradedTrivial hg
  Gp_xi _ hg := smul_eq_self_of_mem_gradedTrivial hg
  Gp_trans y y' h := by
    obtain ⟨P, hP, rfl⟩ := exists_eq_toPointClass y
    obtain ⟨Q, hQ, rfl⟩ := exists_eq_toPointClass y'
    obtain ⟨g, h1, h2⟩ := exists_gradedTrivial_smul_toNearQuotient_eq ((gradedClass_eq_iff hP hQ).1 h)
    exact ⟨g, h1, Subtype.ext h2⟩
  trans := CompatibleResidueGround.exists_smul_eq_of_trdeg_le hn
  lift := CompatibleResidueGround.exists_smul_eq_self_residueAut_eq
  mv_smul g l _ _ h := ((moveRel_move_of_algebraicIndependent l h).smul g).move_eq.symm
  legal_mv l a y h := by
    obtain ⟨a', Q, Q', h1, rfl, -, h3⟩ := (moveRel_move_of_algebraicIndependent (T := T) l h).elim
    rw [h3]
    exact CompatibleResidueGround.algebraicIndependent_of_isGaussPoint (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.isGaussPoint_of_isMove (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.isMove_symm h1))
  L_mv l a y h := by
    obtain ⟨a', Q, Q', h1, rfl, h2, h3⟩ := (moveRel_move_of_algebraicIndependent (T := T) l h).elim
    rw [h2, h3]
    exact CompatibleResidueGround.residueFieldOfPoint_le_sup_adjoin_of_isMove h1
  mv_inv i b _ _ h := (moveRel_move_of_algebraicIndependent (i, b) h).symm.move_eq
  bound := CompatibleResidueGround.exists_isFlat_eRk_le_of_stabilizer hn hinf

variable {T : ∀ i, GaussPointFamily k (E i) v N} {hn : Algebra.trdeg k K ≤ n}
  {hinf : ¬ (AlgebraicIndependent.matroid k₀ κ).IsRkFinite univ} {y₀ : PointClass k κ v}
  {P : K →ₐ[k] OfResidueField κ} {hP : P ∈ pointsOver k κ v}

def fiberEquiv (h : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.gradedClass (toPointClass P hP) = Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.gradedClass y₀) : (moveSystem T hn hinf).Fiber y₀ ≃ gradedClasses P where
  toFun y := ⟨y.1.1, by
    obtain ⟨y, hy⟩ := y
    obtain ⟨Q, hQ, rfl⟩ := exists_eq_toPointClass y
    exact ⟨Q, (gradedClass_eq_iff hP hQ).1 (h.trans hy.symm), rfl⟩⟩
  invFun z := ⟨⟨z.1, by
    obtain ⟨Q, hQ, e⟩ := z.2
    exact ⟨Q, fun f => (hQ.norm_eq f).trans (hP f), e⟩⟩, by
    obtain ⟨_, Q, hQ, rfl⟩ := z
    exact ((gradedClass_eq_iff hP fun f => (hQ.norm_eq f).trans (hP f)).2 hQ).symm.trans h⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def fiberGroupEmbedding (h : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.gradedClass (toPointClass P hP) = Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.gradedClass y₀) : (moveSystem T hn hinf).finiteRankSupportSubgroup y₀ →* equivariantPerms P where
  toFun γ := ⟨(fiberEquiv h).permCongr γ.1, fun g hg z => Subtype.ext (congrArg (fun y : PointClass k κ v => y.1)
    (γ.2.1 g.1 hg ((fiberEquiv h).symm z) ((fiberEquiv h).symm (g • z)) rfl))⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem fiberGroupEmbedding_injective (h : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.gradedClass (toPointClass P hP) = Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.gradedClass y₀) :
    Function.Injective (fiberGroupEmbedding (T := T) (hn := hn) (hinf := hinf) h) := fun _ _ e =>
  Subtype.ext ((fiberEquiv h).permCongr.injective (congrArg Subtype.val e))

theorem fiberGroupEmbedding_smul (h : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.gradedClass (toPointClass P hP) = Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.gradedClass y₀) {ρ : isometries k (OfResidueField κ)}
    (hρ : (ρ : OfResidueField κ ≃ₐ[k] OfResidueField κ) ∈ gradedTrivial k (OfResidueField κ)) (s : gradedStabilizer P) (hs : (ρ⁻¹ * s.1 * ρ) • y₀ = y₀)
    (g : (moveSystem T hn hinf).Stabilizer y₀) (hg : hT.residueAut g.val = hT.residueAut s.1) (γ : (moveSystem T hn hinf).finiteRankSupportSubgroup y₀) :
    fiberGroupEmbedding h (g • γ) = s • fiberGroupEmbedding h γ := by
  let g' : (moveSystem T hn hinf).Stabilizer y₀ := MoveSystem.Stabilizer.mk _ _ hs
  have h1 : g • γ = g' • γ := by
    rw [← inv_smul_eq_iff, ← mul_smul]
    obtain ⟨D, -, hD⟩ := γ.2.2
    refine Subtype.ext (Equiv.ext fun y => ?_)
    rw [MoveSystem.finiteRankSupportSubgroup.smul_apply, ← hD, smul_inv_smul]
    intro c _
    change hT.residueAut ((ρ⁻¹ * s.1 * ρ)⁻¹ * g.val) c = c
    rw [map_mul, map_inv, CompatibleResidueGround.residueAut_conj_of_mem_gradedTrivial hρ, hg, inv_mul_cancel]
    rfl
  let r : gradedStabilizer P := ⟨ρ, mem_gradedStabilizer_of_mem_gradedTrivial P hρ⟩
  have h2 : fiberGroupEmbedding h (g' • γ) = (r⁻¹ * s * r) • fiberGroupEmbedding h γ := rfl
  have h3 : ∀ u : gradedStabilizer P, (u.1 : OfResidueField κ ≃ₐ[k] OfResidueField κ) ∈ gradedTrivial k (OfResidueField κ) → ∀ δ : equivariantPerms P, u • δ = δ :=
    fun u hu δ => Subtype.ext (Equiv.ext fun z => by
      rw [equivariantPerms.smul_apply, ← δ.2 u hu, smul_inv_smul])
  rw [h1, h2, mul_smul, mul_smul, h3 r hρ, h3 r⁻¹ (inv_mem hρ)]

theorem moveSystem_connectedSubgroupsNilpotent [Algebra.EssFiniteType k K] (p : ℕ) [Fact p.Prime] [CharP k₀ p]
    (T : ∀ i, GaussPointFamily k (E i) v N) (hn : Algebra.trdeg k K ≤ n)
    (hinf : ¬ (AlgebraicIndependent.matroid k₀ κ).IsRkFinite univ) : (moveSystem T hn hinf).ConnectedSubgroupsNilpotent := by
  rintro y₀ _ ⟨A, g₀, hA, rfl⟩
  obtain ⟨ρ, P, hP, D, hρ, hD, e, hc⟩ := CompatibleResidueGround.exists_gradedTrivial_smul_eq_coeff_mem_closureField hn y₀ (hT.residueFieldOfClass (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.gradedClass y₀))
  have h : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.gradedClass (toPointClass P hP) = Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.gradedClass y₀ := by rw [← e, Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.gradedClass_smul, smul_eq_self_of_mem_gradedTrivial hρ]
  have hDRkFinite : (algebraicMatroid (hT.residueFieldOfClass (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.gradedClass y₀)) κ).IsRkFinite D := Matroid.isRkFinite_of_finite _ hD
  have hB := isFiniteRankFlat_closure (hDRkFinite.union hA.2)
  set B := (algebraicMatroid (hT.residueFieldOfClass (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.gradedClass y₀)) κ).closure (D ∪ A) with hBdef
  obtain ⟨⟨x, hx⟩, -, -, h4, -⟩ := (genericsOfConnectedSubgroup κ _ _ ((moveSystem T hn hinf).isHomogeneousMatroidAction_stabilizer hinf y₀) _ n
    ((moveSystem T hn hinf).hasBoundedSupport_finiteRankSupportSubgroup y₀) A g₀ hA).2 B hB (subset_closure_of_subset rfl subset_union_right)
  rw [← h4 x hx]
  let : MulDistribMulAction (κ ≃ₐ[matroidClosureField (hT.residueFieldOfClass (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.gradedClass y₀)) D] κ) (equivariantPerms P) :=
    MulDistribMulAction.compHom (equivariantPerms P) (hT.coeffAutOfPoint P hc)
  have hDB : (algebraicMatroid (hT.residueFieldOfClass (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.gradedClass y₀)) κ).closure D ⊆ B :=
    (algebraicMatroid (hT.residueFieldOfClass (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.gradedClass y₀)) κ).closure_subset_closure subset_union_left
  have hU : D ∪ B = B := union_eq_self_of_subset_left (subset_closure_of_subset rfl subset_union_left)
  have hB' : IsFiniteRankFlat (algebraicMatroid (matroidClosureField (hT.residueFieldOfClass (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.gradedClass y₀)) D) κ) B :=
    ⟨Matroid.isFlat_iff_closure_eq.2 (by rw [closure_matroidClosureField, hU, hB.closure_eq]),
      (isRkFinite_matroidClosureField_iff hDRkFinite).2 (hDRkFinite.union hB.2)⟩
  have h5 := ((powSubgroup_le_relStabilizer k₀ k K (matroidClosureField (hT.residueFieldOfClass (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.gradedClass y₀)) D) κ p hT n hn (fun h => hinf
    ((isRkFinite_intermediateField_iff (CompatibleResidueGround.residueFieldOfClass_isRkFinite hn _)).1 (((isRkFinite_matroidClosureField_iff hDRkFinite).1 h).subset subset_union_right))) P hc).2
    _ ⟨B, fiberGroupEmbedding h x, hB', rfl⟩).1
  have hs : ∀ σ : κ ≃ₐ[matroidClosureField (hT.residueFieldOfClass (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.gradedClass y₀)) D] κ, (ρ⁻¹ * hT.coeffAut σ * ρ) • y₀ = y₀ := fun σ =>
    CoeffsInBaseField.inv_mul_mul_smul_eq_iff.2 (by
      rw [e]
      exact Subtype.ext (congrArg toNearQuotient (hT.coeffAut_comp_eq_of_coeff_mem_range P hc σ)))
  have h6 : ∀ z ∈ typeOrbit ((moveSystem T hn hinf).Stabilizer y₀) B x,
      fiberGroupEmbedding h z ∈ typeOrbit (κ ≃ₐ[matroidClosureField (hT.residueFieldOfClass (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.gradedClass y₀)) D] κ) B (fiberGroupEmbedding h x) := by
    rintro _ ⟨g, hg, rfl⟩
    let σ : κ ≃ₐ[matroidClosureField (hT.residueFieldOfClass (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.gradedClass y₀)) D] κ := AlgEquiv.ofRingEquiv (f := (hT.residueAut g.val).toRingEquiv)
      fun c => Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.mem_fixingSubgroup_iff.1 hg c (hDB ((coe_matroidClosureField D).le c.2))
    exact ⟨σ, Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.mem_fixingSubgroup_iff.2 ((Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.mem_fixingSubgroup_iff (σ := g)).1 hg), (fiberGroupEmbedding_smul h hρ (hT.coeffAutOfPoint P hc σ) (hs σ) g
      (AlgEquiv.ext fun c => (hT.residueAut_coeffAut σ c).symm) x).symm⟩
  have h7 : connectedSubgroup ((moveSystem T hn hinf).Stabilizer y₀) B x ≤
      (connectedSubgroup (κ ≃ₐ[matroidClosureField (hT.residueFieldOfClass (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.gradedClass y₀)) D] κ) B (fiberGroupEmbedding h x)).comap (fiberGroupEmbedding h) :=
    connectedSubgroup_le_of_forall_mul_inv_mem fun a ha b hb => by
      rw [Subgroup.mem_comap, map_mul, map_inv]
      exact mul_inv_mem_connectedSubgroup (h6 a ha) (h6 b hb)
  refine Subgroup.isNilpotent_of_ker_le_center
    (((fiberGroupEmbedding h).comp (Subgroup.subtype _)).codRestrict
      (connectedSubgroup (κ ≃ₐ[matroidClosureField (hT.residueFieldOfClass (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.gradedClass y₀)) D] κ) B (fiberGroupEmbedding h x)) fun z => h7 z.2) fun z hz => ?_
  have : z = 1 := Subtype.ext (fiberGroupEmbedding_injective h ((congrArg Subtype.val hz).trans (map_one _).symm))
  rw [this]
  exact one_mem _

end

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.CompatibleResidueGround
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField RealHahnSeriesField.C RealHahnSeriesField.coeff_C_zero RealHahnSeriesField.norm_C_le_one SupportInValueGroup ExistsConcreteSystem FiniteSupportAndConnectedSubgroupsNilpotent CoeffsInBaseField CoeffsInBaseField.isRkFinite_gradedEmbeddingResidueField CoeffsInBaseField.gradedEmbeddingResidueField_gradedClass_pointClass CoeffsInBaseField.MoveRel CoeffsInBaseField.MoveRel.moveClass_eq CoeffsInBaseField.exists_isFlat_eRk_le_of_fixing_smul_eq CoeffsInBaseField.isGaussPoint_of_algebraicIndependent CoeffsInBaseField.algebraicIndependent_of_isGaussPoint CoeffsInBaseField.exists_isometry_smul_eq_residueAutHom_eq CoeffsInBaseField.residueIntermediateField_le_of_isMove CoeffsInBaseField.exists_gradedTrivial_smul_eq_pointClass_coeff_mem CoeffsInBaseField.residueAutHom_conj_of_mem_gradedTrivial CoeffsInBaseField.moveSystem CoeffsInBaseField.moveSystem_connectedSubgroupsNilpotent CoeffsInBaseField.exists_isometry_smul_eq GradedEmbedding PointClass pointsOverValuation existsConcreteSystem finiteSupportAndConnectedSubgroupsNilpotent pointClass
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass hiding smul_eq_of_mem_gradedTrivial coe_smul exists_mem_gradedTrivial_smul_toNearQuotient_eq mem_pointsOverValuation_of_isMove isMove_comp exists_isMove isGaussPoint_of_isMove isNear_of_isMove isMove_symm gradedClass gradedClass_pointClass_eq_iff gradedClass_smul gradedClass_pointClass exists_eq_pointClass
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists
universe u w x y

theorem existsMoveSystemOfFamilies : ExistsMoveSystemOfFamilies.{u, w, x, y} := by
  intro k₀ k K κ _ _ _ _ _ _ _ _ _ _ p _ _ hT hS n hn hinf v I N E _ _ _ T
  have := hT
  refine ⟨CompatibleResidueGround.moveSystem T hn hinf, gradedClass_toPointClass, fun Q hQ => congrArg SetLike.coe (CompatibleResidueGround.residueFieldOfClass_gradedClass_toPointClass Q hQ),
    fun _ => Iff.rfl, fun g z hz => hT.residueAut_coeff_zero g hz, fun i b Q hQ a' ha h => ?_, CompatibleResidueGround.moveSystem_connectedSubgroupsNilpotent p T hn hinf⟩
  have h' : AlgebraicIndependent (hT.residueFieldOfClass (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.gradedClass (toPointClass Q hQ))) fun j => (a' j).coeff 0 := h
  rw [CompatibleResidueGround.residueFieldOfClass_gradedClass_toPointClass] at h'
  obtain ⟨Q', h1⟩ := Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.exists_isMove (T i) b hQ (CompatibleResidueGround.isGaussPoint_of_algebraicIndependent ha h')
  exact ⟨Q', mem_pointsOver_of_isMove h1, h1, CompatibleResidueGround.MoveRel.move_eq (l := (i, b)) ⟨a', Q, Q', h1, fun _ => rfl, rfl, rfl⟩⟩

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord
