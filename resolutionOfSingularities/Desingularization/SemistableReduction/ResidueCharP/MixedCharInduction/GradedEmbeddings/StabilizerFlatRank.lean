import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GradedEmbeddingStabilization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GroupMovingSeriesExistence
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GroupMovingSeries
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.FixingFlatRank
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GradedClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Move
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Twist
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LeastMissingCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.CoefficientAutomorphism
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ResidueFieldOfClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GaussPointIndependence
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ResidueFieldFiniteRank
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ResidueFieldOfPoint
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.IsometryCharacter
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open Set
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.CompatibleResidueGround
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField StabilizedHasFlatSupportRankLeTrdeg SupportInValueGroup CoeffsInBaseField CoeffsInBaseField.exists_isometry_smul_toNearQuotient_eq CoeffsInBaseField.exists_gradedTrivial_coeff_mem_closure_finite CoeffsInBaseField.exists_algEquiv_coeff_zero_eq_of_norm_eq CoeffsInBaseField.isRkFinite_residueIntermediateField GradedEmbedding PointClass pointsOverValuation stabilizedHasFlatSupportRankLeTrdeg pointClass
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass hiding comp_mem_pointsOverValuation gradedClass gradedClass_smul gradedClass_pointClass exists_eq_pointClass
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists
universe u v

variable {k₀ k : Type u} {K : Type*} {κ : Type v} [Field k₀] [Field k] [Field K] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k K] [Algebra k (OfResidueField κ)]
  [Algebra k₀ κ] [hT : CompatibleResidueGround k₀ k κ] {n : ℕ} {v : AbsoluteValue K ℝ}
include hT

theorem residueFieldOfClass_gradedClass_toPointClass (Q : K →ₐ[k] OfResidueField κ) (hQ : Q ∈ pointsOver k κ v) : hT.residueFieldOfClass (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.gradedClass (toPointClass Q hQ)) = hT.residueFieldOfPoint Q := by
  rw [gradedClass_toPointClass]
  rfl

theorem residueFieldOfClass_isRkFinite [IsAlgClosed κ] (hn : Algebra.trdeg k K ≤ n) (x : GradedEmbedding k κ v) :
    (algebraicMatroid k₀ κ).IsRkFinite (hT.residueFieldOfClass x) := Quotient.inductionOn x fun Q => CompatibleResidueGround.residueFieldOfPoint_isRkFinite hn Q.1

theorem exists_smul_eq_self_residueAut_eq [ExponentsInValueGroup k κ] [IsAlgClosed κ] (y : PointClass k κ v) (τ : κ ≃ₐ[k₀] κ) (h : ∀ c ∈ hT.residueFieldOfClass (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.gradedClass y), τ c = c) :
    ∃ g : isometries k (OfResidueField κ), g • y = y ∧ hT.residueAut g = τ := by
  obtain ⟨Q, hQ, rfl⟩ := exists_eq_toPointClass y
  rw [hT.residueFieldOfClass_gradedClass_toPointClass] at h
  obtain ⟨g, h1, h2⟩ := CompatibleResidueGround.exists_smul_toNearQuotient_eq_residueAut_eq (P := Q) (Q := Q) (fun _ => rfl) τ
    fun f hf => (h _ ⟨f, hf, rfl⟩).symm
  exact ⟨g, Subtype.ext h1, h2⟩

theorem exists_smul_eq_of_trdeg_le [ExponentsInValueGroup k κ] [IsAlgClosed κ] (hn : Algebra.trdeg k K ≤ n) (y y' : PointClass k κ v) :
    ∃ g : isometries k (OfResidueField κ), g • y = y' := by
  obtain ⟨P, hP, rfl⟩ := exists_eq_toPointClass y
  obtain ⟨Q, hQ, rfl⟩ := exists_eq_toPointClass y'
  have h : ∀ f, ‖Q f‖ = ‖P f‖ := fun f => (hQ f).trans (hP f).symm
  obtain ⟨τ, hτ⟩ := CompatibleResidueGround.exists_algEquiv_coeff_zero_eq_of_norm_eq h (CompatibleResidueGround.residueFieldOfPoint_isRkFinite hn P)
  obtain ⟨g, h1, -⟩ := CompatibleResidueGround.exists_smul_toNearQuotient_eq_residueAut_eq h τ hτ
  exact ⟨g, Subtype.ext h1⟩

theorem exists_gradedTrivial_smul_eq_coeff_mem_closureField [IsAlgClosed κ] (hn : Algebra.trdeg k K ≤ n) (y₀ : PointClass k κ v)
    (L : IntermediateField k₀ κ) :
    ∃ (ρ : isometries k (OfResidueField κ)) (P : K →ₐ[k] OfResidueField κ) (hP : P ∈ pointsOver k κ v) (D : Set κ),
      (ρ : OfResidueField κ ≃ₐ[k] OfResidueField κ) ∈ gradedTrivial k (OfResidueField κ) ∧ D.Finite ∧ ρ • y₀ = toPointClass P hP ∧
      ∀ f γ, (P f).coeff γ ∈ range (algebraMap (matroidClosureField L D) κ) := by
  obtain ⟨Q, hQ, rfl⟩ := exists_eq_toPointClass y₀
  obtain ⟨ρ, hρ, D, hD, h⟩ := CompatibleResidueGround.exists_gradedTrivial_coeff_mem_closure_of_finite hn Q
  refine ⟨⟨ρ, gradedTrivial_le_isometries hρ⟩, _, comp_mem_pointsOver _ hQ, D, hρ, hD, rfl, fun f γ => ?_⟩
  rw [range_algebraMap_matroidClosureField, closure_eq_closure_union_range_algebraMap (K := k₀)]
  exact (algebraicMatroid k₀ κ).closure_subset_closure subset_union_right (h f γ)

theorem residueAut_conj_of_mem_gradedTrivial {ρ : isometries k (OfResidueField κ)} (hρ : (ρ : OfResidueField κ ≃ₐ[k] OfResidueField κ) ∈ gradedTrivial k (OfResidueField κ))
    (g : isometries k (OfResidueField κ)) : hT.residueAut (ρ⁻¹ * g * ρ) = hT.residueAut g := by
  rw [map_mul, map_mul, map_inv, hT.residueAut_eq_one_of_mem_gradedTrivial hρ, inv_one, one_mul, mul_one]

theorem exists_isFlat_eRk_le_of_stabilizer [ExponentsInValueGroup k κ] [IsAlgClosed κ] (hn : Algebra.trdeg k K ≤ n) (hinf : ¬ (algebraicMatroid k₀ κ).IsRkFinite univ)
    (y₀ y : PointClass k κ v) (S : Set κ) (fS : (algebraicMatroid k₀ κ).IsRkFinite S)
    (hS : ∀ g : isometries k (OfResidueField κ), g • y₀ = y₀ → (∀ c ∈ S, hT.residueAut g c = c) → g • y = y) :
    ∃ S' : Set κ, (algebraicMatroid (hT.residueFieldOfClass (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.gradedClass y₀)) κ).IsFlat S' ∧ (algebraicMatroid (hT.residueFieldOfClass (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.gradedClass y₀)) κ).eRk S' ≤ n ∧
      ∀ g : isometries k (OfResidueField κ), g • y₀ = y₀ → (∀ c ∈ S', hT.residueAut g c = c) → g • y = y := by
  obtain ⟨ρ, P, hP, D, hρ, hD, e, hc⟩ := exists_gradedTrivial_smul_eq_coeff_mem_closureField hn y₀ (hT.residueFieldOfClass (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.gradedClass y₀))
  refine exists_isFlat_eRk_le_stabilizing_of_lift hT.residueAut _ y₀ (fun h => hinf ((isRkFinite_intermediateField_iff (residueFieldOfClass_isRkFinite hn _)).1 h))
    (fun g hg => hT.residueAut_apply_eq_of_smul_eq g _ (by rw [← Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.gradedClass_smul, hg])) (fun τ => ?_)
    (Matroid.isRkFinite_of_finite _ hD) (fun y hy => ?_) y S
    ((isRkFinite_intermediateField_iff (residueFieldOfClass_isRkFinite hn _)).2 fS) hS
  · obtain ⟨g, h1, h2⟩ := exists_smul_eq_self_residueAut_eq y₀ (τ.restrictScalars k₀) fun c hc => τ.commutes ⟨c, hc⟩
    exact ⟨g, h1, fun c => by rw [h2]; rfl⟩
  obtain ⟨A, h1, h2, h3⟩ := existsFixingFlatRankLe k₀ k K (matroidClosureField (hT.residueFieldOfClass (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.gradedClass y₀)) D) κ hT n hn P hc (ρ • y).1
    fun g hg hf => congrArg Subtype.val ((conj_smul_eq_iff (y := y) (g := g) (ρ := ρ)).1 (hy (ρ⁻¹ * g * ρ) (conj_smul_eq_iff.2 (by
      rw [e]
      exact Subtype.ext (congrArg toNearQuotient (AlgHom.ext hf)))) fun c => by
        rw [residueAut_conj_of_mem_gradedTrivial hρ, hT.residueAut_eq_one_of_mem_gradedTrivial hg]; rfl))
  refine ⟨A, h1, h2, fun g hg hA => ?_⟩
  let σ : κ ≃ₐ[matroidClosureField (hT.residueFieldOfClass (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.gradedClass y₀)) D] κ := AlgEquiv.ofRingEquiv (f := (hT.residueAut g).toRingEquiv)
    fun x => hA _ (h1.closure ▸ BasePointStabilizer.algebraMap_mem_closure A x)
  have h4 : (ρ⁻¹ * hT.coeffAut σ * ρ) • y = y := conj_smul_eq_iff.2 (Subtype.ext (h3 σ hA))
  have h5 : (ρ⁻¹ * hT.coeffAut σ * ρ) • y₀ = y₀ := conj_smul_eq_iff.2 (by
    rw [e]
    exact Subtype.ext (congrArg toNearQuotient (hT.coeffAut_comp_eq_of_coeff_mem_range P hc σ)))
  have h6 : hT.residueAut (ρ⁻¹ * hT.coeffAut σ * ρ) = hT.residueAut g := by
    rw [residueAut_conj_of_mem_gradedTrivial hρ]
    exact AlgEquiv.ext (hT.residueAut_coeffAut σ)
  have h7 := hy ((ρ⁻¹ * hT.coeffAut σ * ρ)⁻¹ * g) (by rw [mul_smul, hg, inv_smul_eq_iff, h5])
    fun c => by rw [map_mul, map_inv, h6, inv_mul_cancel]; rfl
  rwa [mul_smul, inv_smul_eq_iff, h4] at h7

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.CompatibleResidueGround
