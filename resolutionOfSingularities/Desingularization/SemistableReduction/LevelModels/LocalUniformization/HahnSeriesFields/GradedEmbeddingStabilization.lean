import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GradedEmbeddingResidueField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.IsometryNearQuotient
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GradedTrivialMoves
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.FlatSupportRankBound
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GradedClassResidueField
open Set

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.CoeffsInBaseField
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass
universe u v

variable {k₀ k : Type u} {K : Type*} {κ : Type v} [Field k₀] [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k (RealHahnSeriesField κ)]
  [Algebra k₀ κ] [Algebra k₀ k] [hT : CoeffsInBaseField k₀ k κ] {n : ℕ} {v : AbsoluteValue K ℝ}
include hT

theorem gradedEmbeddingResidueField_gradedClass_pointClass (Q : K →ₐ[k] RealHahnSeriesField κ) (hQ : Q ∈ pointsOverValuation k κ v) : hT.gradedEmbeddingResidueField (gradedClass (pointClass Q hQ)) = hT.residueIntermediateField Q := by
  rw [gradedClass_pointClass]
  rfl

theorem isRkFinite_gradedEmbeddingResidueField [IsAlgClosed κ] (hn : Algebra.trdeg k K ≤ n) (x : GradedEmbedding k κ v) :
    (algebraicMatroid k₀ κ).IsRkFinite (hT.gradedEmbeddingResidueField x) :=
  Quotient.inductionOn x fun Q => CoeffsInBaseField.isRkFinite_residueIntermediateField hn Q.1

theorem exists_isometry_smul_eq_residueAutHom_eq [SupportInValueGroup k κ] [IsAlgClosed κ] (y : PointClass k κ v) (τ : κ ≃ₐ[k₀] κ) (h : ∀ c ∈ hT.gradedEmbeddingResidueField (gradedClass y), τ c = c) :
    ∃ g : isometries k (RealHahnSeriesField κ), g • y = y ∧ hT.residueAutHom g = τ := by
  obtain ⟨Q, hQ, rfl⟩ := exists_eq_pointClass y
  rw [hT.gradedEmbeddingResidueField_gradedClass_pointClass] at h
  obtain ⟨g, h1, h2⟩ := CoeffsInBaseField.exists_isometry_smul_toNearQuotient_eq (P := Q) (Q := Q) (fun _ => rfl) τ
    fun f hf => (h _ ⟨f, hf, rfl⟩).symm
  exact ⟨g, Subtype.ext h1, h2⟩

theorem exists_isometry_smul_eq [SupportInValueGroup k κ] [IsAlgClosed κ] (hn : Algebra.trdeg k K ≤ n) (y y' : PointClass k κ v) :
    ∃ g : isometries k (RealHahnSeriesField κ), g • y = y' := by
  obtain ⟨P, hP, rfl⟩ := exists_eq_pointClass y
  obtain ⟨Q, hQ, rfl⟩ := exists_eq_pointClass y'
  have h : ∀ f, ‖Q f‖ = ‖P f‖ := fun f => (hQ f).trans (hP f).symm
  obtain ⟨τ, hτ⟩ := CoeffsInBaseField.exists_algEquiv_coeff_zero_eq_of_norm_eq h (CoeffsInBaseField.isRkFinite_residueIntermediateField hn P)
  obtain ⟨g, h1, -⟩ := CoeffsInBaseField.exists_isometry_smul_toNearQuotient_eq h τ hτ
  exact ⟨g, Subtype.ext h1⟩

theorem exists_gradedTrivial_smul_eq_pointClass_coeff_mem [IsAlgClosed κ] (hn : Algebra.trdeg k K ≤ n) (y₀ : PointClass k κ v)
    (L : IntermediateField k₀ κ) :
    ∃ (ρ : isometries k (RealHahnSeriesField κ)) (P : K →ₐ[k] RealHahnSeriesField κ) (hP : P ∈ pointsOverValuation k κ v) (D : Set κ),
      (ρ : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) ∈ gradedTrivial k (RealHahnSeriesField κ) ∧ D.Finite ∧ ρ • y₀ = pointClass P hP ∧
      ∀ f γ, (P f).coeff γ ∈ range (algebraMap (matroidClosureField L D) κ) := by
  obtain ⟨Q, hQ, rfl⟩ := exists_eq_pointClass y₀
  obtain ⟨ρ, hρ, D, hD, h⟩ := CoeffsInBaseField.exists_gradedTrivial_coeff_mem_closure_finite hn Q
  refine ⟨⟨ρ, gradedTrivial_le_isometries hρ⟩, _, comp_mem_pointsOverValuation _ hQ, D, hρ, hD, rfl, fun f γ => ?_⟩
  rw [range_algebraMap_matroidClosureField, closure_eq_closure_union_range_algebraMap (K := k₀)]
  exact (algebraicMatroid k₀ κ).closure_subset_closure subset_union_right (h f γ)

theorem residueAutHom_conj_of_mem_gradedTrivial {ρ : isometries k (RealHahnSeriesField κ)} (hρ : (ρ : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) ∈ gradedTrivial k (RealHahnSeriesField κ))
    (g : isometries k (RealHahnSeriesField κ)) : hT.residueAutHom (ρ⁻¹ * g * ρ) = hT.residueAutHom g := by
  rw [map_mul, map_mul, map_inv, hT.residueAutHom_eq_one_of_mem_gradedTrivial hρ, inv_one, one_mul, mul_one]

omit hT in
theorem inv_mul_mul_smul_eq_iff {G Y : Type*} [Group G] [MulAction G Y] {ρ g : G} {y : Y} :
    (ρ⁻¹ * g * ρ) • y = y ↔ g • ρ • y = ρ • y := by
  rw [mul_smul, mul_smul, inv_smul_eq_iff]

theorem exists_isFlat_eRk_le_of_fixing_smul_eq [SupportInValueGroup k κ] [IsAlgClosed κ] (hn : Algebra.trdeg k K ≤ n) (hinf : ¬ (algebraicMatroid k₀ κ).IsRkFinite univ)
    (y₀ y : PointClass k κ v) (S : Set κ) (fS : (algebraicMatroid k₀ κ).IsRkFinite S)
    (hS : ∀ g : isometries k (RealHahnSeriesField κ), g • y₀ = y₀ → (∀ c ∈ S, hT.residueAutHom g c = c) → g • y = y) :
    ∃ S' : Set κ, (algebraicMatroid (hT.gradedEmbeddingResidueField (gradedClass y₀)) κ).IsFlat S' ∧ (algebraicMatroid (hT.gradedEmbeddingResidueField (gradedClass y₀)) κ).eRk S' ≤ n ∧
      ∀ g : isometries k (RealHahnSeriesField κ), g • y₀ = y₀ → (∀ c ∈ S', hT.residueAutHom g c = c) → g • y = y := by
  obtain ⟨ρ, P, hP, D, hρ, hD, e, hc⟩ := exists_gradedTrivial_smul_eq_pointClass_coeff_mem hn y₀ (hT.gradedEmbeddingResidueField (gradedClass y₀))
  refine exists_isFlat_eRk_le_stabilizing_of_lift hT.residueAutHom _ y₀ (fun h => hinf ((isRkFinite_intermediateField_iff (isRkFinite_gradedEmbeddingResidueField hn _)).1 h))
    (fun g hg => hT.residueAutHom_eq_self_of_smul_eq g _ (by rw [← gradedClass_smul, hg])) (fun τ => ?_)
    (Matroid.isRkFinite_of_finite _ hD) (fun y hy => ?_) y S
    ((isRkFinite_intermediateField_iff (isRkFinite_gradedEmbeddingResidueField hn _)).2 fS) hS
  · obtain ⟨g, h1, h2⟩ := exists_isometry_smul_eq_residueAutHom_eq y₀ (τ.restrictScalars k₀) fun c hc => τ.commutes ⟨c, hc⟩
    exact ⟨g, h1, fun c => by rw [h2]; rfl⟩
  obtain ⟨A, h1, h2, h3⟩ := stabilizedHasFlatSupportRankLeTrdeg k₀ k K (matroidClosureField (hT.gradedEmbeddingResidueField (gradedClass y₀)) D) κ hT n hn P hc (ρ • y).1
    fun g hg hf => congrArg Subtype.val ((inv_mul_mul_smul_eq_iff (y := y) (g := g) (ρ := ρ)).1 (hy (ρ⁻¹ * g * ρ) (inv_mul_mul_smul_eq_iff.2 (by
      rw [e]
      exact Subtype.ext (congrArg toNearQuotient (AlgHom.ext hf)))) fun c => by
        rw [residueAutHom_conj_of_mem_gradedTrivial hρ, hT.residueAutHom_eq_one_of_mem_gradedTrivial hg]; rfl))
  refine ⟨A, h1, h2, fun g hg hA => ?_⟩
  let σ : κ ≃ₐ[matroidClosureField (hT.gradedEmbeddingResidueField (gradedClass y₀)) D] κ := AlgEquiv.ofRingEquiv (f := (hT.residueAutHom g).toRingEquiv)
    fun x => hA _ (h1.closure ▸ BasePointStabilizer.algebraMap_mem_closure A x)
  have h4 : (ρ⁻¹ * hT.coeffAction σ * ρ) • y = y := inv_mul_mul_smul_eq_iff.2 (Subtype.ext (h3 σ hA))
  have h5 : (ρ⁻¹ * hT.coeffAction σ * ρ) • y₀ = y₀ := inv_mul_mul_smul_eq_iff.2 (by
    rw [e]
    exact Subtype.ext (congrArg toNearQuotient (hT.coeffAction_comp_eq_self P hc σ)))
  have h6 : hT.residueAutHom (ρ⁻¹ * hT.coeffAction σ * ρ) = hT.residueAutHom g := by
    rw [residueAutHom_conj_of_mem_gradedTrivial hρ]
    exact AlgEquiv.ext (hT.residueAutHom_coeffAction σ)
  have h7 := hy ((ρ⁻¹ * hT.coeffAction σ * ρ)⁻¹ * g) (by rw [mul_smul, hg, inv_smul_eq_iff, h5])
    fun c => by rw [map_mul, map_inv, h6, inv_mul_cancel]; rfl
  rwa [mul_smul, inv_smul_eq_iff, h4] at h7

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.CoeffsInBaseField
