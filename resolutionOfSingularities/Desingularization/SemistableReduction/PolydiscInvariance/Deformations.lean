import Desingularization.SemistableReduction.PolydiscInvariance.TorusInvariantImageField
open scoped NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.ScaledDeformation
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions
universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

variable {η : Desingularization.LogRegularModels.SeminormPoint k K}

theorem isUnitIn_of_toFun_eq_one {R : Subalgebra k K} (hc : η.HasCenter R) {f : K} (hf : f ∈ R) (h1 : η.v f = 1) : Desingularization.LogRegularModels.IsUnitIn R f := by
  by_contra h
  have hlt := ((hc.2 f hf).2).2 h
  rw [h1] at hlt
  exact lt_irrefl _ hlt

section
variable {K' : Type u} [Field K'] [Algebra k K'] {s : ℕ}

theorem hasCenter_comap {η' : Desingularization.LogRegularModels.SeminormPoint k K'} {i : K →ₐ[k] K'} (hr : Cubes.IsRestriction i η' η) {R' : Subalgebra k K'}
    (hc : η'.HasCenter R') : η.HasCenter (R'.comap i) := by
  have hU : ∀ f, Desingularization.LogRegularModels.IsUnitIn (R'.comap i) f ↔ Desingularization.LogRegularModels.IsUnitIn R' (i f) := by
    intro f
    simp only [Desingularization.LogRegularModels.IsUnitIn, Subalgebra.mem_comap, map_inv₀, ne_eq, map_eq_zero_iff i i.injective]
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩
  · rw [hr.1]
    exact hc.1 hf
  · rw [hU, hr.2]
    exact hc.2 (i f) hf

theorem algHom_apply_eq_self {i : K →ₐ[k] K'} {v : Fin s → K'} (hV : IsPureTranscendentalExtension i v) (φ : K' →ₐ[k] K')
    (h1 : ∀ f, φ (i f) = i f) (h2 : ∀ b, φ (v b) = v b) (x : K') : φ x = x := by
  let S : Subalgebra k K' := AlgHom.equalizer φ (AlgHom.id k K')
  let F : IntermediateField k K' := S.toIntermediateField fun y hy => by
    change φ y⁻¹ = y⁻¹
    rw [map_inv₀]
    exact congrArg _ hy
  have hle : IntermediateField.adjoin k (Set.range i ∪ Set.range v) ≤ F := by
    rw [IntermediateField.adjoin_le_iff]
    rintro y (⟨f, rfl⟩ | ⟨b, rfl⟩)
    · exact h1 f
    · exact h2 b
  rw [hV.2] at hle
  exact hle (IntermediateField.mem_top (x := x))

theorem map_adjoin_image_union_range {Ω : Type u} [Field Ω] [Algebra k Ω] {i : K →ₐ[k] K'} {v : Fin s → K'}
    (P : K →ₐ[k] Ω) (P' : K' →ₐ[k] Ω) (u : Fin s → Ω) (hPi : ∀ f, P' (i f) = P f) (hPv : ∀ b, P' (v b) = u b)
    (A : Subalgebra k K) :
    (Algebra.adjoin k (i '' (A : Set K) ∪ Set.range v)).map P' = A.map P ⊔ Algebra.adjoin k (Set.range u) := by
  have hA : A.map P = Algebra.adjoin k (P '' (A : Set K)) := by
    rw [← AlgHom.map_adjoin, Algebra.adjoin_eq]
  rw [AlgHom.map_adjoin, hA, ← Algebra.adjoin_union, Set.image_union, Set.image_image]
  congr 2
  · exact Set.image_congr fun f _ => hPi f
  · ext z
    simp [hPv]

theorem exists_pow_mul_mem_adjoin {i : K →ₐ[k] K'} {v : Fin s → K'} {A S : Subalgebra k K} {b : K} (hb : b ∈ S)
    (hbA : ∀ f ∈ A, ∃ m : ℕ, b ^ m * f ∈ S) :
    ∀ f ∈ Algebra.adjoin k (i '' (A : Set K) ∪ Set.range v), ∃ m : ℕ,
      (i b) ^ m * f ∈ Algebra.adjoin k (i '' (S : Set K) ∪ Set.range v) := by
  set S' := Algebra.adjoin k (i '' (S : Set K) ∪ Set.range v)
  have hb' : i b ∈ S' := Algebra.subset_adjoin (Or.inl ⟨b, hb, rfl⟩)
  have hle : Algebra.adjoin k (i '' (A : Set K) ∪ Set.range v) ≤ TorusInvariantFamilies.powerDenominators S' (i b) hb' := by
    refine Algebra.adjoin_le ?_
    rintro y (⟨f, hf, rfl⟩ | ⟨c, rfl⟩)
    · obtain ⟨m, hm⟩ := hbA f hf
      exact ⟨m, by rw [← map_pow, ← map_mul]; exact Algebra.subset_adjoin (Or.inl ⟨_, hm, rfl⟩)⟩
    · exact ⟨0, by rw [pow_zero, one_mul]; exact Algebra.subset_adjoin (Or.inr ⟨c, rfl⟩)⟩
  exact fun f hf => hle hf

theorem isDeformation_of_ext {σ : Type} {i : K →ₐ[k] K'} {v : Fin s → K'} (hV : IsPureTranscendentalExtension i v) {α : K → MvPowerSeries σ K}
    (hα : BallFamilies.IsDeformation α) (α' : BallFamilies.SeriesAlgHom k K' σ) (hE : ExtendsFixing i v α α') : BallFamilies.IsDeformation α' := by
  let φ : K' →ₐ[k] K' :=
    { (MvPowerSeries.constantCoeff).comp (α' : K' →+* MvPowerSeries σ K') with
      commutes' := fun r => by
        simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
          MonoidHom.coe_coe, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, AlgHom.commutes]
        rw [MvPowerSeries.algebraMap_apply, constantCoeff_C] }
  intro f
  refine algHom_apply_eq_self hV φ (fun g => ?_) (fun b => ?_) f
  · change constantCoeff (α' (i g)) = i g
    rw [← coeff_zero_eq_constantCoeff_apply, hE.1, coeff_zero_eq_constantCoeff_apply, hα]
  · change constantCoeff (α' (v b)) = v b
    rw [hE.2, constantCoeff_C]

end

end Desingularization.SemistableReduction.CubeTranslations.ScaledDeformation
