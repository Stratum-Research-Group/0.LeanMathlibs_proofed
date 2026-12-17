import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.AttachedSystemOfNiceBasePoints
import Desingularization.HahnEmbedding.LeadingTermGraph
import Desingularization.HahnEmbedding.HahnSeriesAlgClosed
import Desingularization.HahnEmbedding.HahnSeriesSphericallyComplete
open Set

universe u u' v w

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.GradedTrivialAutomorphisms
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.AlgebraicClosureMatroid

section
variable {k g K κ : Type*} [Field k] [Field g] [Field K] [Field κ] [Algebra k g] [Algebra g K]
  [Algebra k K] [IsScalarTower k g K] [Algebra k κ] {ι₀ : g →ₐ[k] κ}

theorem norm_eq_one_of_le_one_of_coeff_zero_ne_zero {x : Desingularization.AbsorbingWords.RealHahnSeries κ} (h1 : ‖x‖ ≤ 1) (h0 : x.coeff 0 ≠ 0) : ‖x‖ = 1 :=
  le_antisymm h1 (not_lt.1 fun h => h0 ((Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_eq_zero_iff_norm_lt_one h1).2 h))

theorem exists_grTrivialAut_map_eq_C [IsAlgClosed κ] (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hg : HasResidueMap ι₀ Q) :
    ∃ ρ ∈ Desingularization.AbsorbingWords.grTrivialAut k (Desingularization.AbsorbingWords.RealHahnSeries κ), ∀ c : g, ρ (Q (algebraMap g K c)) = Desingularization.AbsorbingWords.RealHahnSeries.C (ι₀ c) := by
  haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  let φ : g →+* Desingularization.AbsorbingWords.RealHahnSeries κ := (Q : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ).comp (algebraMap g K)
  let e : g ≃+* φ.fieldRange := RingEquiv.ofBijective φ.rangeRestrictField
    ⟨fun a b h => φ.injective (congrArg Subtype.val h), fun x => by
      obtain ⟨c, hc⟩ := RingHom.mem_fieldRange.1 x.2
      exact ⟨c, Subtype.ext hc⟩⟩
  have he : ∀ c, ((e c : φ.fieldRange) : Desingularization.AbsorbingWords.RealHahnSeries κ) = φ c := fun _ => rfl
  let σ : φ.fieldRange →+* Desingularization.AbsorbingWords.RealHahnSeries κ := (Desingularization.AbsorbingWords.RealHahnSeries.C.comp (ι₀ : g →+* κ)).comp (e.symm : φ.fieldRange →+* g)
  have hσe : ∀ c, σ (e c) = Desingularization.AbsorbingWords.RealHahnSeries.C (ι₀ c) := fun c => by
    change Desingularization.AbsorbingWords.RealHahnSeries.C (ι₀ (e.symm (e c))) = _
    rw [e.symm_apply_apply]
  have hσ : ∀ x : φ.fieldRange, x ≠ 0 → ‖σ x - x‖ < ‖(x : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ := by
    intro x hx
    obtain ⟨c, rfl⟩ := e.surjective x
    have hc : c ≠ 0 := by rintro rfl; exact hx (map_zero e)
    rw [hσe, he]
    have h0 : (φ c).coeff 0 ≠ 0 := by
      change (Q (algebraMap g K c)).coeff 0 ≠ 0
      rw [(hg c).2]; exact (map_ne_zero ι₀).2 hc
    have hn : ‖φ c‖ = 1 := norm_eq_one_of_le_one_of_coeff_zero_ne_zero (hg c).1 h0
    rw [hn, norm_sub_rev]
    exact Desingularization.AbsorbingWords.GaussPointIsometries.norm_sub_lt_one_of_coeff_zero_eq (hg c).1 (Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _) (by rw [Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_zero]; exact (hg c).2)
  obtain ⟨ρ, hρ, hext⟩ := Desingularization.AbsorbingWords.smallEmbeddingExtendsToRingEquiv (Desingularization.AbsorbingWords.RealHahnSeries κ) (Desingularization.AbsorbingWords.hahnSeriesSphericallyComplete κ) φ.fieldRange σ hσ
  have hφ : ∀ c, ρ (φ c) = Desingularization.AbsorbingWords.RealHahnSeries.C (ι₀ c) := fun c => by rw [← he, hext, hσe]
  let ρk : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ := AlgEquiv.ofRingEquiv (f := ρ) fun a => by
    have : algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) a = φ (algebraMap k g a) := by
      change _ = Q (algebraMap g K (algebraMap k g a))
      rw [← IsScalarTower.algebraMap_apply k g K a, AlgHom.commutes]
    conv_lhs => rw [this]
    rw [hφ, AlgHom.commutes, ← Desingularization.AbsorbingWords.RealHahnSeries.algebraMap_eq_C]
  exact ⟨ρk, fun x hx => hρ x hx, fun c => hφ c⟩

theorem trdeg_finite_of_essFiniteType {R A : Type*} [Field R] [Field A] [Algebra R A] [Algebra.EssFiniteType R A] :
    Algebra.trdeg R A < Cardinal.aleph0 := by
  have : Algebra.IsAlgebraic (Algebra.EssFiniteType.subalgebra R A) A :=
    IsLocalization.isAlgebraic A (Algebra.EssFiniteType.submonoid R A)
  have := Algebra.IsAlgebraic.trdeg_le_cardinalMk (R := R) (A := A)
    (s := (Algebra.EssFiniteType.finset R A : Set A))
  exact lt_of_le_of_lt (by simpa using this) Cardinal.natCast_lt_aleph0

theorem exists_ringEquiv_coeff_mem_closure_of_map_eq_C {k₁ : Type*} [Field k₁] [Algebra k₁ K] [Algebra k₁ κ] [IsAlgClosed κ]
    [Algebra.EssFiniteType k₁ K] (P : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) (hP : ∀ c : k₁, P (algebraMap k₁ K c) = Desingularization.AbsorbingWords.RealHahnSeries.C (algebraMap k₁ κ c)) :
    ∃ ρ : Desingularization.AbsorbingWords.RealHahnSeries κ ≃+* Desingularization.AbsorbingWords.RealHahnSeries κ, (∀ x, x ≠ 0 → ‖ρ x - x‖ < ‖x‖) ∧ (∀ c : k₁, ρ (Desingularization.AbsorbingWords.RealHahnSeries.C (algebraMap k₁ κ c)) = Desingularization.AbsorbingWords.RealHahnSeries.C (algebraMap k₁ κ c)) ∧
      ∃ D : Set κ, D.Finite ∧ ∀ f γ, (ρ (P f)).coeff γ ∈ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k₁ κ).closure D := by
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 (trdeg_finite_of_essFiniteType (R := k₁) (A := K))
  let P₁ : K →ₐ[k₁] Desingularization.AbsorbingWords.RealHahnSeries κ := { P with commutes' := fun c => (hP c).trans (Desingularization.AbsorbingWords.RealHahnSeries.algebraMap_eq_C c).symm }
  obtain ⟨ρ, hρ, D, hD, h⟩ := Desingularization.AbsorbingWords.GaussPointIsometries.exists_grTrivialAut_coeff_mem_closure_finite (le_of_eq hn) P₁
  exact ⟨ρ.toRingEquiv, hρ, fun c => by rw [← Desingularization.AbsorbingWords.RealHahnSeries.algebraMap_eq_C]; exact ρ.commutes c, D, hD, h⟩

theorem exists_grTrivialAut_coeff_mem_closure_of_map_eq_C [IsAlgClosed κ] [Algebra.EssFiniteType g K] (P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ)
    (hP : ∀ c : g, P (algebraMap g K c) = Desingularization.AbsorbingWords.RealHahnSeries.C (ι₀ c)) :
    ∃ ρ ∈ Desingularization.AbsorbingWords.grTrivialAut k (Desingularization.AbsorbingWords.RealHahnSeries κ), ∃ D : Set κ, D.Finite ∧
      ∀ f γ, (ρ (P f)).coeff γ ∈ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid ι₀.fieldRange κ).closure D := by
  let e : g ≃ₐ[k] ι₀.fieldRange := AlgEquiv.ofInjectiveField ι₀
  letI : Algebra ι₀.fieldRange g := (e.symm : ι₀.fieldRange →+* g).toAlgebra
  letI : Algebra ι₀.fieldRange K := ((algebraMap g K).comp (algebraMap ι₀.fieldRange g)).toAlgebra
  have : IsScalarTower ι₀.fieldRange g K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FiniteType ι₀.fieldRange g :=
    Algebra.FiniteType.of_surjective (Algebra.ofId ι₀.fieldRange g) fun c => ⟨e c, e.symm_apply_apply c⟩
  have : Algebra.EssFiniteType ι₀.fieldRange K := Algebra.EssFiniteType.comp ι₀.fieldRange g K
  obtain ⟨ρ, hρ, hfix, D, hD, h⟩ := exists_ringEquiv_coeff_mem_closure_of_map_eq_C (k₁ := ι₀.fieldRange) (P : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) fun c => by
    change P (algebraMap g K (e.symm c)) = _
    rw [hP]
    congr 1
    change ((e (e.symm c) : ι₀.fieldRange) : κ) = (c : κ)
    rw [e.apply_symm_apply]
  let ρk : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ := AlgEquiv.ofRingEquiv (f := ρ) fun a => by
    have := hfix (algebraMap k ι₀.fieldRange a)
    rw [← IsScalarTower.algebraMap_apply] at this
    rw [Desingularization.AbsorbingWords.RealHahnSeries.algebraMap_eq_C]
    exact this
  exact ⟨ρk, fun x hx => hρ x hx, D, hD, fun f γ => h f γ⟩

end

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.GradedTrivialAutomorphisms

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.GradedTrivialAutomorphisms Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ResidueIntermediateField

theorem niceBasePointsOfFiniteFibers : NiceBasePointsOfCountableNearbyFibers.{u, u', v, w} := by
  intro k g K κ _ _ _ _ _ _ _ _ _ _ _ p _ _ ι₀ _ v _ n t _ Q _ hg
  obtain ⟨ρ₁, h1, hc⟩ := exists_grTrivialAut_map_eq_C Q hg
  obtain ⟨ρ₂, h2, D, hD, h⟩ := exists_grTrivialAut_coeff_mem_closure_of_map_eq_C ((ρ₁ : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp Q) hc
  exact ⟨ρ₂ * ρ₁, mul_mem h2 h1, D, hD, fun f γ => h f γ⟩

universe x y

theorem existsAttachedSystem : ExistsAttachedSystem.{u, u', v, w, x, y} := existsAttachedSystem_of_niceBasePoints niceBasePointsOfFiniteFibers

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses
