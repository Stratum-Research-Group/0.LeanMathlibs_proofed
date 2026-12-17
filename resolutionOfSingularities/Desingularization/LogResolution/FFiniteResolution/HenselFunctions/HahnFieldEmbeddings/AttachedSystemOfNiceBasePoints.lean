import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.ConnectedNilpotentSystem
open Set

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.AlgebraicClosureMatroid Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ResidueIntermediateField
universe u u' v w x y

def NiceBasePointsOfCountableNearbyFibers : Prop :=
  ∀ (k : Type u) (g : Type u') (K : Type w) (κ : Type v) [Field k] [Field g] [Field K] [Field κ]
    [Algebra k g] [Algebra g K] [Algebra k K] [IsScalarTower k g K] [Algebra k κ] [IsAlgClosed κ]
    [Algebra.EssFiniteType g K] (p : ℕ) [Fact p.Prime] [CharP k p] (ι₀ : g →ₐ[k] κ),
    Cardinal.lift.{v} (max (Cardinal.mk K) Cardinal.aleph0) < Cardinal.lift.{w} (Cardinal.mk κ) →
    ∀ (v : AbsoluteValue K ℝ), (∀ c : g, v (algebraMap g K c) ≤ 1) →
    ∀ (n : ℕ) (t : Fin n → K), (∀ Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ, Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v → Desingularization.LogResolution.ThickLocalUniformization.HasCountableNearbyFiber t Q) →
    NiceBasePoints ι₀ v

theorem existsAttachedSystem_of_niceBasePoints (hN : NiceBasePointsOfCountableNearbyFibers.{u, u', v, w}) : ExistsAttachedSystem.{u, u', v, w, x, y} := by
  intro k g K κ _ _ _ _ _ _ _ _ _ _ _ p _ _ ι₀ hcard v hv n t hfib I N E _ _ _ T hlink
  have h1 : Cardinal.aleph0 < Cardinal.lift.{w} (Cardinal.mk κ) :=
    lt_of_le_of_lt (by rw [Cardinal.lift_max, Cardinal.lift_aleph0]; exact le_max_right _ _) hcard
  have hκ : Cardinal.aleph0 < Cardinal.mk κ := Cardinal.aleph0_lt_lift.1 h1
  have e1 : Cardinal.lift.{w} (Cardinal.mk ι₀.fieldRange) ≤ Cardinal.lift.{v} (Cardinal.mk K) :=
    Cardinal.lift_mk_le'.2 ⟨⟨fun c => algebraMap g K ((AlgEquiv.ofInjectiveField ι₀).symm c),
      fun a b hab => (AlgEquiv.ofInjectiveField ι₀).symm.injective ((algebraMap g K).injective hab)⟩⟩
  have e2 : Cardinal.lift.{v} (Cardinal.mk K) ≤ Cardinal.lift.{v} (max (Cardinal.mk K) Cardinal.aleph0) :=
    Cardinal.lift_le.2 (le_max_left _ _)
  have hk₁ : Cardinal.mk ι₀.fieldRange < Cardinal.mk κ := Cardinal.lift_lt.1 ((e1.trans e2).trans_lt hcard)
  have hinf := not_isRkFinite_univ_of_card_lt hκ hk₁
  have hNl : NiceBasePoints ι₀ v := hN k g K κ p ι₀ hcard v hv n t hfib
  refine ⟨attachedSystem T hlink hNl hinf hfib, fun Q hQ _ => residueClass_mkPointClassOver Q hQ,
    fun Q hQ _ => congrArg SetLike.coe (residueFieldOfClass_residueClass_mkPointClassOver Q hQ), fun _ => Iff.rfl,
    fun σ z hz => Desingularization.AbsorbingWords.GaussPointIsometries.residueAut_coeff_zero (σ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) hz, fun i b Q hQ h a' ha hl => ?_,
    attachedSystem_connectedNilpotent p T hlink hNl hinf hfib⟩
  have h' : AlgebraicIndependent (residueFieldOfClass (residueClass (Desingularization.AbsorbingWords.mkPointClassOver Q hQ))) fun j => (a' j).coeff 0 :=
    algebraicIndependent_residueFieldOfClass_of_field (y := pointClass v Q hQ h) hl
  rw [residueFieldOfClass_residueClass_mkPointClassOver] at h'
  obtain ⟨Q', h1⟩ := Desingularization.AbsorbingWords.GaussPointIsometries.exists_isTransformedEmbedding (T i) b hQ (Desingularization.AbsorbingWords.GaussPointIsometries.isGaussPoint_of_algebraicIndependent ha h')
  exact ⟨Q', Desingularization.AbsorbingWords.GaussPointIsometries.mem_pointsOver_of_isTransformedEmbedding h1, hasResidueMap_of_isTransformedEmbedding (hlink i) h1 h, h1,
    move_eq_of_movesToClass (l := (i, b)) ⟨a', Q, Q', h1, fun _ => rfl, rfl, rfl⟩⟩

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses
