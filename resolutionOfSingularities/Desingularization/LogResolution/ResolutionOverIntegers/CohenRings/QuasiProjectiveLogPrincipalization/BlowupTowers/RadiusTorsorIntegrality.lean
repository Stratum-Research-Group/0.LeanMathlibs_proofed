import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BoundaryIdealNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
universe u

namespace PullToExtensionStability
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution 
open Classical Polynomial

section
variable {k : Type u} [CommRing k] [HasBoundaryVarietyAxioms k]
variable {K K₂ : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] [Field K₂] [Algebra k K₂] [FaithfulSMul k K₂]
  [Algebra K K₂] [IsScalarTower k K K₂]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PullToExtensionStability.isIntegral_of_le_range {B : Subalgebra k K₂} (hB : B ≤ (IsScalarTower.toAlgHom k K K₂).range) {x : K₂}
    (hx : IsIntegral B x) : IsIntegral K x := by
  obtain ⟨P, hPm, hP⟩ := hx
  have hle : B.toSubring ≤ (algebraMap K K₂).range := by
    intro y hy
    obtain ⟨a, ha⟩ := hB hy
    exact ⟨a, by rw [← ha]; rfl⟩
  let e : K ≃+* (algebraMap K K₂).range :=
    RingEquiv.ofBijective (algebraMap K K₂).rangeRestrict
      ⟨fun a b h => (algebraMap K K₂).injective (congrArg Subtype.val h), (algebraMap K K₂).rangeRestrict_surjective⟩
  have he : ∀ y : (algebraMap K K₂).range, algebraMap K K₂ (e.symm y) = y := by
    intro y
    have h1 : e (e.symm y) = y := e.apply_symm_apply y
    exact congrArg Subtype.val h1
  let φ : B →+* K := e.symm.toRingHom.comp (Subring.inclusion hle)
  refine ⟨P.map φ, hPm.map φ, ?_⟩
  rw [eval₂_map]
  have hc : (algebraMap K K₂).comp φ = algebraMap B K₂ := by
    ext b
    exact he _
  rw [hc]
  exact hP

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PullToExtensionStability.isIntegral_of_mem_radiusTorsorOfIdeals_zero {j : ℕ} {G : TorusGrading k K j} {V' : PointSpace k K} {N D : IdealSheaf k K} {T : K₂} {R' : Subalgebra k K₂}
    (hR' : R' ∈ radiusTorsorOfIdeals G V' N D 0 T) {x : K₂} (hx : x ∈ R') : IsIntegral K x := by
  obtain ⟨A, m₁, m₂, -, q, -, rfl⟩ := hR'
  let Lk : Subalgebra k K₂ := ((algebraicClosure K K₂).toSubalgebra).restrictScalars k
  have hmemL : ∀ y : K₂, y ∈ Lk ↔ IsIntegral K y := fun y => Iff.rfl
  have hB : Algebra.adjoin k (((mapToExtensionField (K' := K₂) A : Subalgebra k K₂) : Set K₂) ∪
      {algebraMap K K₂ (m₂ / m₁) * T ^ 0, (algebraMap K K₂ (m₂ / m₁) * T ^ 0)⁻¹}) ≤
      (IsScalarTower.toAlgHom k K K₂).range := by
    refine Algebra.adjoin_le ?_
    rintro y (⟨a, -, rfl⟩ | rfl | rfl)
    · exact ⟨a, rfl⟩
    · exact ⟨m₂ / m₁, by rw [pow_zero, mul_one]; rfl⟩
    · exact ⟨(m₂ / m₁)⁻¹, by rw [pow_zero, mul_one, map_inv₀]; rfl⟩
  have hN : normalization (Algebra.adjoin k (((mapToExtensionField (K' := K₂) A : Subalgebra k K₂) : Set K₂) ∪
      {algebraMap K K₂ (m₂ / m₁) * T ^ 0, (algebraMap K K₂ (m₂ / m₁) * T ^ 0)⁻¹})) ≤ Lk := by
    refine Algebra.adjoin_le ?_
    intro y hy
    exact (hmemL y).2 (isIntegral_of_le_range hB hy)
  have hloc : localizationAt (radiusTorsorChart A m₁ m₂ 0 T) q ≤ Lk := by
    refine Algebra.adjoin_le ?_
    rintro y (hy | ⟨b, -, rfl⟩)
    · exact hN hy
    · have hb : (b : K₂) ∈ Lk := hN b.2
      exact (algebraicClosure K K₂).inv_mem hb
  exact (hmemL x).1 (hloc hx)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PullToExtensionStability.radius_pos_of_isRadiusTorsorVariable {j : ℕ} {F : EquivariantBoundaryVariety k K j} {F₂ : EquivariantBoundaryVariety k K₂ (j + 1)} {T : K₂} {r₀ : ℕ}
    (hRadiusTorsor : IsRadiusTorsorVariable F F₂ T r₀) : 0 < r₀ := by
  rcases Nat.eq_zero_or_pos r₀ with h0 | h
  · subst h0
    have htop : (⊤ : Subalgebra k K₂) ∈ F₂.X := (HasBoundaryVarietyAxioms.var (k := k)).top F₂.var
    rw [hRadiusTorsor.2.2.1] at htop
    exact absurd (isIntegral_of_mem_radiusTorsorOfIdeals_zero htop (Algebra.mem_top (x := T))).isAlgebraic hRadiusTorsor.1
  · exact h

end
end PullToExtensionStability
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
