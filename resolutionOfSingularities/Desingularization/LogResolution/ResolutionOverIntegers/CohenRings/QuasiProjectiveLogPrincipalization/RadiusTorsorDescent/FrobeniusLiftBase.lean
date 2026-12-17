import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ToricExtensionAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FiniteNormalizationOfAdicComplete
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FramePointsOverBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.LogBlowupTower
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.PullToExtensionAdmissibility
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.BaseRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TorsorCharts
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.GermBaseConditions
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.CubeTowerBoundaryIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.DominatingIdealsOnTower
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.BoundaryLocalToricForm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
universe u

theorem boundaryContainsParameters_frameOverBase {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
    [Algebra K K'] [IsScalarTower k K K'] (hBase : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) {mt : ℕ} {t : Fin mt → k}
    (F₀ : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K 0) (h₀ : BoundaryContainsParameters F₀ t) {l : ℕ} (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K') : BoundaryContainsParameters X'.F t := by
  intro R hR i
  rw [X'.piEq R hR]
  obtain ⟨-, R1, hR1, hd1⟩ := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.framePointsLieOverBase_of_chartAxioms k hBase K K' F₀ l X' R hR
  unfold pullToExtension spanIn
  apply Submodule.subset_span
  exact ⟨algebraMap k K (t i), ⟨R1, hR1, hd1, h₀ R1 hR1 i⟩, (IsScalarTower.algebraMap_apply k K K' (t i)).symm⟩

section
variable {k : Type u} [CommRing k] [IsLocalRing k] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : k →+* κ} {e m : ℕ} {s : Fin e → k} {t : Fin m → k} {φ : k →+* k}

theorem isDomain_of_frobeniusLiftBase (hB : FrobeniusLiftBase k p κ red s t φ) : IsDomain k := hB.isDomain
theorem isNoetherianRing_of_frobeniusLiftBase (hB : FrobeniusLiftBase k p κ red s t φ) : IsNoetherianRing k := hB.noeth
theorem charZero_of_frobeniusLiftBase (hB : FrobeniusLiftBase k p κ red s t φ) : CharZero k := hB.charZero
theorem fact_normalizationFinite_of_frobeniusLiftBase (hB : FrobeniusLiftBase k p κ red s t φ) : Fact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite k) :=
  ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizationFinite k hB (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ k red e m s t φ hB)⟩
end

namespace RadiusTorsorIntegrality
open Classical Polynomial

section
variable {k : Type u} [CommRing k] [IsDomain k] [IsNoetherianRing k]
variable {K K₂ : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] [Field K₂] [Algebra k K₂] [FaithfulSMul k K₂]
  [Algebra K K₂] [IsScalarTower k K K₂]

theorem isIntegral_of_isIntegral_subalgebra_le_range {B : Subalgebra k K₂} (hB : B ≤ (IsScalarTower.toAlgHom k K K₂).range) {x : K₂}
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

theorem isIntegral_of_mem_radiusTorsorOfIdeals_zero {j : ℕ} {G : TorusGrading k K j} {V' : PointSpace k K} {N D : IdealSheaf k K} {T : K₂} {R' : Subalgebra k K₂}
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
    exact (hmemL y).2 (isIntegral_of_isIntegral_subalgebra_le_range hB hy)
  have hloc : localizationAt (radiusTorsorChart A m₁ m₂ 0 T) q ≤ Lk := by
    refine Algebra.adjoin_le ?_
    rintro y (hy | ⟨b, -, rfl⟩)
    · exact hN hy
    · have hb : (b : K₂) ∈ Lk := hN b.2
      exact (algebraicClosure K K₂).inv_mem hb
  exact (hmemL x).1 (hloc hx)

theorem radius_pos_of_isRadiusTorsorVariable {j : ℕ} {F : EquivariantBoundaryVariety k K j} {F₂ : EquivariantBoundaryVariety k K₂ (j + 1)} {T : K₂} {r₀ : ℕ}
    (hRadiusTorsor : IsRadiusTorsorVariable F F₂ T r₀) : 0 < r₀ := by
  rcases Nat.eq_zero_or_pos r₀ with h0 | h
  · subst h0
    have htop : (⊤ : Subalgebra k K₂) ∈ F₂.X := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.varietyProperties k).top F₂.var
    rw [hRadiusTorsor.2.2.1] at htop
    exact absurd (isIntegral_of_mem_radiusTorsorOfIdeals_zero htop (Algebra.mem_top (x := T))).isAlgebraic hRadiusTorsor.1
  · exact h

end
end RadiusTorsorIntegrality

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.BoundaryLocalToricForm
