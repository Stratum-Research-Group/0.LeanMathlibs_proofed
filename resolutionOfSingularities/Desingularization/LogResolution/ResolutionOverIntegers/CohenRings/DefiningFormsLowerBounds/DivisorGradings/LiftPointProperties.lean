import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.IdealNormOfLifts
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImageLocalRing
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PreimageSubalgebra
universe u

section
variable {Λ : Type u} [CommRing Λ] [IsDomain Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [CharZero Λ] {p e m : ℕ} {t : Fin m → Λ}
variable {S : EmbeddedPointData.{u} Λ p e t} {XT : BlowupTorsorTower S} {j : ℕ} {H : BundledBoundaryVariety.{u} Λ p t j}
variable {ym : EquivariantMapToProductAffineSpace S H} {xm : TowerGenericPoint XT H} {w₀ : LocalSeminorm Λ S.K} {w' : LocalSeminorm Λ (XT.KT j)} {wH : LocalSeminorm Λ H.K}

theorem exists_chart_ratio_mem_center (hag : AgreeOnGenericPoint ym xm) (hw' : w' ∈ XT.lifts j w₀) (hov : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.PointOverResidue xm.η xm.ρ wH w')
    (b : Fin (S.N + 1)) (hb : IsCentredInChart S w₀ b) :
    ∀ x ∈ H.F.X, wH.IsCentredAt x → ∀ i, ∃ y : ym.η, (y : S.KY) = S.s i / S.s b ∧ ym.ρ y ∈ x := by
  obtain ⟨R, hRX, c₀, hsb⟩ := hb
  intro x hxX cx i
  obtain ⟨RY0, hY0, hle0, hR⟩ := (S.e.pts _).1 hRX
  obtain ⟨RY, hY, hle, hm⟩ := ym.dom x hxX
  have e := imageCenter_eq_of_mem_lifts hag hw' hov cx hY hle hm c₀ hY0 hle0 hR
  subst e
  have hs0 := S.isOpenInProjectiveSpace.1
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 (S.isOpenInProjectiveSpace.2.1.1 hY)
  have hsa : ∀ i, S.s i / S.s a ∈ RY := fun i =>
    NormalAffineChart.le_of_mem_spec ha (Algebra.subset_adjoin ⟨i, rfl⟩)
  obtain ⟨yab, hyab, hyabR⟩ := hsb a
  let u' : S.e.η := ⟨S.s b / S.s a, hle0 (hsa b)⟩
  have hu'R : S.e.ρ u' ∈ R := by rw [hR]; exact Subalgebra.mem_map.2 ⟨u', hsa b, rfl⟩
  have h1 : S.e.ρ u' * S.e.ρ yab = 1 := by
    rw [← map_mul, ← map_one S.e.ρ]; congr 1
    apply Subtype.ext
    show S.s b / S.s a * (yab : S.KY) = 1
    rw [hyab]; field_simp [hs0 a, hs0 b]
  have hv1 : w₀.v (S.e.ρ u') = 1 := by
    have := w₀.mul _ (c₀.1 hu'R) _ (c₀.1 hyabR)
    rw [h1, w₀.one] at this
    have a1 := (c₀.2 _ hu'R).1
    have a2 := (c₀.2 _ hyabR).1
    nlinarith [w₀.nonneg (S.e.ρ u'), w₀.nonneg (S.e.ρ yab)]
  let ub : ym.η := ⟨S.s b / S.s a, hle (hsa b)⟩
  have hubx := (hm ub (hsa b)).1
  have hvub : wH.v (ym.ρ ub) = 1 := by rw [toFun_eq_of_mem_lifts hag hw' hov u' ub rfl (cx.1 hubx), hv1]
  have hU : IsUnitIn x (ym.ρ ub) := by
    by_contra hn
    have := ((cx.2 _ hubx).2).2 hn
    rw [hvub] at this; exact lt_irrefl _ this
  have hUη := isUnitIn_of_ne_zero ym.ker hU.2.1
  let ui : ym.η := ⟨S.s i / S.s a, hle (hsa i)⟩
  refine ⟨ui * ⟨(ub : S.KY)⁻¹, hUη.2.2⟩, ?_, ?_⟩
  · show S.s i / S.s a * (S.s b / S.s a)⁻¹ = S.s i / S.s b
    field_simp [hs0 a, hs0 b]
  · rw [map_mul, map_inv_of_isUnitIn hUη]
    exact mul_mem (hm ui (hsa i)).1 hU.2.2

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImageLocalRing

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImageLocalRing
universe u

theorem liftPointProperties (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) : LiftPointProperties Λ p κ red s t φ := by
  intro hB S c fd XT j H ym xm C hst w₀ hw₀C w' hw' wH hwH hov
  haveI : IsDomain Λ := hB.isDomain
  haveI : IsNoetherianRing Λ := hB.isNoetherianRing_of_frobeniusLiftBase
  haveI : CharZero Λ := hB.charZero
  obtain ⟨hN, -, -, -, -, -, -, hag, -, hlift⟩ := hst
  have hwL : w₀ ∈ S.F.normSphere := hN.1 hw₀C
  obtain ⟨wH2, hwH2, hov2, hc2⟩ := hlift w₀ hw₀C w' hw'
  have e := eq_of_over_of_over xm (point_mem_level_of_mem_lifts XT j hw') hwH hwH2 hov hov2
  subst e
  exact ⟨idealNorm_eq_of_mem_lifts hag hw' hov hc2 hwL, one_mem_boundaryIdeal_of_mem_lifts hag hw' hov hwH hwL.1.1 hwL.1.2.1, hc2,
    fun y z hz hm => toFun_eq_of_mem_lifts hag hw' hov y z hz hm, fun b hb => exists_chart_ratio_mem_center hag hw' hov b hb⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
