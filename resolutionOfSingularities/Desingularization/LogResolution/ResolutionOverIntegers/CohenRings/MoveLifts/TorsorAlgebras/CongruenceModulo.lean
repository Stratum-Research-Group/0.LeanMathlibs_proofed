import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.UnramifiedOverlap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltChartEtaleSeparable
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedPresentationCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedPresentationExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.UnramifiedRigidity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedTaylorPresentation
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.CommonLocalization

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isChart_localizationAway (A : Subalgebra k K) (h : A) (h0 : (h : K) ≠ 0) (hA : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart A) :
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse A (h : K)) := by
  classical
  have hle : A ≤ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse A (h : K) := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousOutside.le_adjoinInverse A _
  have hinv : (h : K)⁻¹ ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse A (h : K) := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousOutside.inv_mem_adjoinInverse A _
  have frac : ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b := hA.2.1
  refine ⟨?_, fun x => ?_, fun x hx => ?_⟩
  · obtain ⟨s, hs⟩ := hA.1
    refine ⟨insert (h : K)⁻¹ s, le_antisymm ?_ ?_⟩
    · rw [Algebra.adjoin_le_iff, Finset.coe_insert]
      rintro x (rfl | hx)
      · exact hinv
      · exact hle (hs ▸ Algebra.subset_adjoin hx)
    · refine Algebra.adjoin_le ?_
      rintro x (hx | hx)
      · have : x ∈ Algebra.adjoin k (s : Set K) := by rw [hs]; exact hx
        exact Algebra.adjoin_mono (by rw [Finset.coe_insert]; exact Set.subset_insert _ _) this
      · rw [Set.mem_singleton_iff] at hx; subst hx
        exact Algebra.subset_adjoin (by rw [Finset.coe_insert]; exact Set.mem_insert _ _)
  · obtain ⟨a, ha, b, hb, hb0, rfl⟩ := frac x
    exact ⟨a, hle ha, b, hle hb, hb0, rfl⟩
  · let _ : Algebra A (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse A (h : K)) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
    have hL : IsLocalization.Away h (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse A (h : K)) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LocalizedDoubleChart.isLocalization_away h0 rfl
    haveI : IsFractionRing A K := IsFractionRing.of_field A K (fun z => by
      obtain ⟨a, ha, b, hb, -, rfl⟩ := frac z
      exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩)
    haveI : IsIntegrallyClosed A := (isIntegrallyClosed_iff K).2 (fun {x} hx => ⟨⟨x, hA.2.2 x hx⟩, rfl⟩)
    have hM : Submonoid.powers h ≤ nonZeroDivisors A :=
      powers_le_nonZeroDivisors_of_noZeroDivisors (fun h' => h0 (by rw [h']; rfl))
    have hIC := isIntegrallyClosed_of_isLocalization (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse A (h : K)) (Submonoid.powers h) hM
    haveI : IsFractionRing (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse A (h : K)) K := IsFractionRing.of_field _ K (fun z => by
      obtain ⟨a, ha, b, hb, -, rfl⟩ := frac z
      exact ⟨⟨a, hle ha⟩, ⟨b, hle hb⟩, rfl⟩)
    obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff K).1 hIC hx
    rw [← hy]; exact y.2
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem congrMod_add {σ : Type} (R : Subalgebra k K) (T : K) {F G : MvPowerSeries σ K} {f g : K}
    (hF : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.CoeffsCongrMod R T F f) (hG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.CoeffsCongrMod R T G g) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.CoeffsCongrMod R T (F + G) (f + g) := by
  intro d
  have e : F + G - MvPowerSeries.C (f + g) = (F - MvPowerSeries.C f) + (G - MvPowerSeries.C g) := by
    rw [map_add]; ring
  rw [e, map_add]
  exact Submodule.add_mem _ (hF d) (hG d)

theorem congrMod_mul {σ : Type} (R : Subalgebra k K) (T : K) {F G : MvPowerSeries σ K} {f g : K}
    (hGCoeffMem : ∀ d, coeff d G ∈ R) (hf : f ∈ R) (hF : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.CoeffsCongrMod R T F f) (hG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.CoeffsCongrMod R T G g) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.CoeffsCongrMod R T (F * G) (f * g) := by
  classical
  intro d
  have e : F * G - MvPowerSeries.C (f * g) =
      (F - MvPowerSeries.C f) * G + MvPowerSeries.C f * (G - MvPowerSeries.C g) := by
    rw [map_mul]; ring
  rw [e, map_add, coeff_mul, coeff_C_mul]
  refine Submodule.add_mem _ (Submodule.sum_mem _ (fun x _ => ?_)) ?_
  · have := Submodule.smul_mem (Submodule.span R {T}) (⟨_, hGCoeffMem x.2⟩ : R) (hF x.1)
    rw [Subalgebra.smul_def] at this
    change _ ∈ Submodule.span R {T}
    rw [mul_comm]; exact this
  · have := Submodule.smul_mem (Submodule.span R {T}) (⟨f, hf⟩ : R) (hG d)
    rw [Subalgebra.smul_def] at this
    exact this

theorem congrMod_of_formallyUnramified (A : Subalgebra k K) (T : A) (p : LocalPresentation k K) (hp : ∀ f ∈ A, HasCoeffsIn (A : Set K) (p.τ f))
    (P' E' : Type u) [CommRing P'] [CommRing E'] (φ : P' →+* E') (hφ : φ.FormallyUnramified)
    (σ : E' →+* A ⧸ Ideal.span {T}) (hT : p.τ (T : K) = MvPowerSeries.C (T : K))
    (hP : ∀ x : P', ∃ a : A, Ideal.Quotient.mk _ a = σ (φ x) ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.CoeffsCongrMod A T (p.τ a) a) :
    ∀ a : A, Ideal.Quotient.mk _ a ∈ σ.range → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.CoeffsCongrMod A T (p.τ a) a := by
  letI := φ.toAlgebra
  haveI : Algebra.FormallyUnramified P' E' := hφ
  exact unramifiedRigidityModT k K A T p hp P' E' σ hT hP
end

section
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight adjoinInverse)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {FV : EquivariantBoundaryVariety Λ KV j}
  {TD : TiltProductData Vp Λ kb red KV t j FV} {ek : IsSurjectiveReductionWithKernel p red t}

theorem formallyUnramified_localization_comp (C : TiltChart TD ek) (M : Submonoid (TorsorAlgebra p C.zc.C C.P.J C.P.numUnmatched)) :
    ((algebraMap (TorsorAlgebra p C.zc.C C.P.J C.P.numUnmatched) (Localization M)).comp (polynomialToTorsorAlgebra p kb C.zc.C C.P.J C.P.componentLabel)).FormallyUnramified := by
  refine RingHom.FormallyUnramified.comp (torsorAlgebraFormallyUnramified kb C.zc.n C.zc.S C.zc.C C.P.J TD.r C.P.numUnmatched C.P.componentLabel C.P.hJ) ?_
  rw [RingHom.formallyUnramified_algebraMap]
  exact Algebra.FormallyUnramified.of_isLocalization M

theorem etale_and_separable_coords_cast [CharP kb p] (CD : TiltChart TD ek) (n0 e0 : ℕ) (hn : CD.zc.n = n0) (he : CD.P.e = e0) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedCoordsIsPBasisOfChart CD.D.Rb (⟨n0, e0, TD.tiltCoord, fun i => CD.radiusCoord (Fin.cast hn.symm i), fun k => CD.unitCoord (Fin.cast he.symm k)⟩ :
      MixedCoordinates TD.Kb TD.r) ∧
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedCoordsIsPBasis kb (⟨n0, e0, TD.tiltCoord, fun i => CD.radiusCoord (Fin.cast hn.symm i), fun k => CD.unitCoord (Fin.cast he.symm k)⟩ :
      MixedCoordinates TD.Kb TD.r) := by
  subst hn; subst he
  have hX : TD.tiltCoord = CD.tiltCoord := funext fun a => ((tiltChartCoordinatesCompatible Vp Λ kb red t FV TD ek CD).1 a).symm
  rw [hX]
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.tiltChartEtaleSeparable Vp Λ kb red t FV TD ek CD
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.CommonLocalization
