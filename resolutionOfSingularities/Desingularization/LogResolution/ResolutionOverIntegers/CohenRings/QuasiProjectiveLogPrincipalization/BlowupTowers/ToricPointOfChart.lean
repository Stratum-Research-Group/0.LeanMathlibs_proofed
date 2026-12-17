import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BoundaryMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.NormalizationSpecMembership
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.BoundaryVarietyAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.ToroidalChartLocalToricForm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.SubalgebraToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalAffineCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AwayChartCovers
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialUnit
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.ToricChartLocalToricForm
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.LocalToricForm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ToricExtensionAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.LocalToricForm end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.LocalToricForm
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.ToricChartBaseChange end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.ToricChartBaseChange
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogLattice end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogLattice
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogLattice end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogLattice

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm  Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions  Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogLattice Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogLattice
universe u

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.radiusTorsorPointIsToric_of_radiusTorsorChartExists (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ)
    (hCM : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.MonomialEqProdChartCoordMulUnit Λ p κ red s t φ) (hML : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorMonomialLocalForm Λ p κ red s t φ)
    (hC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorChartExists Λ p κ red s t φ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorToricAtPoint Λ p κ red s t φ := by
  intro hW K K₂ _ _ _ _ _ _ _ _ j F F₂ V T r₀ mm hp hsc hDom hPr hr hRad hIdl hInv hMono hSnc cV z hz R' hR' W' hW'v hW'R' hW'z
  haveI := hW.isDomain
  haveI := hW.isNoetherianRing_of_frobeniusLiftBase
  haveI := hW.charZero
  have hb := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hW
  have hzV : z ∈ V := cV.sub hz
  obtain ⟨R₀, A, m₁, m₂, hdom, hD, hR₀s, heq, hzA⟩ :=
    exists_radiusTorsorChart_point_over_mem_spec hb (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hW) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties Λ hW hFN) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.krullDomainProperty Λ hW)
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hW) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties Λ hW hFN) hDom hPr hr hRad hzV hR' hW'v hW'R' hW'z
  set ι := IsScalarTower.toAlgHom Λ K K₂ with hι
  have hzR : z.map ι ≤ R' := by
    rintro _ ⟨y, hy, rfl⟩
    rw [← heq] at hy; exact hdom.1 hy
  have hAz : cV.A ≤ z := RadiusTorsor.le_of_mem_spec hz
  obtain ⟨A₁, -, hR'A₁, hA₁⟩ := hC hW K K₂ j F F₂ V T r₀ mm hp hsc hDom hPr hr hRad hIdl hInv hMono hSnc cV z hz R' hR'
    W' hW'v hW'R' hW'z
  have hπ := (hA₁ R' hR'A₁).2
  obtain ⟨⟨C, hQ⟩, -⟩ := hSnc R' hR'
  have hxa : boundaryMonomial (K₂ := K₂) cV ≠ 0 := ne_zero_of_eq_spanIn_singleton C hQ hπ
  have hTt : Transcendental K T := hRad.1
  have hT0 : T ≠ 0 := fun h => hTt (h ▸ isAlgebraic_zero)
  obtain ⟨w₁, hw₁, hTw⟩ := exists_isUnitIn_pow_mul_eq_boundaryMonomial hdom hD hR₀s heq hzA cV hz hT0 hxa
  have hnorm : ∀ y : K₂, IsIntegral R' y → y ∈ R' := by
    obtain ⟨R₁, -, j₁, -, -, E, hE, hsp, -⟩ := hR'
    exact mem_of_isIntegral_of_mem_spec_normalization (hE ▸ hsp)
  set x : Fin cV.n → K₂ := fun i => chartCoord (K₂ := K₂) cV i with hx
  have hxR : ∀ i, x i ∈ R' := fun i => hzR ⟨_, hAz (cV.xA i).2, rfl⟩
  have H : LocalMonomialHypotheses R' (StablePrincipalization.frameBoundaryIdeal F₂) cV.C.xs x T cV.C.α r₀ w₁ :=
    { hπ := by rw [hπ, boundaryMonomial_eq_monomial]
      hxR := fun i _ => hxR i
      hα1 := cV.C.α_pos
      hα0 := cV.C.α_zero
      hw := hw₁
      pow_mul_eq_monomial := by rw [hTw, boundaryMonomial_eq_monomial]
      hr := hr
      hnorm := hnorm }
  have hxne := H.coord_ne_zero (H.monomial_ne_zero C hQ)
  have hML' := hML hW K K₂ j F F₂ V T r₀ mm hp hsc hDom hPr hr hRad hIdl hInv hMono hSnc z hzV R' hR' W' hW'v hW'R' hW'z
  have hG : ∀ g ∈ ι '' boundaryMonoid (StablePrincipalization.frameBoundaryIdeal F) z ∪ {T}, ∃ u χ, IsUnitIn (z.map ι) u ∧ χ ∈ laurentMonomials (monomialGenerators cV.C.xs x T) ∧ g = u * χ := by
    rintro g (⟨m, hm, rfl⟩ | hg)
    · by_cases h1 : (1 : K) ∈ StablePrincipalization.frameBoundaryIdeal F z
      · obtain ⟨-, n, hn⟩ := hm.2.2 h1
        rw [one_pow] at hn
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hn
        have hcm : (c : K) * m = 1 := hc
        refine ⟨ι m, 1, ⟨⟨m, hm.1, rfl⟩, (map_ne_zero _).2 hm.2.1, ⟨m⁻¹, ?_, ?_⟩⟩, one_mem_laurentMonomials _, (mul_one _).symm⟩
        · rw [inv_eq_of_mul_eq_one_left hcm]; exact c.2
        · simp [hι, map_inv₀]
      · obtain ⟨a, w, -, hw, ha0, hmw⟩ := hCM hW K (StablePrincipalization.frameBoundaryIdeal F) V cV z hz h1 m hm
        refine ⟨ι w, (∏ l, x l ^ a l), ⟨⟨w, hw.1, rfl⟩, (map_ne_zero _).2 hw.2.1, ⟨w⁻¹, hw.2.2, by simp [hι, map_inv₀]⟩⟩,
          mem_laurentMonomials_of_mem_closure (Submonoid.prod_mem _ (fun l _ => ?_)), ?_⟩
        · by_cases hl : l ∈ cV.C.xs
          · exact pow_mem (Submonoid.subset_closure (s := monomialGenerators cV.C.xs x T) (Or.inl ⟨l, hl, rfl⟩)) _
          · rw [ha0 l hl, pow_zero]; exact Submonoid.one_mem _
        · rw [hmw]; simp [hι, hx, chartCoord, map_prod, map_pow, mul_comm]
    · rw [Set.mem_singleton_iff.1 hg]
      exact ⟨1, T, isUnitIn_one _, mem_laurentMonomials_of_mem_closure (Submonoid.subset_closure (Or.inr rfl)), (one_mul T).symm⟩
  have hML2 : ∀ m ∈ boundaryMonoid (StablePrincipalization.frameBoundaryIdeal F₂) R', ∃ u χ, IsUnitIn R' u ∧ χ ∈ laurentMonomials (monomialGenerators cV.C.xs x T) ∧ m = u * χ := by
    intro m hm
    obtain ⟨u, χ, hu, hχ, rfl⟩ := hML'.2 m hm
    obtain ⟨u', χ', hu', hχ', rfl⟩ := exists_isUnitIn_mul_laurentMonomial_of_mem hG hχ
    exact ⟨u * u', χ', isUnitIn_mul hu (isUnitIn_of_le hzR hu'), hχ', by ring⟩
  obtain ⟨s', kk, q, w, hBasisAdapted, hqR, hwU, hnn⟩ := H.exists_logLattice_basis_adapted_to_boundaryMonoid C hQ hML2
  have hwL : ∀ m, IsInLogLattice cV.C.xs (w m) := hBasisAdapted.2.1
  have hT0' := H.torsorCoord_ne_zero (H.monomial_ne_zero C hQ)
  refine ⟨s', kk, q, w, hBasisAdapted, ?_, w₁, hw₁, hTw⟩
  have hAB : ∀ a ∈ cV.A, algebraMap K K₂ a ∈ monomialAlgebra cV T q w := fun a ha =>
    Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨⟨a, ha⟩, rfl⟩)))
  have hchi : ∀ e, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.laurentMonomial cV T e = Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogLattice.laurentMonomial x T e := fun e => rfl
  have hwinv : ∀ m, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.laurentMonomial cV T (-w m) = (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogLattice.laurentMonomial x T (w m))⁻¹ := fun m => by
    rw [hchi]; exact laurentMonomial_neg hxne hT0' (hwL m)
  have hqB : ∀ l, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogLattice.laurentMonomial x T (q l) ∈ monomialAlgebra cV T q w := fun l =>
    Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨l, rfl⟩)))
  have hwB : ∀ m, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogLattice.laurentMonomial x T (w m) ∈ monomialAlgebra cV T q w := fun m =>
    Algebra.subset_adjoin (Or.inl (Or.inr ⟨m, rfl⟩))
  have hwB' : ∀ m, (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogLattice.laurentMonomial x T (w m))⁻¹ ∈ monomialAlgebra cV T q w := fun m => by
    rw [← hwinv]; exact Algebra.subset_adjoin (Or.inr ⟨m, rfl⟩)
  have hBR : monomialAlgebra cV T q w ≤ R' := by
    refine Algebra.adjoin_le ?_
    rintro y (((⟨a, rfl⟩ | ⟨l, rfl⟩) | ⟨m, rfl⟩) | ⟨m, rfl⟩)
    · exact hzR ⟨_, hAz a.2, rfl⟩
    · exact hqR l
    · exact (hwU m).1
    · show Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.laurentMonomial cV T (-w m) ∈ R'
      rw [hwinv]; exact (hwU m).2.2
  have hmon : ∀ χ ∈ laurentMonomials (monomialGenerators cV.C.xs x T), χ ∈ R' → χ ∈ monomialAlgebra cV T q w := by
    intro χ hχ hχR
    obtain ⟨e, he, rfl⟩ := exists_laurentMonomial_of_mem_laurentMonomials hxne hT0' hχ
    obtain ⟨uu, vv, hev⟩ := hnn e he hχR
    have hqL : ∀ l, IsInLogLattice cV.C.xs (q l) := hBasisAdapted.1
    rw [hev, laurentMonomial_add hxne hT0' (isInLogLattice_sum _ _ (fun l _ => isInLogLattice_zsmul _ (hqL l)))
        (isInLogLattice_sum _ _ (fun m _ => isInLogLattice_zsmul _ (hwL m))),
      laurentMonomial_sum hxne hT0' _ _ (fun l _ => isInLogLattice_zsmul _ (hqL l)), laurentMonomial_sum hxne hT0' _ _ (fun m _ => isInLogLattice_zsmul _ (hwL m))]
    refine Subalgebra.mul_mem _ (Subalgebra.prod_mem _ (fun l _ => ?_)) (Subalgebra.prod_mem _ (fun m _ => ?_))
    · rw [laurentMonomial_zsmul, zpow_natCast]; exact Subalgebra.pow_mem _ (hqB l) _
    · rw [laurentMonomial_zsmul]; exact zpow_mem_of_inv_mem (hwB m) (hwB' m) _
  exact hb.spec_iff.2 ⟨(by obtain ⟨_, -, -, -, -, _, -, hA, -⟩ := hR'; exact (hb.spec_iff.1 hA).1), isLocalizationOf_of_laurentMonomials (hb.spec_iff.1 hz).2 hzR hAB hBR hML'.1 hG hmon⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
