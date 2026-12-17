import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.ProductChartMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedTaylorPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltChartCoordinateCompatibility
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltChartEtaleSeparable
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

namespace TiltChartMixedData

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {FV : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety Λ KV j}
    {TD : TiltProductData Vp Λ kb red KV t j FV} {ek : IsSurjectiveReductionWithKernel p red t}

theorem tiltUniformizer_eq_prod_tiltCoord_pow (CD : TiltChart TD ek) : ((CD.D.πRb : CD.D.Rb) : TD.Kb) = ∏ i, TD.tiltCoord i ^ TD.α i :=
  (ChartCoordinates.tie_of_mem_charts CD.mem).2.2.2.1

theorem tiltCoord_mem_tiltAffineRing (CD : TiltChart TD ek) (i : Fin TD.r) : TD.tiltCoord i ∈ CD.D.Rb := by
  rw [← (tiltChartCoordinatesCompatible Vp Λ kb red t FV TD ek CD).1 i]
  exact (CD.xbD _).2

theorem prod_tiltCoord_pow_mem_tiltAffineRing (CD : TiltChart TD ek) (γ : Fin TD.r → ℕ) : ∏ i, TD.tiltCoord i ^ γ i ∈ CD.D.Rb :=
  prod_mem (fun i _ => pow_mem (tiltCoord_mem_tiltAffineRing CD i) _)

theorem span_tiltUniformizer_le_span_prod_tiltCoord_pow (CD : TiltChart TD ek) (γ : Fin TD.r → ℕ) {r₀ : ℕ} (hα : ∀ a, TD.α a = r₀ * γ a) (hr : 0 < r₀) :
    Ideal.span {CD.D.πRb} ≤ Ideal.span {(⟨∏ i, TD.tiltCoord i ^ γ i, prod_tiltCoord_pow_mem_tiltAffineRing CD γ⟩ : CD.D.Rb)} := by
  have h : CD.D.πRb = (⟨∏ i, TD.tiltCoord i ^ γ i, prod_tiltCoord_pow_mem_tiltAffineRing CD γ⟩ : CD.D.Rb) ^ r₀ := by
    apply Subtype.ext
    rw [tiltUniformizer_eq_prod_tiltCoord_pow, SubmonoidClass.coe_pow, ← Finset.prod_pow]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [hα, pow_mul']
  rw [Ideal.span_le, Set.singleton_subset_iff, h]
  exact Ideal.mem_span_singleton.2 (dvd_pow_self _ hr.ne')

noncomputable def quotientAlgHomUniformizerToMonomial (CD : TiltChart TD ek) {T : TD.Kb} (hT : T ∈ CD.D.Rb)
    (hπT : Ideal.span {CD.D.πRb} ≤ Ideal.span {(⟨T, hT⟩ : CD.D.Rb)}) :
    (CD.D.Rb ⧸ Ideal.span {CD.D.πRb}) →ₐ[kb] (CD.D.Rb ⧸ Ideal.span {(⟨T, hT⟩ : CD.D.Rb)}) :=
  { Ideal.Quotient.factor hπT with commutes' := fun _ => rfl }

theorem quotientChart_generated_by_coords (CD : TiltChart TD ek) {n0 e0 : ℕ} (hn : CD.zc.n = n0) (he : CD.P.e = e0) {T : TD.Kb}
    (hT : T ∈ CD.D.Rb) (hπT : Ideal.span {CD.D.πRb} ≤ Ideal.span {(⟨T, hT⟩ : CD.D.Rb)})
    (hFT : (residueFieldToTorsorAlgebraOfChart p ek CD.kap CD.P.J CD.P.numUnmatched).FiniteType) :
    (chart (tiltChartCoordinatesCompatible Vp Λ kb) CD hn he hT hπT hFT).ResidueGenerated (Set.range (chart (tiltChartCoordinatesCompatible Vp Λ kb) CD hn he hT hπT hFT).s) := by
  intro f0
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective f0
  change CD.D.Rb at f
  have hφ := (tiltChartCoordinatesCompatible Vp Λ kb red t FV TD ek CD).2.2.2.1
  obtain ⟨u, w, hw, hfw, hu, hw'⟩ := CD.gen f
  rw [show (fun k => Ideal.Quotient.mk (Ideal.span {CD.D.πRb}) (CD.φb k)) = _ from funext hφ] at hu hw'
  have hsub : ⇑(quotientAlgHomUniformizerToMonomial CD hT hπT) '' (Set.range CD.q ∪ Set.range (fun k => Ideal.Quotient.mk (Ideal.span {CD.D.πRb})
      (CD.xbD (CD.P.σ.symm (Sum.inr (Sum.inr (Sum.inr k))))))) ⊆
      Set.range (chart (tiltChartCoordinatesCompatible Vp Λ kb) CD hn he hT hπT hFT).s ∪ (chart (tiltChartCoordinatesCompatible Vp Λ kb) CD hn he hT hπT hFT).extraGeneratorClasses := by
    rintro _ ⟨y, hy | hy, rfl⟩
    · obtain ⟨e, rfl⟩ := hy
      exact Or.inl ⟨e, rfl⟩
    · obtain ⟨k, rfl⟩ := hy
      refine Or.inr ⟨Fin.cast he k, CD.xbD _, ?_, rfl⟩
      show _ = CD.unitCoord (Fin.cast he.symm (Fin.cast he k))
      simp only [Fin.cast_cast, Fin.cast_eq_self]
      rfl
  have hmem : ∀ x : CD.D.Rb, Ideal.Quotient.mk (Ideal.span {CD.D.πRb}) x ∈ Algebra.adjoin kb (Set.range CD.q ∪
      Set.range (fun k => Ideal.Quotient.mk (Ideal.span {CD.D.πRb}) (CD.xbD (CD.P.σ.symm (Sum.inr (Sum.inr (Sum.inr k))))))) →
      Ideal.Quotient.mk (Ideal.span {(⟨T, hT⟩ : CD.D.Rb)}) x ∈
        Algebra.adjoin kb (Set.range (chart (tiltChartCoordinatesCompatible Vp Λ kb) CD hn he hT hπT hFT).s ∪ (chart (tiltChartCoordinatesCompatible Vp Λ kb) CD hn he hT hπT hFT).extraGeneratorClasses) := by
    intro x hx
    have h := (Subalgebra.mem_map (f := quotientAlgHomUniformizerToMonomial CD hT hπT)).2 ⟨_, hx, rfl⟩
    rw [AlgHom.map_adjoin] at h
    exact Algebra.adjoin_mono hsub h
  exact ⟨_, _, hw.map (quotientAlgHomUniformizerToMonomial CD hT hπT), by
    have h := congrArg (quotientAlgHomUniformizerToMonomial CD hT hπT) hfw
    rw [map_mul, map_mul] at h
    exact h, hmem u hu, hmem w hw'⟩

theorem mk_cast_eq_coord (CD : TiltChart TD ek) {n0 e0 : ℕ} (hn : CD.zc.n = n0) (he : CD.P.e = e0) :
    (⟨n0, e0, TD.tiltCoord, fun i => CD.radiusCoord (Fin.cast hn.symm i), fun k => CD.unitCoord (Fin.cast he.symm k)⟩ :
      MixedCoordinates TD.Kb TD.r) = CD.mixedCoord := by
  subst hn; subst he
  have hX : TD.tiltCoord = CD.tiltCoord := funext fun a => ((tiltChartCoordinatesCompatible Vp Λ kb red t FV TD ek CD).1 a).symm
  simp only [Fin.cast_eq_self, hX]
  rfl

theorem castCoord_etale_and_separable [CharP kb p] (CD : TiltChart TD ek) {n0 e0 : ℕ} (hn : CD.zc.n = n0) (he : CD.P.e = e0) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedCoordsIsPBasisOfChart CD.D.Rb (⟨n0, e0, TD.tiltCoord, fun i => CD.radiusCoord (Fin.cast hn.symm i), fun k => CD.unitCoord (Fin.cast he.symm k)⟩ :
      MixedCoordinates TD.Kb TD.r) ∧
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedCoordsIsPBasis kb (⟨n0, e0, TD.tiltCoord, fun i => CD.radiusCoord (Fin.cast hn.symm i), fun k => CD.unitCoord (Fin.cast he.symm k)⟩ :
      MixedCoordinates TD.Kb TD.r) := by
  rw [mk_cast_eq_coord CD hn he]
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.tiltChartEtaleSeparable Vp Λ kb red t FV TD ek CD

theorem mixHom_castCoord (CD : TiltChart TD ek) {n0 e0 : ℕ} (hn : CD.zc.n = n0) (he : CD.P.e = e0)
    (G : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.TorusGrading kb TD.Kb (j + TD.r)) (hpc : ∀ l f, f ∈ TD.T.Fb.G.pc l → f ∈ G.pc l) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedCoordsHomogeneous G (⟨n0, e0, TD.tiltCoord, fun i => CD.radiusCoord (Fin.cast hn.symm i), fun k => CD.unitCoord (Fin.cast he.symm k)⟩ :
      MixedCoordinates TD.Kb TD.r) := by
  rw [mk_cast_eq_coord CD hn he]
  intro i
  rw [EtaleSeparableCoordinates.coord_all_eq CD i]
  obtain ⟨g, hg⟩ := (tiltChartCoordinatesCompatible Vp Λ kb red t FV TD ek CD).2.2.2.2 (CD.P.σ.symm (EtaleSeparableCoordinates.coordIndexSplitEquiv CD i))
  exact ⟨g, hpc _ _ hg⟩

end TiltChartMixedData

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
