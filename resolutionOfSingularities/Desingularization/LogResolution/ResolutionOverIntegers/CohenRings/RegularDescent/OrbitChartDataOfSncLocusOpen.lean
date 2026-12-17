import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.OrbitAdaptedChartOfShrunkChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.OrbitChartData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.AdicCompletionNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.FlatPAdicLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.HomogeneousLocalTilt
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasisOfRegularLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.KunzRegularity
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace HomogeneousChartData
namespace HomogeneousOrbitCharts

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.PBasisLocalization

theorem existsOrbitChartData_of_homogeneousLogChart {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]
    (hO : ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ)
      (t : Fin m → Λ) (φ : Λ →+* Λ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.SncLocusOpen Λ t)
    (hRing : HomogeneousLogChartWithResidueCoords Λ) : ExistsOrbitChartData Λ := by
  intro p _ κ _ _ red e m s t φ hB K _ _ _ j F W V R r hW hV hInv hr hu hR hsnc h1 T hT
  classical
  haveI : IsNoetherianRing Λ := FrobeniusLiftBase.isNoetherianRing_of_frobeniusLiftBase hB
  have hb : ChartAxioms Λ := chartAxioms_of_isNoetherianRing Λ
  have hg : GradingProperties Λ := gradingProperties_of_chartAxioms (k := Λ) hb
  obtain ⟨x, y, hZx, hxR, hRx, hTx, hIntx, hmΛx, -, -, ⟨D⟩⟩ :=
    exists_isClosedBoundaryPoint_orbitChart hB (hO p κ red e m s t φ hB) F hW hV hInv hR hsnc h1 T (fun f hf => (hT f hf).1)
  obtain ⟨E⟩ := nonempty_shrunkMonomialChart hb hg D T (fun f hf => ⟨hTx f hf, (hT f hf).2⟩)
  have hxV : x ∈ V := E.sub E.xA
  obtain ⟨d, ν, wν, hd0, hνB, hν0, hνi, hνw, hνd, hdiv⟩ := exists_unit_last_weight_dvd_of_unit_weights hb hg F.G E.inv E.xA E.units hr (hu x hxV)
  have hyl : IsLocalSubalgebra y := (hb.spec_iff.1 E.yA).1
  have hBy : E.A ≤ y := (hb.spec_iff.1 E.yA).2.1
  have hBc := E.chart
  haveI : Algebra.FiniteType Λ E.A := (hb.chart hBc).2.2.2
  haveI : IsNoetherianRing E.A := (hb.chart hBc).1
  obtain ⟨qB, hqB, hqBU, -, hqBloc⟩ := hb.atPrime hBy E.yA
  haveI : qB.IsPrime := hqB
  letI : Algebra E.A y := (Subalgebra.inclusion hBy).toRingHom.toAlgebra
  haveI : IsLocalization.AtPrime y qB := hqBloc
  haveI : IsLocalRing y := hb.loc_iff.1 hyl
  let _ : GradedAlgebra (subalgebraPiece F.G E.A) := subalgebraGradedAlgebra F.G E.A E.inv
  let xB : Fin E.nr → E.A := fun i => ⟨E.xp i, E.xpA i⟩
  have hxBd : ∀ i, xB i ∈ subalgebraPiece F.G E.A (E.dx i) := fun i => mem_subalgebraPiece_iff.2 (E.xpd i)
  have hxBq : ∀ i, xB i ∈ qB := fun i => (hqBU _).2 (E.xpy i)
  have hmaxy : maximalIdeal y = Ideal.span (Set.range fun i => algebraMap E.A y (xB i)) := by
    apply le_antisymm
    · intro a ha
      have ha' : ¬ IsUnitIn y (a : K) := fun hu => (IsLocalRing.mem_maximalIdeal _).1 ha ((hb.isU_iff a).1 hu)
      have h1' := E.hmax (a : K) a.2 ha'
      rw [mem_ideal_span_iff_mem_spanIn]
      have e' : Subtype.val '' (Set.range fun i => algebraMap E.A y (xB i)) = Set.range E.xp := by
        rw [← Set.range_comp]; rfl
      rw [e']; exact h1'
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff y qB _).2 (hxBq i)
  have hmaxB : qB.map (algebraMap E.A y) = Ideal.span (Set.range fun i => algebraMap E.A y (xB i)) := by
    rw [IsLocalization.AtPrime.map_eq_maximalIdeal, hmaxy]
  have hqBh : qB.IsHomogeneous (subalgebraPiece F.G E.A) :=
    HomogeneousPBasis.isHomogeneous_of_map_eq_span_homogeneous (subalgebraPiece F.G E.A) qB xB E.dx hxBd hxBq hmaxB
  let g1B : E.A := ⟨E.g1, E.g1A⟩
  have hxmK : ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial xB E.α : E.A) : K) = ∏ i, E.xp i ^ E.α i := by unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial; push_cast; rfl
  have hpB : (p : E.A) = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial xB E.α * g1B := by
    apply Subtype.ext
    show (p : K) = ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial xB E.α : E.A) : K) * E.g1
    rw [hxmK]; exact E.hpg
  have htq : ∀ i, algebraMap E.A y (algebraMap Λ E.A (t i)) ∈
      Ideal.span {algebraMap E.A y (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial xB E.α)} := by
    intro i
    obtain ⟨R0, hR0, hdom⟩ : ∃ R0 ∈ F.X, Dominates y R0 := by
      obtain ⟨J, -, hWe⟩ := hW
      have h' := hV.1 (E.sub E.yA)
      rw [hWe] at h'
      obtain ⟨R0, hR0, -, -, -, -, -, -, hdom⟩ := h'
      exact ⟨R0, hR0, hdom⟩
    have h2 : algebraMap Λ K (t i) ∈ pullback F.X F.π y :=
      Submodule.subset_span ⟨R0, hR0, hdom, F.algebraMap_mem_boundaryIdeal R0 hR0 i⟩
    rw [E.hpi y E.yA, ← hxmK] at h2
    obtain ⟨c', hc', hce⟩ := mem_spanIn_singleton.1 h2
    rw [Ideal.mem_span_singleton']
    refine ⟨⟨c', hc'⟩, Subtype.ext ?_⟩
    show c' * ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial xB E.α : E.A) : K) = algebraMap Λ K (t i)
    exact hce.symm
  have hnonB : (Ideal.span (Set.range fun i => algebraMap E.A y (xB i)) : Set y) = nonunits y := by
    rw [← hmaxy]; ext z; exact IsLocalRing.mem_maximalIdeal z
  have hp0 : (p : E.A) ∈ qB := by
    rw [hpB]; exact Ideal.mul_mem_right _ _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.PBasisLocalization.monomial_mem xB E.α E.hα qB hxBq)
  haveI hntq : Nontrivial (E.A ⧸ qB) := Ideal.Quotient.nontrivial_iff.2 hqB.ne_top
  haveI : CharP (E.A ⧸ qB) p := (@CharP.charP_iff_prime_eq_zero _ _ hntq p Fact.out).2 (by
    rw [← map_natCast (Ideal.Quotient.mk qB), Ideal.Quotient.eq_zero_iff_mem]; exact hp0)
  have hmΛB : ∀ c ∈ maximalIdeal Λ, algebraMap Λ E.A c ∈ qB := fun c hc =>
    (hqBU _).2 (fun hu => (hmΛx c hc).2
      ((E.iso 0 _ (E.A.algebraMap_mem c) (algebraMap_mem_piece_zero F.G c)).1 hu))
  haveI : CharP (ResidueField (Localization.AtPrime qB)) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    have h1' : algebraMap E.A (Localization.AtPrime qB) (p : E.A) ∈ maximalIdeal (Localization.AtPrime qB) :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff _ qB _).2 hp0
    have h2 := (residue_eq_zero_iff _).2 h1'
    rwa [map_natCast, map_natCast] at h2)
  have hFF := isFiniteOverPthPowers_residueField_of_quotient p qB (Localization.AtPrime qB) (frobenius_quotient_finite hB qB hmΛB)
  have hdivB : ∀ (l : Fin (j + 1) → ℤ) (a : E.A), a ∈ subalgebraPiece F.G E.A l → a ∉ qB → (d : ℤ) ∣ l (Fin.last j) :=
    fun l a ha haq => hdiv l a a.2 (mem_subalgebraPiece_iff.1 ha)
      ((E.iso l a a.2 (mem_subalgebraPiece_iff.1 ha)).1 (not_not.1 (fun h => haq ((hqBU a).2 h))))
  let νB : E.A := ⟨ν, hνB⟩
  let νiB : E.A := ⟨ν⁻¹, hνi⟩
  have hνν : νB * νiB = 1 := Subtype.ext (mul_inv_cancel₀ hν0)
  have hνm : νB ∉ qB := fun h => (hqBU _).1 h ⟨hBy hνB, hν0, hBy hνi⟩
  obtain ⟨D', c, lc, iν, hciν, hlciν, hclc, hlast, hcp⟩ := exists_isPBasis_residue_homogeneous p (subalgebraPiece F.G E.A) qB
    (Localization.AtPrime qB) hFF hqBh hp0 (d : ℤ) (by exact_mod_cast hd0.ne') hdivB
    (ν := νB) (νi := νiB) (mem_subalgebraPiece_iff.2 hνw) (mem_subalgebraPiece_iff.2 (F.G.inv _ _ hνw)) hνν hνd hνm
  obtain ⟨h, dh, hh𝒜, hhq, hBall⟩ := hRing p κ red e m s t φ hB E.A (j + 1) (subalgebraPiece F.G E.A) qB hqBh y E.nr
    xB E.α g1B E.dx hxBd E.hα hpB htq hnonB E.hdim D' c lc hclc
    (fun L _ _ _ _ _ => isPBasis_residue_of_localization p qB (Localization.AtPrime qB) c L hcp)
  exact exists_orbitAdaptedChart_of_shrunkMonomialChart hb hg hB F hZx hxR hRx hIntx hmΛx E hd0 hνB hν0 hνi hνw hνd hdiv qB hqBU xB rfl g1B rfl
    hpB c lc iν hciν hlciν hclc hlast h dh hh𝒜 hhq hBall

theorem existsOrbitChartData_of_sncLocusOpen {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]
    (hO : ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ)
      (t : Fin m → Λ) (φ : Λ →+* Λ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.SncLocusOpen Λ t) :
    ExistsOrbitChartData Λ :=
  existsOrbitChartData_of_homogeneousLogChart hO (homogeneousLogChartWithResidueCoords_of_localTilt (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HomogeneousLocalTilt.homogeneousLocalTiltExists Λ) (fun p _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.pBasisOfRegularLocalRing p)
    (fun p _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.kunzRegularity p))

theorem existsOrbitAdaptedChart_of_sncLocusOpen {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]
    (hO : ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ)
      (t : Fin m → Λ) (φ : Λ →+* Λ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.SncLocusOpen Λ t)
    (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ)
    (t : Fin m → Λ) (φ : Λ →+* Λ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ExistsOrbitAdaptedChart Λ p κ red s t φ :=
  existsOrbitAdaptedChart_of_existsOrbitChartData (fun p _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.flatPAdicLiftExists p) Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.adicCompletionNoetherian
    (existsOrbitChartData_of_sncLocusOpen hO) p κ red s t φ

end HomogeneousOrbitCharts
end HomogeneousChartData
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
