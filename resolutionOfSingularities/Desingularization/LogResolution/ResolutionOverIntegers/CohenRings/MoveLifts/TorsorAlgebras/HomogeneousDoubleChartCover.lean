import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.GradedDoubleChartCoverOfTilt
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.HomogeneousChartCover
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.DoubleChartCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.GradedDoubleChart
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousOutside end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousOutside

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.GradedChartCover end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.GradedChartCover

open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.HomogeneousChartCover

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousOutside  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.GradedChartCover

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.HomogeneousChartCover.HomogeneousChartConditions {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {FV : EquivariantBoundaryVariety Λ KV j}
    (TD : TiltProductData Vp Λ kb red KV t j FV)
    (good : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback FV.X FV.π) FV.X → Subalgebra Λ KV → Prop)
    (zc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback FV.X FV.π) FV.X) (R0 : Subalgebra Λ KV)
    (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart (p := p) Λ TD.Kh kb TD.Kb) (g : TD.AA) (hb : TD.AAb) : Prop :=
  good zc R0 ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsHomogeneousZariskiChart FV zc ∧ R0 ∈ spec zc.A ∧ (1 : KV) ∉ pullback FV.X FV.π R0 ∧
    D ∈ TD.T.ch ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsProductDoubleChartOver FV TD.T.F.G TD.ι TD.coord D zc ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsGradedDoubleChart TD.T.F.G TD.T.Fb.G D ∧ TD.IsGradedDoubleChart D ∧
    (g : TD.Kh) ≠ 0 ∧ D.R = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.adjoinInverse TD.AA (g : TD.Kh) ∧ TD.T.F.G.IsHomogeneous D.R ∧
    (hb : TD.Kb) ≠ 0 ∧ D.Rb = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.adjoinInverse TD.AAb (hb : TD.Kb) ∧ TD.T.Fb.G.IsHomogeneous D.Rb ∧
    TD.residueEquiv (Ideal.Quotient.mk _ g) = Ideal.Quotient.mk _ hb ∧
    (∃ l, (g : TD.Kh) ∈ TD.T.F.G.pc l ∧ (hb : TD.Kb) ∈ TD.T.Fb.G.pc l) ∧
    ∃ R ∈ spec D.R, (∀ x ∈ R0, TD.ι x ∈ R) ∧ ∀ x ∈ nonUnitsIn R0, TD.ι x ∈ nonUnitsIn R

section
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {FV : EquivariantBoundaryVariety Λ KV j}
    (TD : TiltProductData Vp Λ kb red KV t j FV)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.HomogeneousChartCover.exists_homogeneousChart_avoiding_prime (hH : HasHomogeneousChartPairs TD)
    (good : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback FV.X FV.π) FV.X → Subalgebra Λ KV → Prop)
    (hyp : ∀ R₀ ∈ FV.X, (1 : KV) ∉ pullback FV.X FV.π R₀ →
      ∃ zc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback FV.X FV.π) FV.X, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsHomogeneousZariskiChart FV zc ∧ R₀ ∈ spec zc.A ∧ good zc R₀)
    (hXm : ∀ i, TD.tiltCoord i ∈ TD.AAb) (Pb : Ideal TD.AAb) (hPb : Pb.IsPrime) (hx : monomialInTiltChartAlgebra TD hXm ∈ Pb) :
    ∃ (zc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback FV.X FV.π) FV.X) (R0 : Subalgebra Λ KV)
      (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart (p := p) Λ TD.Kh kb TD.Kb) (g : TD.AA) (hb : TD.AAb), HomogeneousChartConditions TD good zc R0 D g hb ∧ hb ∉ Pb := by
  obtain ⟨-, -, -, hdom, -, -, hpullA, -, hpullι, -, -, hAAc, hAAinv, hXA, -, hAAbinv, -⟩ := TD.clauses
  have hIb : Ideal.span {∏ i, TD.XbA i ^ TD.α i} ≤ Pb := by
    rw [Ideal.span_singleton_le_iff_mem, ← tiltMonomial_eq_prod_pow TD hXm]; exact hx
  obtain ⟨Q, hQ, hIQ, hcorr⟩ := exists_isPrime_of_quotient_ringEquiv TD.residueEquiv Pb hPb hIb
  have hXA' : ∀ i, TD.coord i ∈ TD.AA := fun i => (TD.XA i).2
  have hxQ : monomialInChartAlgebra TD hXA' ∈ Q := hIQ (by rw [liftMonomial_eq_prod_pow]; exact Ideal.mem_span_singleton_self _)
  have hR : localizationAt TD.AA Q ∈ TD.T.F.X := by rw [hXA]; exact ⟨Q, hQ, rfl⟩
  have hRb : (1 : TD.Kh) ∉ pullback TD.T.F.X TD.T.F.π (localizationAt TD.AA Q) := by
    rw [hpullA _ hR, ← coe_liftMonomial_eq_prod_coe_pow TD hXA', one_mem_spanIn_localizationAt_iff hQ (monomialInChartAlgebra TD hXA').2]
    exact fun h => h hxQ
  obtain ⟨R₀, hR₀, hι1, hι2⟩ := hdom _ hR
  have hR₀b : (1 : KV) ∉ pullback FV.X FV.π R₀ := by
    intro h1; apply hRb; rw [hpullι _ hR R₀ hR₀ hι1 hι2]
    exact Submodule.subset_span ⟨1, h1, map_one _⟩
  obtain ⟨zc, hzcH, hR₀zc, hgood⟩ := hyp R₀ hR₀ hR₀b
  have hopen : IsOpenSubspace TD.T.F.X TD.T.F.X :=
    ⟨subset_rfl, fun R' hR' => ⟨TD.AA, hAAc, hXA ▸ hR', hXA.symm.subset⟩⟩
  obtain ⟨D, hD, hRD, -, hPCO, ⟨g, hb, l, hgl, hbl, hg0, hb0, hDR, hDRb, hκ⟩, hGDC, hTie⟩ :=
    hH _ hR hRb R₀ hR₀ hι1 hι2 zc hzcH hR₀zc TD.T.F.X hopen TD.T.F.inv hR
  have hgQ : g ∉ Q := not_mem_of_localizationAt_mem_spec_adjoinInverse hQ g.2 hg0 ((hDR.trans (fieldAdjoinInverse_eq_adjoinInverse _ _)) ▸ hRD)
  have hbP : hb ∉ Pb := fun h => hgQ ((hcorr g hb hκ).2 h)
  refine ⟨zc, R₀, D, g, hb, ⟨hgood, hzcH, hR₀zc, hR₀b, hD, hPCO, hGDC, hTie, hg0, hDR, ?_, hb0, hDRb, ?_, hκ,
    ⟨l, hgl, hbl⟩, localizationAt TD.AA Q, hRD, hι1, hι2⟩, hbP⟩
  · rw [hDR, fieldAdjoinInverse_eq_adjoinInverse]; exact isHomogeneous_adjoinInverse _ hAAinv ⟨l, hgl⟩
  · rw [hDRb, fieldAdjoinInverse_eq_adjoinInverse]; exact isHomogeneous_adjoinInverse _ hAAbinv ⟨l, hbl⟩

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.HomogeneousChartCover.existsFiniteHomogeneousDoubleChartCover (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] : ExistsFiniteHomogeneousGradedDoubleChartCover Vp Λ kb := by
  classical
  intro red mt t KV _ _ j FV TD hH good hyp
  obtain ⟨-, -, -, -, -, -, -, hpullB, -, -, -, -, -, -, -, -, hXb, -⟩ := TD.clauses
  have hXm : ∀ i, TD.tiltCoord i ∈ TD.AAb := fun i => (TD.XbA i).2
  let S : Set TD.AAb := {b | ∃ zc R0 D g, HomogeneousChartConditions TD good zc R0 D g b}
  have htop : (1 : TD.AAb) ∈ Ideal.span (insert (monomialInTiltChartAlgebra TD hXm) S) := by
    by_contra h
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ ((Ideal.ne_top_iff_one _).2 h)
    obtain ⟨zc, R0, D, g, b, hC, hbM⟩ :=
      exists_homogeneousChart_avoiding_prime TD hH good hyp hXm M hM.isPrime (hle (Ideal.subset_span (Set.mem_insert _ _)))
    exact hbM (hle (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨zc, R0, D, g, hC⟩)))
  obtain ⟨T, hTS, h1T⟩ := Submodule.mem_span_finite_of_mem_span htop
  let T' := T.erase (monomialInTiltChartAlgebra TD hXm)
  have hT'S : ∀ b ∈ T', b ∈ S := fun b hb => by
    obtain ⟨hne, hbT⟩ := Finset.mem_erase.1 hb
    rcases hTS hbT with h | h
    · exact absurd h hne
    · exact h
  let e := T'.equivFin
  let hbf : Fin T'.card → TD.AAb := fun a => (e.symm a : TD.AAb)
  have hS : ∀ a, ∃ zc R0 D g, HomogeneousChartConditions TD good zc R0 D g (hbf a) := fun a => hT'S _ (e.symm a).2
  choose zc R0 D g hC using hS
  have hspan : (1 : TD.AAb) ∈ Ideal.span (insert (monomialInTiltChartAlgebra TD hXm) (Set.range hbf)) := by
    refine Submodule.span_mono ?_ h1T
    intro y ht
    by_cases h : y = monomialInTiltChartAlgebra TD hXm
    · exact Or.inl h
    · right; refine ⟨e ⟨y, Finset.mem_erase.2 ⟨h, ht⟩⟩, ?_⟩; simp [hbf]
  refine ⟨T'.card, zc, R0, D, g, hbf, fun a => hC a, ?_, monomialInTiltChartAlgebra TD hXm, coe_tiltMonomial_eq_prod_tiltCoord_pow TD hXm, hspan⟩
  intro Rb hRb hbd
  have hRb' := hRb
  rw [hXb] at hRb'
  obtain ⟨Pb, hPb, rfl⟩ := hRb'
  have hxP : monomialInTiltChartAlgebra TD hXm ∈ Pb := by
    by_contra hn
    apply hbd
    rw [hpullB _ hRb, ← coe_tiltMonomial_eq_prod_coe_pow TD hXm, one_mem_spanIn_localizationAt_iff hPb (monomialInTiltChartAlgebra TD hXm).2]
    exact hn
  by_contra hnone
  refine hPb.ne_top ((Ideal.eq_top_iff_one _).2 ((Ideal.span_le.2 ?_) hspan))
  rintro y (rfl | ⟨a, rfl⟩)
  · exact hxP
  · by_contra hn
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hDRb, -⟩ := hC a
    exact hnone ⟨a, (hDRb.trans (fieldAdjoinInverse_eq_adjoinInverse _ _)) ▸ localizationAt_mem_spec_adjoinInverse hPb (hbf a).2 hn⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.HomogeneousChartCover

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.existsFiniteHomogeneousDoubleChartCover {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] :
    ExistsFiniteHomogeneousGradedDoubleChartCover Vp Λ kb :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.HomogeneousChartCover.existsFiniteHomogeneousDoubleChartCover Vp Λ kb

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
