import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.HomogeneousCorrespondentHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.AdjoinInverseHomogeneousPart
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.HomogeneousCorrespondent

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.UniformizerCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

theorem pow_mem_piece {k K : Type u} [CommRing k] [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading k K j)
    {l : Fin j → ℤ} {x : K} (hx : x ∈ G.pc l) : ∀ n : ℕ, x ^ n ∈ G.pc (n • l)
  | 0 => by rw [pow_zero, zero_smul]; exact G.one
  | n + 1 => by rw [pow_succ, succ_nsmul]; exact G.mul _ _ _ _ (pow_mem_piece G hx n) hx

theorem exists_residueEquiv_mk_eq_of_mem_piece {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {K : Type u} [Field K] [Algebra Λ K] {jj : ℕ} {F : EquivariantBoundaryVariety Λ K jj}
    (TD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltProductData Vp Λ kb red K t jj F) :
    ∀ g (a : TD.AA), (a : TD.Kh) ∈ TD.T.F.G.pc g → ∃ b : TD.AAb, (b : TD.Kb) ∈ TD.T.Fb.G.pc g ∧
      TD.residueEquiv (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ b := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := TD.clauses
  exact h

theorem existsHomogeneousCorrespondent {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
    (Λ kb : Type u) [CommRing Λ] [Field kb] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.UniformizerCorrespondence.ExistsHomogeneousCorrespondent Vp Λ kb := by
  intro red mt t KV _ _ j FV TD ek CD hGH w x hxR hxw
  obtain ⟨lg, hg, hhb⟩ := hGH
  rw [CD.hR] at hxR
  obtain ⟨n, hn⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousOutside.exists_pow_mul_mem_of_mem_adjoinInverse CD.g.2 CD.g_ne hxR
  have ha : (CD.g : TD.Kh) ^ n * x ∈ TD.T.F.G.pc (n • lg + w) :=
    TD.T.F.G.mul _ _ _ _ (pow_mem_piece _ hg n) hxw
  obtain ⟨b, hbw, hκ⟩ := exists_residueEquiv_mk_eq_of_mem_piece TD _ ⟨_, hn⟩ ha
  have hinv : (CD.hb : TD.Kb)⁻¹ ∈ TD.T.Fb.G.pc (-lg) := TD.T.Fb.G.inv _ _ hhb
  have hxbw : (b : TD.Kb) * ((CD.hb : TD.Kb)⁻¹) ^ n ∈ TD.T.Fb.G.pc w := by
    have h := TD.T.Fb.G.mul _ _ _ _ hbw (pow_mem_piece _ hinv n)
    have e : n • lg + w + n • (-lg) = w := by rw [smul_neg]; abel
    rwa [e] at h
  have hmem : (b : TD.Kb) * ((CD.hb : TD.Kb)⁻¹) ^ n ∈ CD.D.Rb := by
    rw [CD.hRb]
    exact mul_mem (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousOutside.le_adjoinInverse _ _ b.2) (pow_mem (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousOutside.inv_mem_adjoinInverse _ _) n)
  refine ⟨⟨_, hmem⟩, hxbw, n, ⟨_, hn⟩, b, mul_comm _ _, ?_, hκ⟩
  show (b : TD.Kb) * ((CD.hb : TD.Kb)⁻¹) ^ n * (CD.hb : TD.Kb) ^ n = b
  rw [inv_pow, inv_mul_cancel_right₀ (pow_ne_zero _ CD.hb_ne)]

theorem correspondModUniformizerMul {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
    (Λ kb : Type u) [CommRing Λ] [Field kb] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.UniformizerCorrespondence.CorrespondModUniformizerMul Vp Λ kb := by
  intro red mt t KV _ _ j FV TD g hb x y xb yb hx hy
  obtain ⟨m, a, b, hxa, hxb, hk⟩ := hx
  obtain ⟨m', a', b', hya, hyb, hk'⟩ := hy
  refine ⟨m + m', a * a', b * b', ?_, ?_, ?_⟩
  · show x * y * (g : TD.Kh) ^ (m + m') = (a : TD.Kh) * a'
    rw [← hxa, ← hya, pow_add]; ring
  · show xb * yb * (hb : TD.Kb) ^ (m + m') = (b : TD.Kb) * b'
    rw [← hxb, ← hyb, pow_add]; ring
  · rw [map_mul, map_mul, hk, hk', map_mul]

theorem eqOneOfCorrespondOne {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
    (Λ kb : Type u) [CommRing Λ] [Field kb] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.UniformizerCorrespondence.EqOneOfCorrespondOne Vp Λ kb := by
  intro red mt t KV _ _ j FV TD ek CD z hz
  have h1 : TD.ι ((1 : CD.zc.A) : KV) = 1 := by simp
  have h := CD.q_S 1 z (by rw [h1]; exact hz)
  rw [← h]
  unfold ofChartAlgebra
  rw [map_one, map_one, map_one, map_one]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.HomogeneousCorrespondent
