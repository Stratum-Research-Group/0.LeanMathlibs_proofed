import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltChartCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.HomogeneousDecompositionGrading
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.AdjoinInverseChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.GradingProperties
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation)

theorem exists_mem_piece_of_mem_of_inv_mem {k K : Type u} [CommRing k] [Field K] [Algebra k K] {jj : ℕ} (G : TorusGrading k K jj)
    {A : Subalgebra k K} (hA : G.IsHomogeneous A) {x : K} (h0 : x ≠ 0) (hx : x ∈ A) (hi : x⁻¹ ∈ A) : ∃ l, x ∈ G.pc l := by
  have h : ∀ y ∈ A, y ∈ ⨆ l, G.pc l := fun _ hy =>
    (le_trans hA (iSup_mono fun l => (inf_le_left : G.pc l ⊓ _ ≤ G.pc l))) hy
  exact TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.exists_mem_piece_of_mul_eq_one G (h x hx) (h _ hi) (mul_inv_cancel₀ h0)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {KV : Type u}
  [Field KV] [Algebra Λ KV] {j : ℕ} {FV : EquivariantBoundaryVariety Λ KV j} {TD : TiltProductData Vp Λ kb red KV t j FV} {ek : IsSurjectiveReductionWithKernel p red t}

theorem TiltChart.g_not_mem_span_prod_chartCoord_pow (CD : TiltChart TD ek) : CD.g ∉ Ideal.span {∏ i, TD.XA i ^ TD.α i} := by
  intro hg
  obtain ⟨-, -, -, -, -, -, hpiX, -, hpiPull, -, -, -, -, hTX, -⟩ := TD.clauses
  obtain ⟨R, hRD, hdom, hnonu⟩ := CD.overR
  have hDR : CD.D.R ≤ R := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousPrincipalNeighborhoods.le_of_mem_spec hRD
  have hAD : TD.AA ≤ CD.D.R := by
    rw [CD.hR]
    exact ChartCoordinates.le_adjoinInverse _ _
  have hRX : R ∈ TD.T.F.X := by
    rw [hTX]
    exact (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousPrincipalNeighborhoods.mem_spec_and_isUnitIn_of_mem_spec_adjoinInverse CD.g.2 CD.g_ne
      (show R ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse TD.AA (CD.g : TD.Kh)) by rw [CD.hR] at hRD; exact hRD)).1
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hg
  have hgi : (CD.g : TD.Kh)⁻¹ ∈ R := hDR (by rw [CD.hR]; exact ChartCoordinates.inv_mem_adjoinInverse _ _)
  have h1 : (1 : TD.Kh) ∈ pullback TD.T.F.X TD.T.F.π R := by
    rw [hpiX R hRX]
    refine Submodule.mem_span_singleton.2 ⟨⟨(CD.g : TD.Kh)⁻¹ * c, mul_mem hgi (hDR (hAD c.2))⟩, ?_⟩
    have := congrArg Subtype.val hc
    push_cast at this
    show (CD.g : TD.Kh)⁻¹ * c * _ = 1
    rw [mul_assoc, this, inv_mul_cancel₀ CD.g_ne]
  have hb := CD.R0_bd
  rw [hpiPull R hRX CD.R0 (CD.zc.sub CD.R0_mem) hdom hnonu] at h1
  rw [CD.zc.pi CD.R0 CD.R0_mem] at h1 hb
  set y : KV := ((∏ i, CD.zc.xA i ^ CD.zc.C.α i : CD.zc.A) : KV)
  have hy : y ∈ CD.R0 := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousPrincipalNeighborhoods.le_of_mem_spec CD.R0_mem (Subtype.property _)
  have hyN : y ∈ nonUnitsIn CD.R0 := ⟨hy, fun hu => hb (Submodule.mem_span_singleton.2
    ⟨⟨y⁻¹, hu.2.2⟩, inv_mul_cancel₀ hu.2.1⟩)⟩
  have h2 : (1 : TD.Kh) ∈ Submodule.span R {TD.ι y} := by
    refine (Submodule.span_le.2 ?_) h1
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (show w ∈ Submodule.span CD.R0 {y} from hw)
    exact Submodule.mem_span_singleton.2 ⟨⟨TD.ι c, hdom _ c.2⟩, (map_mul TD.ι (c : KV) y).symm⟩
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 h2
  have hd' : (d : TD.Kh) * TD.ι y = 1 := hd
  exact (hnonu y hyN).2 ⟨hdom y hy, right_ne_zero_of_mul_eq_one hd', by
    rw [inv_eq_of_mul_eq_one_left hd']
    exact d.2⟩

theorem TiltChart.doubleChart_tie (CD : TiltChart TD ek) : TD.IsGradedDoubleChart CD.D := by
  classical
  refine ⟨?_, ChartCoordinates.tie_of_mem_charts CD.mem, CD.grD, CD.xbD, CD.hxbD, CD.hxbW, CD.pb⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hw, -, -, -, -, hInv, -, -, -, -, hgr, -⟩ := TD.clauses
  obtain ⟨l, hl⟩ := exists_mem_piece_of_mem_of_inv_mem _ CD.invR CD.g_ne (by rw [CD.hR]; exact ChartCoordinates.le_adjoinInverse _ _ CD.g.2)
    (by rw [CD.hR]; exact ChartCoordinates.inv_mem_adjoinInverse _ _)
  obtain ⟨l', hl'⟩ := exists_mem_piece_of_mem_of_inv_mem _ CD.invRb CD.hb_ne (by rw [CD.hRb]; exact ChartCoordinates.le_adjoinInverse _ _ CD.hb.2)
    (by rw [CD.hRb]; exact ChartCoordinates.inv_mem_adjoinInverse _ _)
  refine ⟨CD.g, CD.hb, l, hl, ?_, CD.g_ne, CD.hb_ne, CD.hR, CD.hRb, CD.hκ⟩
  by_contra hn
  have hll : l ≠ l' := fun h => hn (h ▸ hl')
  obtain ⟨b, hb, e⟩ := hgr l CD.g hl
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 (e.symm.trans CD.hκ))
  have hπ : IsHomogeneous TD.T.Fb.G ((∏ i, TD.XbA i ^ TD.α i : TD.AAb) : TD.Kb) := by
    push_cast
    have mul : ∀ x y : TD.Kb, IsHomogeneous TD.T.Fb.G x → IsHomogeneous TD.T.Fb.G y → IsHomogeneous TD.T.Fb.G (x * y) :=
      fun _ _ ⟨a, ha⟩ ⟨a', ha'⟩ => ⟨_, TD.T.Fb.G.mul a a' _ _ ha ha'⟩
    refine Finset.prod_induction _ _ mul ⟨0, TD.T.Fb.G.one⟩ fun i _ => ?_
    induction TD.α i with
    | zero => exact ⟨0, by rw [pow_zero]; exact TD.T.Fb.G.one⟩
    | succ n ih =>
      rw [pow_succ]
      exact mul _ _ ih ⟨_, (hw i).2⟩
  have key := (gradingProperties_of_chartAxioms kb (chartAxioms_of_isNoetherianRing kb)).comp (A := TD.AAb)
    (S := {((∏ i, TD.XbA i ^ TD.α i : TD.AAb) : TD.Kb)}) {l, l'}
    (fun w => if w = l then (b : TD.Kb) else if w = l' then -(CD.hb : TD.Kb) else 0) hInv
    (by rintro _ rfl; exact hπ)
    (fun w => by
      split_ifs with h1 h2
      · exact h1 ▸ hb
      · exact h2 ▸ neg_mem hl'
      · exact zero_mem _)
    (by
      rw [Finset.sum_pair hll, if_pos rfl, if_neg hll.symm, if_pos rfl]
      exact Submodule.mem_span_singleton.2 ⟨c, by
        rw [← sub_eq_add_neg]
        exact congrArg Subtype.val hc⟩) l (Finset.mem_insert_self _ _)
  rw [if_pos rfl] at key
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 key
  have hb0 : Ideal.Quotient.mk (Ideal.span {∏ i, TD.XbA i ^ TD.α i}) b = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton'.2 ⟨d, Subtype.ext hd⟩)
  rw [hb0, map_eq_zero_iff _ TD.eκ.injective] at e
  exact CD.g_not_mem_span_prod_chartCoord_pow (Ideal.Quotient.eq_zero_iff_mem.1 e)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
