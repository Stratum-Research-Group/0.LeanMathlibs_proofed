import Desingularization.MathlibCompat.PolynomialCoefficients
import Foliation.Curves.Local.Derivations.ChartPowerSeriesCoordinates
import Foliation.Curves.Local.Derivations.ChartCoordinates

universe u

open MvPowerSeries

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

namespace TowerChart

variable {c : TowerChart F T}

theorem coords_algebraicIndependent (h : IsStandardFramedSetup K F) (hL1 : MonomialExpansionFacts K F) (hT : T.IsBlockTower F) (hc : c.IsTowerChart) :
    AlgebraicIndependent c.residueField c.coords := by
  let e : Fin F.valueRank ⊕ T.Index ≃ ChartCoordIndex F T T.numBlocks :=
    Equiv.sumCongr (Equiv.refl _) ⟨fun p => ⟨p, p.1.isLt⟩, fun p => p.1, fun _ => rfl, fun _ => rfl⟩
  have he : c.coords = c.coordinates T.numBlocks ∘ e := by
    funext x; rcases x with i | p <;> rfl
  rw [he]
  exact (algebraicIndependent_equiv e).2 (c.algebraicIndependent_coordinates h hL1 hT hc T.numBlocks le_rfl)

theorem norm_coords_lt_one (hF : F.IsMonomialFrame) (hc : c.IsTowerChart) (e : Fin F.valueRank ⊕ T.Index) : ‖c.coords e‖ < 1 := by
  rcases e with i | p
  · exact c.norm_xp_lt hF hc.isBaseChart i
  · exact c.norm_u_lt_one hF hc p

theorem norm_aeval_coords_sub_constantCoeff_lt_one (hF : F.IsMonomialFrame) (hc : c.IsTowerChart)
    (Q : MvPolynomial (Fin F.valueRank ⊕ T.Index) c.residueField) :
    ‖MvPolynomial.aeval c.coords Q - algebraMap c.residueField Ω (MvPolynomial.coeff 0 Q)‖ < 1 := by
  classical
  set ε : NNReal := Finset.univ.sup fun e => ‖c.coords e‖₊ with hε
  have hε1 : ε < 1 := by
    rw [hε, Finset.sup_lt_iff (by simp)]
    intro e _; exact_mod_cast c.norm_coords_lt_one hF hc e
  have hzε : ∀ e, ‖c.coords e‖ ≤ ε := fun e => by
    have : ‖c.coords e‖₊ ≤ ε := Finset.le_sup (f := fun e => ‖c.coords e‖₊) (Finset.mem_univ e)
    exact_mod_cast this
  set Q' := Q - MvPolynomial.C (MvPolynomial.coeff 0 Q) with hQ'
  have hsplit : MvPolynomial.aeval c.coords Q - algebraMap c.residueField Ω (MvPolynomial.coeff 0 Q) =
      MvPolynomial.aeval c.coords Q' := by
    rw [hQ', map_sub, MvPolynomial.aeval_C]
  have h0 : MvPolynomial.coeff 0 Q' = 0 := by
    rw [hQ', MvPolynomial.coeff_sub, MvPolynomial.coeff_C, if_pos rfl, sub_self]
  rw [hsplit, Q'.as_sum, map_sum]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ε.2 ?_) hε1
  intro v hv
  have hv0 : v ≠ 0 := by
    rintro rfl; exact (MvPolynomial.mem_support_iff.mp hv) h0
  rw [MvPolynomial.aeval_monomial, norm_mul]
  have h1 : ‖algebraMap c.residueField Ω (MvPolynomial.coeff v Q')‖ ≤ 1 :=
    c.norm_le_one_of_mem_kap hF hc (MvPolynomial.coeff v Q').2
  have h2 : ‖v.prod fun i k => c.coords i ^ k‖ ≤ ε := by
    obtain ⟨i0, hi0⟩ : ∃ i0, i0 ∈ v.support := by
      by_contra hn; push_neg at hn
      exact hv0 (Finsupp.support_eq_empty.mp (Finset.eq_empty_of_forall_notMem hn))
    rw [Finsupp.prod, norm_prod, ← Finset.mul_prod_erase _ _ hi0]
    have hle1 : ∀ i, ‖c.coords i‖ ^ v i ≤ 1 := fun i =>
      pow_le_one₀ (norm_nonneg _) (c.norm_coords_lt_one hF hc i).le
    calc ‖c.coords i0 ^ v i0‖ * ∏ x ∈ v.support.erase i0, ‖c.coords x ^ v x‖
        ≤ ‖c.coords i0 ^ v i0‖ * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => by
            rw [norm_pow]; exact hle1 i)
      _ ≤ ‖c.coords i0‖ := by
          rw [_root_.mul_one, norm_pow]
          exact pow_le_of_le_one (norm_nonneg _) (c.norm_coords_lt_one hF hc i0).le
            (Finsupp.mem_support_iff.mp hi0)
      _ ≤ ε := hzε i0
  calc ‖algebraMap c.residueField Ω (MvPolynomial.coeff v Q')‖ * ‖v.prod fun i k => c.coords i ^ k‖
      ≤ 1 * ε := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    _ = ε := _root_.one_mul _

structure PowerSeriesEmbeddingHypotheses (c : TowerChart F T) : Prop where
  isStandardFramedSetup : IsStandardFramedSetup K F
  monomialExpansionFacts : MonomialExpansionFacts K F
  chartRingsRegularHenselisation : ChartRingsRegularHenselisation K F
  isTower : T.IsBlockTower F
  isChart : c.IsTowerChart

theorem PowerSeriesEmbeddingHypotheses.coords_algebraicIndependent (H : c.PowerSeriesEmbeddingHypotheses) : AlgebraicIndependent c.residueField c.coords :=
  TowerChart.coords_algebraicIndependent H.isStandardFramedSetup H.monomialExpansionFacts H.isTower H.isChart

theorem PowerSeriesEmbeddingHypotheses.coordPolySubalgebraOverBase_le_R (H : c.PowerSeriesEmbeddingHypotheses) : c.coordPolySubalgebraOverBase ≤ c.stageRing T.numBlocks :=
  (R_isHenselizationOf_adjoin H.chartRingsRegularHenselisation H.isTower H.isChart le_rfl).1

theorem PowerSeriesEmbeddingHypotheses.toPowerSeries_isLocal (H : c.PowerSeriesEmbeddingHypotheses) : ∀ s : c.coordPolySubalgebraOverBase,
    (‖(s : Ω)‖ < 1 → toPowerSeries H.coords_algebraicIndependent s ∈ IsLocalRing.maximalIdeal c.PowerSeriesRing) ∧
      (‖(s : Ω)‖ = 1 → IsUnit (toPowerSeries H.coords_algebraicIndependent s)) := by
  intro s
  have hF := H.isStandardFramedSetup.2
  set Q := H.coords_algebraicIndependent.aevalEquiv.symm ⟨s.1, c.mem_coordPolySubalgebra_of_mem_coordPolySubalgebraOverBase s.2⟩ with hQ
  have hsQ : (s : Ω) = MvPolynomial.aeval c.coords Q := by
    rw [hQ, ← H.coords_algebraicIndependent.aevalEquiv_apply_coe, AlgEquiv.apply_symm_apply]
  have hphi : toPowerSeries H.coords_algebraicIndependent s = (Q : MvPowerSeries (Fin F.valueRank ⊕ T.Index) c.residueField) := rfl
  have hcc : MvPowerSeries.constantCoeff (toPowerSeries H.coords_algebraicIndependent s) = MvPolynomial.coeff 0 Q := by
    rw [hphi, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe]
  have hlt := norm_aeval_coords_sub_constantCoeff_lt_one hF H.isChart Q
  have key : MvPolynomial.coeff 0 Q ≠ 0 → ‖(s : Ω)‖ = 1 := by
    intro h0
    have h1 : ‖algebraMap c.residueField Ω (MvPolynomial.coeff 0 Q)‖ = 1 :=
      c.norm_eq_one_of_mem_kap hF H.isChart (MvPolynomial.coeff 0 Q).2 (by
        intro h; apply h0; exact Subtype.ext h)
    rw [hsQ]
    have e : MvPolynomial.aeval c.coords Q = (MvPolynomial.aeval c.coords Q -
      algebraMap c.residueField Ω (MvPolynomial.coeff 0 Q)) + algebraMap c.residueField Ω (MvPolynomial.coeff 0 Q) :=
      by ring
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h1]; exact hlt.ne), h1]
    exact max_eq_right hlt.le
  constructor
  · intro hs
    have h0 : MvPolynomial.coeff 0 Q = 0 := by
      by_contra h0; exact absurd (key h0) hs.ne
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
      hcc, h0]
    exact not_isUnit_zero
  · intro hs
    rw [MvPowerSeries.isUnit_iff_constantCoeff, hcc]
    refine isUnit_iff_ne_zero.mpr fun h0 => ?_
    have : ‖(s : Ω)‖ < 1 := by
      rw [hsQ]; simpa [h0] using hlt
    exact absurd hs this.ne

noncomputable def chartRingToPowerSeries (H : c.PowerSeriesEmbeddingHypotheses) : c.stageRing T.numBlocks →ₐ[k] c.PowerSeriesRing :=
  letI := mvPowerSeries_henselian (Fin F.valueRank ⊕ T.Index) c.residueField
  ((R_isHenselizationOf_adjoin H.chartRingsRegularHenselisation H.isTower H.isChart le_rfl).2.2 c.PowerSeriesRing (toPowerSeries H.coords_algebraicIndependent) H.toPowerSeries_isLocal).choose

theorem chartRingToPowerSeries_spec (H : c.PowerSeriesEmbeddingHypotheses) :
    (∀ h : c.stageRing T.numBlocks, ‖(h : Ω)‖ < 1 → chartRingToPowerSeries H h ∈ IsLocalRing.maximalIdeal c.PowerSeriesRing) ∧
      ∀ (s : c.coordPolySubalgebraOverBase) (h : c.stageRing T.numBlocks), (s : Ω) = h → chartRingToPowerSeries H h = toPowerSeries H.coords_algebraicIndependent s :=
  letI := mvPowerSeries_henselian (Fin F.valueRank ⊕ T.Index) c.residueField
  ((R_isHenselizationOf_adjoin H.chartRingsRegularHenselisation H.isTower H.isChart le_rfl).2.2 c.PowerSeriesRing (toPowerSeries H.coords_algebraicIndependent) H.toPowerSeries_isLocal).choose_spec.1

noncomputable def polyEvalInChartRing (H : c.PowerSeriesEmbeddingHypotheses) (Q : MvPolynomial (Fin F.valueRank ⊕ T.Index) c.residueField) : c.stageRing T.numBlocks :=
  ⟨MvPolynomial.aeval c.coords Q, H.coordPolySubalgebraOverBase_le_R (c.aeval_coords_mem_coordPolySubalgebraOverBase Q)⟩

theorem chartRingToPowerSeries_polyEvalInChartRing (H : c.PowerSeriesEmbeddingHypotheses) (Q : MvPolynomial (Fin F.valueRank ⊕ T.Index) c.residueField) :
    chartRingToPowerSeries H (polyEvalInChartRing H Q) = (Q : MvPowerSeries (Fin F.valueRank ⊕ T.Index) c.residueField) := by
  rw [(chartRingToPowerSeries_spec H).2 ⟨_, c.aeval_coords_mem_coordPolySubalgebraOverBase Q⟩ (polyEvalInChartRing H Q) rfl, toPowerSeries_aeval_coords]

theorem constantCoeff_chartRingToPowerSeries_of_norm_lt_one (H : c.PowerSeriesEmbeddingHypotheses) (h : c.stageRing T.numBlocks) (hh : ‖(h : Ω)‖ < 1) :
    MvPowerSeries.constantCoeff (chartRingToPowerSeries H h) = 0 := by
  have := (chartRingToPowerSeries_spec H).1 h hh
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
    isUnit_iff_ne_zero, not_not] at this
  exact this

end TowerChart

end Foliation.Curves.Local.Derivations
