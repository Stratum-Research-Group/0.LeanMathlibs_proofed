import Foliation.AllRanks.Global.Stages.MoveTransformsByKind
import Foliation.AllRanks.Resolution.ChartDatumIsDatum

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Resolution Polynomial

universe u

set_option backward.isDefEq.respectTransparency false

variable {T T1 : Type u} [CommRing T] [CommRing T1]

def pushNode (ι : T →+* T1) (D : PointedDatum.{u, u} T) : PointedDatum.{u, u} T1 := ⟨D.M, D.Δ, D.n, ι.comp D.π⟩

theorem pushNode_ok (ι : T →+* T1) {D : PointedDatum.{u, u} T} (hD : D.IsDatumWithIdealInKer) : (pushNode ι D).IsDatumWithIdealInKer := by
  refine ⟨hD.1, fun r hr => ?_⟩
  have h0 : D.π r = 0 := RingHom.mem_ker.mp (hD.2 hr)
  show ι (D.π r) = 0
  rw [h0, _root_.map_zero]

theorem isBaseChangeMove_pushNode (ι : T →+* T1) {D D' : PointedDatum.{u, u} T} (h : IsBaseChangeMove D D') :
    IsBaseChangeMove (pushNode ι D) (pushNode ι D') := by
  obtain ⟨σ, hr, g, hg, hD, hR, hπ, hn⟩ := h
  refine ⟨σ, hr, g, hg, hD, hR, ?_, hn⟩
  show (ι.comp D'.π).comp σ = ι.comp D.π
  rw [RingHom.comp_assoc, hπ]

theorem isRestrictionMove_pushNode (ι : T →+* T1) {D D' : PointedDatum.{u, u} T} (h : IsRestrictionMove D D') :
    IsRestrictionMove (pushNode ι D) (pushNode ι D') := by
  obtain ⟨x, Y, p, ρ, hres, hπ, hn⟩ := h
  refine ⟨x, Y, p, ρ, hres, ?_, hn⟩
  show (ι.comp D'.π).comp p = ι.comp D.π
  rw [RingHom.comp_assoc, hπ]

theorem sum_one_matrix_mul {R : Type*} [CommRing R] {r : ℕ} (i : Fin r) (X : Fin r → R) :
    ∑ j, (1 : Matrix (Fin r) (Fin r) R) i j * X j = X i := by
  simp [Matrix.one_apply]

theorem isBaseChangeMove_pushNode_of_isRootAdjoinTransform (ι : T →+* T1) {n0 : ℕ} {v : List ℚ} {w N : ℕ} {D : PointedDatum.{u, u} T} {y : T1}
    {D1 : PointedDatum.{u, u} T1} (ht : IsRootAdjoinTransform ι n0 v w N D y D1) : IsBaseChangeMove (pushNode ι D) D1 := by
  obtain ⟨hn, h, Dh, -, hc, -, F, -, D1o, ε, hr, hc1, hD1D, hR, hπ, -⟩ := ht
  refine ⟨(ε : RootAdjoinedRing (w * N) F →+* D1.M).comp ((algebraMap (Localization.Away h) (RootAdjoinedRing (w * N) F)).comp
    (algebraMap D.M (Localization.Away h))), hr, 1, by simp, ?_, ?_, ?_, hn⟩
  · intro i f
    rw [sum_one_matrix_mul]
    show D1.Δ.derivation (Fin.cast hr.symm i) (ε (algebraMap _ _ (algebraMap D.M (Localization.Away h) f))) =
      ε (algebraMap _ _ (algebraMap D.M (Localization.Away h) (D.Δ.derivation i f)))
    rw [hD1D, hc1 i (algebraMap D.M (Localization.Away h) f)]
    congr 2
    exact hc i f
  · rw [hR]
    show ((D.Δ.ideal.map (algebraMap D.M (Localization.Away h))).map _).map _ = _
    rw [Ideal.map_map, Ideal.map_map]
    rfl
  · ext f
    exact hπ f

section Ls

variable {M : Type u} [CommRing M] {Δ : DerivationDatum M} {ci : BlowupChartData M Δ.rank}

theorem isUnit_det_chartBasis (hpk : ci.numContacts + ci.complementRank = Δ.rank)
    (hdec : ∀ η : Fin Δ.rank → M, ∃! cd : (Fin ci.numContacts → M) × (Fin ci.complementRank → M),
      η = ∑ l, cd.1 l • ci.transversalField l + ∑ t, cd.2 t • ci.β t) :
    IsUnit (Matrix.det (fun i j => ci.chartBasis (Fin.cast hpk.symm i) j : Matrix (Fin Δ.rank) (Fin Δ.rank) ci.AdjoinRadicalAway)) := by
  classical
  have hsp := fun j : Fin Δ.rank => (Submodule.mem_span_range_iff_exists_fun ci.AdjoinRadicalAway).mp
    (ChartDatum.mem_span_range_chartBasis (Δ := Δ) hdec (Pi.single j 1))
  choose c hc using hsp
  refine Matrix.isUnit_det_of_left_inverse (B := fun j i => c j (Fin.cast hpk.symm i)) ?_
  ext j m
  rw [Matrix.mul_apply]
  have e := congrFun (hc j) m
  rw [Finset.sum_apply] at e
  simp only [Pi.smul_apply, smul_eq_mul] at e
  have e1 : (1 : Matrix (Fin Δ.rank) (Fin Δ.rank) ci.AdjoinRadicalAway) j m = (Pi.single j (1 : ci.AdjoinRadicalAway) : Fin Δ.rank → ci.AdjoinRadicalAway) m := by
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [e1, ← e]
  exact Fintype.sum_equiv (finCongr hpk.symm) _ _ (fun i => rfl)

theorem chartDatumBaseChange_derivation_eq_sum (Dt : Fin Δ.rank → IntDerivation ci.AdjoinRadicalAway) (D1 : DerivationDatum ci.chartRing) (h1 : D1.rank = ci.numContacts + ci.complementRank) (hpk : ci.numContacts + ci.complementRank = Δ.rank)
    (i : Fin Δ.rank) (f : ci.AdjoinRadicalAway) :
    (ChartDatum.chartDatumLocalized Dt D1 h1).derivation (Fin.cast (h1.trans hpk).symm i) f =
      ∑ j, ci.chartBasis (Fin.cast hpk.symm i) j * (LocalizedChart.localizedDatum Δ ci Dt).derivation j f := by
  show ChartDatum.chartBasisDer Dt D1 h1 (Fin.cast (h1.trans hpk).symm i) f = ∑ j, ci.chartBasis (Fin.cast hpk.symm i) j * Dt j f
  rw [ChartDatum.chartBasisDer_apply]
  simp only [BlowupChartData.actionLocal, ChartDatum.chartBasisField]
  rfl

theorem isBaseChangeMove_baseChange_chartDatum_basisChange (Dt : Fin Δ.rank → IntDerivation ci.AdjoinRadicalAway) (D1 : DerivationDatum ci.chartRing) (h1 : D1.rank = ci.numContacts + ci.complementRank)
    (hpk : ci.numContacts + ci.complementRank = Δ.rank)
    (hdec : ∀ η : Fin Δ.rank → M, ∃! cd : (Fin ci.numContacts → M) × (Fin ci.complementRank → M),
      η = ∑ l, cd.1 l • ci.transversalField l + ∑ t, cd.2 t • ci.β t)
    (hw : 1 ≤ ci.denominator) (hRJ : ∀ f ∈ Δ.ideal, f ∈ ci.reesIdeal 1) (hR1 : D1.ideal = ci.chartIdeal Δ) (n : ℕ) (πL : ci.AdjoinRadicalAway →+* T1) :
    IsBaseChangeMove (⟨ci.AdjoinRadicalAway, LocalizedChart.localizedDatum Δ ci Dt, n, πL⟩ : PointedDatum.{u, u} T1) ⟨ci.AdjoinRadicalAway, ChartDatum.chartDatumLocalized Dt D1 h1, n, πL⟩ := by
  refine ⟨RingHom.id _, h1.trans hpk, fun i j => ci.chartBasis (Fin.cast hpk.symm i) j, isUnit_det_chartBasis hpk hdec, ?_, ?_, ?_, rfl⟩
  · intro i f
    exact chartDatumBaseChange_derivation_eq_sum Dt D1 h1 hpk i f
  · show (ChartDatum.chartDatumLocalized Dt D1 h1).ideal = (LocalizedChart.localizedDatum Δ ci Dt).ideal.map (RingHom.id _)
    rw [Ideal.map_id]
    exact ChartDatum.chartDatumLocalized_R Dt D1 hw hRJ h1 hR1
  · exact RingHom.comp_id _

theorem isBaseChangeMove_chartDatum_baseChange (Dt : Fin Δ.rank → IntDerivation ci.AdjoinRadicalAway) (D1' : DerivationDatum ci.chartRing) (h1 : D1'.rank = ci.numContacts + ci.complementRank)
    (hDD : ∀ i f, ((D1'.derivation i f : ci.chartRing) : ci.AdjoinRadicalAway) = ci.actionLocal Dt (ci.chartBasis (Fin.cast h1 i)) (f : ci.AdjoinRadicalAway))
    (D1 : PointedDatum.{u, u} T1) (ε : ci.chartRing ≃+* D1.M) (hr : D1.Δ.rank = D1'.rank)
    (hD1D : ∀ i f, D1.Δ.derivation (Fin.cast hr.symm i) (ε f) = ε (D1'.derivation i f)) (hR : D1.Δ.ideal = D1'.ideal.map (ε : ci.chartRing →+* D1.M))
    (πL : ci.AdjoinRadicalAway →+* T1) (hL : ∀ m : ci.chartRing, πL (algebraMap ci.chartRing ci.AdjoinRadicalAway m) = D1.π (ε m)) (n : ℕ) (hn : n = D1.n) :
    IsBaseChangeMove D1 (⟨ci.AdjoinRadicalAway, ChartDatum.chartDatumLocalized Dt D1' h1, n, πL⟩ : PointedDatum.{u, u} T1) := by
  refine ⟨(algebraMap ci.chartRing ci.AdjoinRadicalAway).comp (ε.symm : D1.M →+* ci.chartRing), hr.symm, 1, by simp, ?_, ?_, ?_, hn⟩
  · intro i f
    rw [sum_one_matrix_mul]
    have e1 := hD1D (Fin.cast hr i) (ε.symm f)
    have e2 : Fin.cast hr.symm (Fin.cast hr i) = i := Fin.ext rfl
    rw [e2, RingEquiv.apply_symm_apply] at e1
    show ChartDatum.chartBasisDer Dt D1' h1 (Fin.cast hr.symm.symm i) (algebraMap ci.chartRing ci.AdjoinRadicalAway (ε.symm f)) =
      algebraMap ci.chartRing ci.AdjoinRadicalAway (ε.symm (D1.Δ.derivation i f))
    rw [e1, RingEquiv.symm_apply_apply]
    exact ChartDatum.compat_chartBasisDer Dt D1' h1 hDD _ _
  · show D1'.ideal.map (algebraMap ci.chartRing ci.AdjoinRadicalAway) = _
    rw [hR, Ideal.map_map]
    congr 1
    refine RingHom.ext fun m => ?_
    show algebraMap ci.chartRing ci.AdjoinRadicalAway m = algebraMap ci.chartRing ci.AdjoinRadicalAway (ε.symm (ε m))
    rw [RingEquiv.symm_apply_apply]
  · refine RingHom.ext fun f => ?_
    show πL (algebraMap ci.chartRing ci.AdjoinRadicalAway (ε.symm f)) = D1.π f
    rw [hL, RingEquiv.apply_symm_apply]

end Ls

theorem zigzag_pushNode_of_isChartTransform_unit (ι : T →+* T1) {n0 : ℕ} {v : List ℚ} {w N : ℕ} {D : PointedDatum.{u, u} T} (hD : D.IsDatumWithIdealInKer) {y : T1}
    (hy : IsUnit y) {D1 : PointedDatum.{u, u} T1} (hD1 : D1.IsDatumWithIdealInKer) (ht : IsChartTransform ι n0 v w N D y D1) :
    MoveZigzag D1 (pushNode ι D) := by
  classical
  obtain ⟨hn, h, Dh, -, hc, vc, ci, -, hyp, -, -, Dt, D1', ε, hr, hext, hch, hD1D, hR, hπ, hy'⟩ := ht
  obtain ⟨hDh, hw1, hN1, -, hpk, -, -, hdec, -, -, -, -, hRJ, -, -, -⟩ := hyp
  obtain ⟨h1, hDD, hbr, hR1⟩ := hch
  let Δh := D.Δ.baseChange (algebraMap D.M (Localization.Away h)) Dh
  have hext' : ∀ i f, Dt i (ci.toAdjoinRadicalAway f) = ci.toAdjoinRadicalAway (Δh.derivation i f) := fun i f => hext i f
  let π1 : ci.chartRing →+* T1 := D1.π.comp (ε : ci.chartRing →+* D1.M)
  have hs : IsUnit (π1 ci.radicalInChart) := by
    show IsUnit (D1.π (ε ci.radicalInChart))
    rw [hy']; exact hy
  let πL : ci.AdjoinRadicalAway →+* T1 := IsLocalization.Away.lift (S := ci.AdjoinRadicalAway) ci.radicalInChart hs
  have hL : ∀ m : ci.chartRing, πL (algebraMap ci.chartRing ci.AdjoinRadicalAway m) = π1 m := fun m => IsLocalization.lift_eq _ m
  have hLi : ∀ f : D.M, πL (ci.toAdjoinRadicalAway (algebraMap D.M (Localization.Away h) f)) = ι (D.π f) := by
    intro f
    have e : ci.toAdjoinRadicalAway (algebraMap D.M (Localization.Away h) f) =
        algebraMap ci.chartRing ci.AdjoinRadicalAway (algebraMap (Localization.Away h) ci.chartRing (algebraMap D.M (Localization.Away h) f)) := rfl
    rw [e, hL]
    exact hπ f
  let NL0 : PointedDatum.{u, u} T1 := ⟨ci.AdjoinRadicalAway, LocalizedChart.localizedDatum Δh ci Dt, D.n, πL⟩
  let NL1 : PointedDatum.{u, u} T1 := ⟨ci.AdjoinRadicalAway, ChartDatum.chartDatumLocalized (Δ := Δh) Dt D1' h1, D.n, πL⟩
  have hNL0 : NL0.IsDatumWithIdealInKer := by
    refine ⟨LocalizedChart.isLieDatum_localizedDatum Δh ci Dt hDh hw1 hN1 hext', ?_⟩
    show (D.Δ.ideal.map (algebraMap D.M (Localization.Away h))).map ci.toAdjoinRadicalAway ≤ RingHom.ker πL
    rw [Ideal.map_map, Ideal.map_le_iff_le_comap]
    intro r hr0
    rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply, hLi, RingHom.mem_ker.mp (hD.2 hr0), _root_.map_zero]
  have hNL1 : NL1.IsDatumWithIdealInKer := by
    refine ⟨ChartDatum.isLieDatum_chartDatumLocalized (Δ := Δh) Dt D1' hDh hw1 hN1 hext' h1 hbr, ?_⟩
    show D1'.ideal.map (algebraMap ci.chartRing ci.AdjoinRadicalAway) ≤ RingHom.ker πL
    rw [Ideal.map_le_iff_le_comap]
    intro m hm
    rw [Ideal.mem_comap, RingHom.mem_ker, hL]
    have : ε m ∈ D1.Δ.ideal := by rw [hR]; exact Ideal.mem_map_of_mem _ hm
    exact RingHom.mem_ker.mp (hD1.2 this)

  have m3 : IsBaseChangeMove (pushNode ι D) NL0 := by
    refine ⟨ci.toAdjoinRadicalAway.comp (algebraMap D.M (Localization.Away h)), rfl, 1, by simp, ?_, ?_, ?_, rfl⟩
    · intro i f
      rw [sum_one_matrix_mul]
      show Dt (Fin.cast rfl i) (ci.toAdjoinRadicalAway (algebraMap D.M (Localization.Away h) f)) =
        ci.toAdjoinRadicalAway (algebraMap D.M (Localization.Away h) (D.Δ.derivation i f))
      rw [hext]
      congr 1
      exact hc i f
    · show (D.Δ.ideal.map (algebraMap D.M (Localization.Away h))).map ci.toAdjoinRadicalAway = _
      rw [Ideal.map_map]
      rfl
    · ext f
      exact hLi f
  have m2 : IsBaseChangeMove NL0 NL1 := isBaseChangeMove_baseChange_chartDatum_basisChange (Δ := Δh) Dt D1' h1 hpk hdec hw1 hRJ hR1 D.n πL
  have m1 : IsBaseChangeMove D1 NL1 := isBaseChangeMove_chartDatum_baseChange (Δ := Δh) Dt D1' h1 hDD D1 ε hr hD1D hR πL hL D.n hn.symm
  exact MoveZigzag.head hD1 (Or.inl m1) (MoveZigzag.head hNL1 (Or.inr (Or.inl m2))
    (MoveZigzag.head hNL0 (Or.inr (Or.inl m3)) (MoveZigzag.refl _ (pushNode_ok ι hD))))

theorem zigzag_pushNode_of_isNodeTransform_unit (ι : T →+* T1) {n0 : ℕ} {v : List ℚ} {w N : ℕ} {D : PointedDatum.{u, u} T} (hD : D.IsDatumWithIdealInKer) {y : T1}
    {D1 : PointedDatum.{u, u} T1} (hD1 : D1.IsDatumWithIdealInKer) (hy : IsUnit y) (ht : IsNodeTransform ι n0 v w N D y D1) :
    MoveZigzag D1 (pushNode ι D) := by
  rcases ht with ht | ht
  · exact zigzag_pushNode_of_isChartTransform_unit ι hD hy hD1 ht
  · exact MoveZigzag.head hD1 (Or.inr (Or.inl (isBaseChangeMove_pushNode_of_isRootAdjoinTransform ι ht))) (MoveZigzag.refl _ (pushNode_ok ι hD))

theorem restrictionMoveTransformsJoin_of_unit {T T1 : Type u} [CommRing T] [IsLocalRing T] [CommRing T1] [IsLocalRing T1] (ι : T →+* T1)
    {n0 : ℕ} {v : List ℚ} {w N : ℕ} {D D' : PointedDatum.{u, u} T} (hD : D.IsDatumWithIdealInKer) (hD' : D'.IsDatumWithIdealInKer) (hm : IsRestrictionMove D D')
    {y y' z : T1} (hz : IsUnit z) (hyz : y' = z * y) (hyu : IsUnit y) {D1 D1' : PointedDatum.{u, u} T1} (hD1 : D1.IsDatumWithIdealInKer)
    (hD1' : D1'.IsDatumWithIdealInKer) (ht : IsNodeTransform ι n0 v w N D y D1) (ht' : IsNodeTransform ι n0 v w N D' y' D1') : MoveZigzag D1 D1' := by
  have hyu' : IsUnit y' := by rw [hyz]; exact hz.mul hyu
  exact zigzag_trans' (zigzag_pushNode_of_isNodeTransform_unit ι hD hD1 hyu ht)
    (MoveZigzag.head (pushNode_ok ι hD) (Or.inr (Or.inr (Or.inl (isRestrictionMove_pushNode ι hm))))
      (zigzag_symm' (zigzag_pushNode_of_isNodeTransform_unit ι hD' hD1' hyu' ht')))

end Foliation.AllRanks.Global.Stages

end
