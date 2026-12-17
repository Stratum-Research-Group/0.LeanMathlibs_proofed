import Foliation.AllRanks.Global.Stages.ChartRowsTransport

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

namespace Foliation.AllRanks.Global.Stages

open Resolution Stages Polynomial

section chOf5

variable {M L : Type u} [CommRing M] [CommRing L] {r : ℕ} (ci : BlowupChartData M r) (lam : M →+* L)
    (x'' : Fin ci.numContacts → L) (Y'' : Fin ci.numContacts → Fin r → L) (β'' : Fin ci.complementRank → Fin r → L) (SJ'' : List (L × ℕ))

theorem transportedAdjoinRadicalMap_chartRowScale (j : Fin (ci.numContacts + ci.complementRank)) : transportedAdjoinRadicalMap ci lam x'' Y'' β'' SJ'' (chartRowScale ci j) = chartRowScale (transportedChartData ci lam x'' Y'' β'' SJ'') j := by
  refine Fin.addCases (fun l => ?_) (fun t => ?_) j
  · unfold chartRowScale
    rw [Fin.addCases_left, Fin.addCases_left, _root_.map_pow, transportedAdjoinRadicalMap_radical]
  · unfold chartRowScale
    rw [Fin.addCases_right, Fin.addCases_right, _root_.map_one]

theorem finset_sum_fin_cast {X : Type*} [AddCommMonoid X] {n m : ℕ} (h : n = m) (F : Fin m → X) :
    ∑ j : Fin n, F (Fin.cast h j) = ∑ j, F j := by
  subst h
  simp

theorem radical_pow_mul_mul_radicalInv_pow_add (a d : ℕ) (X : (transportedChartData ci lam x'' Y'' β'' SJ'').AdjoinRadicalAway) : (transportedChartData ci lam x'' Y'' β'' SJ'').radical ^ a * X * (transportedChartData ci lam x'' Y'' β'' SJ'').radicalInv ^ (a + d) = X * (transportedChartData ci lam x'' Y'' β'' SJ'').radicalInv ^ d := by
  have e : (transportedChartData ci lam x'' Y'' β'' SJ'').radical ^ a * (transportedChartData ci lam x'' Y'' β'' SJ'').radicalInv ^ a = 1 := by rw [← mul_pow, BlowupChartGenerators.radical_mul_radicalInv, one_pow]
  calc (transportedChartData ci lam x'' Y'' β'' SJ'').radical ^ a * X * (transportedChartData ci lam x'' Y'' β'' SJ'').radicalInv ^ (a + d) = X * (transportedChartData ci lam x'' Y'' β'' SJ'').radicalInv ^ d * ((transportedChartData ci lam x'' Y'' β'' SJ'').radical ^ a * (transportedChartData ci lam x'' Y'' β'' SJ'').radicalInv ^ a) := by
        rw [pow_add]; ring
    _ = X * (transportedChartData ci lam x'' Y'' β'' SJ'').radicalInv ^ d := by rw [e, mul_one]

theorem radical_pow_add_mul_mul_radicalInv_pow (b d : ℕ) (X : (transportedChartData ci lam x'' Y'' β'' SJ'').AdjoinRadicalAway) : (transportedChartData ci lam x'' Y'' β'' SJ'').radical ^ (b + d) * X * (transportedChartData ci lam x'' Y'' β'' SJ'').radicalInv ^ b = (transportedChartData ci lam x'' Y'' β'' SJ'').radical ^ d * X := by
  have e : (transportedChartData ci lam x'' Y'' β'' SJ'').radical ^ b * (transportedChartData ci lam x'' Y'' β'' SJ'').radicalInv ^ b = 1 := by rw [← mul_pow, BlowupChartGenerators.radical_mul_radicalInv, one_pow]
  calc (transportedChartData ci lam x'' Y'' β'' SJ'').radical ^ (b + d) * X * (transportedChartData ci lam x'' Y'' β'' SJ'').radicalInv ^ b = (transportedChartData ci lam x'' Y'' β'' SJ'').radical ^ d * X * ((transportedChartData ci lam x'' Y'' β'' SJ'').radical ^ b * (transportedChartData ci lam x'' Y'' β'' SJ'').radicalInv ^ b) := by
        rw [pow_add]; ring
    _ = (transportedChartData ci lam x'' Y'' β'' SJ'').radical ^ d * X := by rw [e, mul_one]

theorem transported_chartDatum_isBaseChange (Δ : DerivationDatum M) (ΔL : DerivationDatum L) (hr : Δ.rank = r) (hrL : ΔL.rank = r)
    (gL : Matrix (Fin r) (Fin r) L) (hgL : IsUnit gL.det)
    (hact : ∀ i a, ΔL.derivation (Fin.cast hrL.symm i) (lam a) = ∑ j, gL i j * lam (Δ.derivation (Fin.cast hr.symm j) a))
    (hR : ΔL.ideal = Δ.ideal.map lam) (vc : List ℚ) (hci : ci.ChartHypotheses Δ hr vc)
    (hch : (transportedChartData ci lam x'' Y'' β'' SJ'').ChartHypotheses ΔL hrL vc)
    (hJ : ∀ e, (ci.reesIdeal e).map lam = (transportedChartData ci lam x'' Y'' β'' SJ'').reesIdeal e)
    (Dt : Fin r → IntDerivation ci.AdjoinRadicalAway) (hDt : ci.IsActionExtension Δ hr Dt) (D1 : DerivationDatum ci.chartRing) (hD1 : ci.IsChartDatum Δ hr Dt D1)
    (Dth : Fin r → IntDerivation (transportedChartData ci lam x'' Y'' β'' SJ'').AdjoinRadicalAway) (hDth : (transportedChartData ci lam x'' Y'' β'' SJ'').IsActionExtension ΔL hrL Dth)
    (Z : DerivationDatum (transportedChartData ci lam x'' Y'' β'' SJ'').chartRing)
    (hZ : (transportedChartData ci lam x'' Y'' β'' SJ'').IsChartDatum ΔL hrL Dth Z) :
    ∃ (h : Z.rank = D1.rank) (G : Matrix (Fin D1.rank) (Fin D1.rank) (transportedChartData ci lam x'' Y'' β'' SJ'').chartRing), IsUnit G.det ∧
      (∀ i f, Z.derivation (Fin.cast h.symm i) (transportedChartRingMap ci lam x'' Y'' β'' SJ'' hci.2.1 (fun e => (hJ e).le) f) =
        ∑ j, G i j * transportedChartRingMap ci lam x'' Y'' β'' SJ'' hci.2.1 (fun e => (hJ e).le) (D1.derivation j f)) ∧
      Z.ideal = D1.ideal.map (transportedChartRingMap ci lam x'' Y'' β'' SJ'' hci.2.1 (fun e => (hJ e).le)) := by
  classical
  subst hr
  rcases ΔL with ⟨rL, DL, cLc, RL⟩
  obtain rfl : rL = Δ.rank := hrL
  have hw : 1 ≤ ci.denominator := hci.2.1
  have hN : 1 ≤ ci.exponent := hci.2.2.1
  have hpk : ci.numContacts + ci.complementRank = Δ.rank := hci.2.2.2.2.1
  have hact' : ∀ i a, DL i (lam a) = ∑ j, gL i j * lam (Δ.derivation j a) := fun i a => by simpa using hact i a
  have hDt' : ∀ i f, Dt i (ci.toAdjoinRadicalAway f) = ci.toAdjoinRadicalAway (Δ.derivation i f) := fun i f => by simpa using hDt i f
  have hDth' : ∀ i f, Dth i ((transportedChartData ci lam x'' Y'' β'' SJ'').toAdjoinRadicalAway f) = (transportedChartData ci lam x'' Y'' β'' SJ'').toAdjoinRadicalAway (DL i f) := fun i f => by simpa using hDth i f
  obtain ⟨h1, hD1D, -, hD1R⟩ := hD1
  obtain ⟨hZ1, hZD, -, hZR⟩ := hZ
  have hwN0 : ci.denominator * ci.exponent ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hwN : IsUnit ((ci.denominator * ci.exponent : ℕ) : (transportedChartData ci lam x'' Y'' β'' SJ'').AdjoinRadicalAway) := by
    have := (hch.1.2.1 _ hwN0).map (algebraMap L (transportedChartData ci lam x'' Y'' β'' SJ'').AdjoinRadicalAway)
    rwa [_root_.map_natCast] at this
  have hext := transported_derivations_eq_sum_on_image ci lam x'' Y'' β'' SJ'' Δ.derivation DL gL hact' Dt hDt' Dth hDth' hwN
    (Nat.one_le_iff_ne_zero.mpr hwN0)

  have hspanM : ∀ i : Fin Δ.rank, ∃ V : Fin (ci.numContacts + ci.complementRank) → M, Pi.single i 1 = ∑ j, V j • chartRows ci j :=
    fun i => chartRows_span_of_chartHypotheses ci hci (Pi.single i 1)
  choose Qp hQp using fun i => transportedRows_span lam gL hgL (chartRows ci) hspanM (chartRows (transportedChartData ci lam x'' Y'' β'' SJ'') i)

  have hdual : ∀ (m : Fin ci.numContacts) (j : Fin (ci.numContacts + ci.complementRank)),
      ∑ mm, chartRows ci j mm * Δ.derivation mm (ci.contact m) = if j = Fin.castAdd ci.complementRank m then 1 else 0 := by
    intro m j
    refine Fin.addCases (fun l => ?_) (fun t => ?_) j
    · rw [chartRows_castAdd]
      have := hci.2.2.2.2.2.1 l m
      simp only [Fin.castAdd_inj]
      exact this
    · rw [chartRows_natAdd]
      have := hci.2.2.2.2.2.2.1 t m
      have hne : Fin.natAdd ci.numContacts t ≠ Fin.castAdd ci.complementRank m := by
        intro h
        have := congrArg Fin.val h
        simp at this
        have := m.isLt
        omega
      rw [if_neg hne]
      exact this
  have hpair : ∀ i m, Qp i (Fin.castAdd ci.complementRank m) = ∑ k, chartRows (transportedChartData ci lam x'' Y'' β'' SJ'') i k * DL k (lam (ci.contact m)) := by
    intro i m
    have := transportedRow_coeff_of_dual lam Δ.derivation DL gL hgL hact' (chartRows ci) (ci.contact m) _ (hdual m) (Qp i)
    rw [← hQp i] at this
    exact this.symm
  have hxJ : ∀ m, lam (ci.contact m) ∈ (transportedChartData ci lam x'' Y'' β'' SJ'').reesIdeal (1 / ci.invariant m) := fun m => by
    rw [← hJ]
    exact Ideal.mem_map_of_mem lam (hci.2.2.2.2.2.2.2.2.2.2.2.1 m)
  have hdeg : ∀ i m, Qp i (Fin.castAdd ci.complementRank m) ∈ (transportedChartData ci lam x'' Y'' β'' SJ'').reesIdeal (1 / ci.invariant m - chartRowDegree ci i) := by
    intro i m
    rw [hpair]
    exact chartRows_hasDegree ⟨Δ.rank, DL, cLc, RL⟩ (transportedChartData ci lam x'' Y'' β'' SJ'') hch i _ _ (hxJ m)
  have hwa : ∀ l, (ci.scaledWeight l : ℚ) / ci.denominator = 1 / ci.invariant l := by
    intro l
    have hw0 : (ci.denominator : ℚ) ≠ 0 := by exact_mod_cast (show ci.denominator ≠ 0 by omega)
    rw [hci.2.2.2.2.2.2.2.2.1 l, div_div, mul_comm, ← div_div, div_self hw0]

  have hent : ∀ i j, chartRowScale (transportedChartData ci lam x'' Y'' β'' SJ'') i * (transportedChartData ci lam x'' Y'' β'' SJ'').toAdjoinRadicalAway (Qp i j) * chartRowScaleInv (transportedChartData ci lam x'' Y'' β'' SJ'') j ∈ (transportedChartData ci lam x'' Y'' β'' SJ'').chartRing := by
    intro i j
    refine Fin.addCases (fun m => ?_) (fun t' => ?_) j
    · have hd := hdeg i m
      have hS : chartRowScaleInv (transportedChartData ci lam x'' Y'' β'' SJ'') (Fin.castAdd ci.complementRank m) = (transportedChartData ci lam x'' Y'' β'' SJ'').radicalInv ^ ci.scaledWeight m := by
        unfold chartRowScaleInv; rw [Fin.addCases_left]
      rw [hS]
      revert hd
      refine Fin.addCases (fun l => ?_) (fun t => ?_) i
      · intro hd
        have hS' : chartRowScale (transportedChartData ci lam x'' Y'' β'' SJ'') (Fin.castAdd ci.complementRank l) = (transportedChartData ci lam x'' Y'' β'' SJ'').radical ^ ci.scaledWeight l := by
          unfold chartRowScale; rw [Fin.addCases_left]
        have hd' : chartRowDegree ci (Fin.castAdd ci.complementRank l) = 1 / ci.invariant l := by
          unfold chartRowDegree; rw [Fin.addCases_left]
        rw [hS']
        rw [hd'] at hd
        rcases le_or_gt (ci.scaledWeight l) (ci.scaledWeight m) with hlm | hlm
        · obtain ⟨d, hd2⟩ := Nat.exists_eq_add_of_le hlm
          rw [hd2, radical_pow_mul_mul_radicalInv_pow_add]
          refine BlowupChartGenerators.ι_mul_radicalInv_pow_mem_of_mem_Jr (transportedChartData ci lam x'' Y'' β'' SJ'') hw d _ ?_
          have e : ((d : ℕ) : ℚ) / (ci.denominator : ℚ) = 1 / ci.invariant m - 1 / ci.invariant l := by
            rw [← hwa m, ← hwa l, hd2]
            push_cast
            ring
          show _ ∈ (transportedChartData ci lam x'' Y'' β'' SJ'').reesIdeal (((d : ℕ) : ℚ) / (ci.denominator : ℚ))
          rw [e]
          exact hd
        · obtain ⟨d, hd2⟩ := Nat.exists_eq_add_of_le hlm.le
          rw [hd2, radical_pow_add_mul_mul_radicalInv_pow]
          exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (BlowupChartData.radical_mem_chartRing _) _) (Subalgebra.algebraMap_mem _ _)
      · intro hd
        have hS' : chartRowScale (transportedChartData ci lam x'' Y'' β'' SJ'') (Fin.natAdd ci.numContacts t) = 1 := by
          unfold chartRowScale; rw [Fin.addCases_right]
        have hd' : chartRowDegree ci (Fin.natAdd ci.numContacts t) = 0 := by
          unfold chartRowDegree; rw [Fin.addCases_right]
        rw [hS', one_mul]
        rw [hd', sub_zero] at hd
        refine BlowupChartGenerators.ι_mul_radicalInv_pow_mem_of_mem_Jr (transportedChartData ci lam x'' Y'' β'' SJ'') hw (ci.scaledWeight m) _ ?_
        show _ ∈ (transportedChartData ci lam x'' Y'' β'' SJ'').reesIdeal (((ci.scaledWeight m : ℕ) : ℚ) / (ci.denominator : ℚ))
        rw [hwa m]
        exact hd
    · have hS : chartRowScaleInv (transportedChartData ci lam x'' Y'' β'' SJ'') (Fin.natAdd ci.numContacts t') = 1 := by
        unfold chartRowScaleInv; rw [Fin.addCases_right]
      rw [hS, mul_one]
      exact Subalgebra.mul_mem _ (chartRowScale_mem_chartRing (transportedChartData ci lam x'' Y'' β'' SJ'') i) (Subalgebra.algebraMap_mem _ _)
  let G0 : Matrix (Fin (ci.numContacts + ci.complementRank)) (Fin (ci.numContacts + ci.complementRank)) (transportedChartData ci lam x'' Y'' β'' SJ'').chartRing := fun i j => ⟨_, hent i j⟩
  have h : Z.rank = D1.rank := hZ1.trans h1.symm
  refine ⟨h, G0.submatrix (Fin.cast h1) (Fin.cast h1), ?_, ?_, ?_⟩
  ·
    have hsq : (G0.submatrix (Fin.cast h1) (Fin.cast h1)).det = G0.det :=
      Matrix.det_submatrix_equiv_self (finCongr h1) G0
    rw [hsq]
    let QpM : Matrix (Fin (ci.numContacts + ci.complementRank)) (Fin (ci.numContacts + ci.complementRank)) L := Matrix.of Qp
    let U : Matrix (Fin (ci.numContacts + ci.complementRank)) (Fin Δ.rank) L := Matrix.of (transportedRow lam gL (chartRows ci))
    have hQU : chartRows (transportedChartData ci lam x'' Y'' β'' SJ'') = QpM * U := by
      ext i k
      rw [hQp i, Finset.sum_apply, Matrix.mul_apply]
      simp [QpM, U]
    have hdetC : IsUnit ((chartRows (transportedChartData ci lam x'' Y'' β'' SJ'')).submatrix id (Fin.cast hpk)).det :=
      isUnit_det_of_rows_span hpk (chartRows (transportedChartData ci lam x'' Y'' β'' SJ'')) (fun i => chartRows_span_of_chartHypotheses (transportedChartData ci lam x'' Y'' β'' SJ'') hch (Pi.single i 1))
    have hmulsq : (chartRows (transportedChartData ci lam x'' Y'' β'' SJ'')).submatrix id (Fin.cast hpk) = QpM * U.submatrix id (Fin.cast hpk) := by
      rw [hQU]
      ext i j
      simp [Matrix.mul_apply]
    rw [hmulsq, Matrix.det_mul] at hdetC
    have hQpu : IsUnit QpM.det := isUnit_of_mul_isUnit_left hdetC
    have hG0 : ((G0.det : (transportedChartData ci lam x'' Y'' β'' SJ'').chartRing) : (transportedChartData ci lam x'' Y'' β'' SJ'').AdjoinRadicalAway) = (transportedChartData ci lam x'' Y'' β'' SJ'').toAdjoinRadicalAway QpM.det := by
      have hdm := RingHom.map_det ((transportedChartData ci lam x'' Y'' β'' SJ'').chartRing.val.toRingHom) G0
      have e0 : ((G0.det : (transportedChartData ci lam x'' Y'' β'' SJ'').chartRing) : (transportedChartData ci lam x'' Y'' β'' SJ'').AdjoinRadicalAway) = (transportedChartData ci lam x'' Y'' β'' SJ'').chartRing.val.toRingHom G0.det := rfl
      rw [e0, hdm]
      have e : RingHom.mapMatrix ((transportedChartData ci lam x'' Y'' β'' SJ'').chartRing.val.toRingHom) G0 =
          Matrix.diagonal (chartRowScale (transportedChartData ci lam x'' Y'' β'' SJ'')) * RingHom.mapMatrix (transportedChartData ci lam x'' Y'' β'' SJ'').toAdjoinRadicalAway QpM * Matrix.diagonal (chartRowScaleInv (transportedChartData ci lam x'' Y'' β'' SJ'')) := by
        ext i j
        simp [G0, QpM, Matrix.diagonal_mul, Matrix.mul_diagonal]
      rw [e, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, ← RingHom.map_det]
      have e2 : (∏ i, chartRowScale (transportedChartData ci lam x'' Y'' β'' SJ'') i) * (∏ i, chartRowScaleInv (transportedChartData ci lam x'' Y'' β'' SJ'') i) = 1 := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one (fun i _ => chartRowScale_mul_chartRowScaleInv (transportedChartData ci lam x'' Y'' β'' SJ'') i)
      calc (∏ i, chartRowScale (transportedChartData ci lam x'' Y'' β'' SJ'') i) * (transportedChartData ci lam x'' Y'' β'' SJ'').toAdjoinRadicalAway QpM.det * ∏ i, chartRowScaleInv (transportedChartData ci lam x'' Y'' β'' SJ'') i =
          (transportedChartData ci lam x'' Y'' β'' SJ'').toAdjoinRadicalAway QpM.det * ((∏ i, chartRowScale (transportedChartData ci lam x'' Y'' β'' SJ'') i) * ∏ i, chartRowScaleInv (transportedChartData ci lam x'' Y'' β'' SJ'') i) := by ring
        _ = (transportedChartData ci lam x'' Y'' β'' SJ'').toAdjoinRadicalAway QpM.det := by rw [e2, mul_one]
    have e3 : G0.det = algebraMap L (transportedChartData ci lam x'' Y'' β'' SJ'').chartRing QpM.det := Subtype.ext (by rw [hG0]; rfl)
    rw [e3]
    exact hQpu.map _
  ·
    intro i f
    apply Subtype.ext
    rw [hZD]
    have hcast : Fin.cast hZ1 (Fin.cast h.symm i) = Fin.cast h1 i := Fin.ext rfl
    rw [hcast]
    have eL : (transportedChartData ci lam x'' Y'' β'' SJ'').actionLocal Dth ((transportedChartData ci lam x'' Y'' β'' SJ'').chartBasis (Fin.cast h1 i)) (transportedAdjoinRadicalMap ci lam x'' Y'' β'' SJ'' (f : ci.AdjoinRadicalAway)) =
        ∑ k, (chartRowScale (transportedChartData ci lam x'' Y'' β'' SJ'') (Fin.cast h1 i) * (transportedChartData ci lam x'' Y'' β'' SJ'').toAdjoinRadicalAway (∑ m, chartRows (transportedChartData ci lam x'' Y'' β'' SJ'') (Fin.cast h1 i) m * gL m k)) *
          transportedAdjoinRadicalMap ci lam x'' Y'' β'' SJ'' (Dt k f) := by
      unfold BlowupChartData.actionLocal
      simp only [hext, chartBasis_eq_chartRowScale_mul, _root_.map_sum, _root_.map_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun m _ => by ring))
    have eR : ∀ jj, transportedAdjoinRadicalMap ci lam x'' Y'' β'' SJ'' (ci.actionLocal Dt (ci.chartBasis jj) (f : ci.AdjoinRadicalAway)) =
        ∑ k, chartRowScale (transportedChartData ci lam x'' Y'' β'' SJ'') jj * (transportedChartData ci lam x'' Y'' β'' SJ'').toAdjoinRadicalAway (lam (chartRows ci jj k)) * transportedAdjoinRadicalMap ci lam x'' Y'' β'' SJ'' (Dt k f) := by
      intro jj
      unfold BlowupChartData.actionLocal
      simp only [_root_.map_sum, _root_.map_mul, chartBasis_eq_chartRowScale_mul, transportedAdjoinRadicalMap_chartRowScale, transportedAdjoinRadicalMap_algebraMap]
    let F : Fin (ci.numContacts + ci.complementRank) → (transportedChartData ci lam x'' Y'' β'' SJ'').AdjoinRadicalAway := fun jj =>
      chartRowScale (transportedChartData ci lam x'' Y'' β'' SJ'') (Fin.cast h1 i) * (transportedChartData ci lam x'' Y'' β'' SJ'').toAdjoinRadicalAway (Qp (Fin.cast h1 i) jj) * chartRowScaleInv (transportedChartData ci lam x'' Y'' β'' SJ'') jj *
        ∑ k, chartRowScale (transportedChartData ci lam x'' Y'' β'' SJ'') jj * (transportedChartData ci lam x'' Y'' β'' SJ'').toAdjoinRadicalAway (lam (chartRows ci jj k)) * transportedAdjoinRadicalMap ci lam x'' Y'' β'' SJ'' (Dt k f)
    have eG : ∀ j, (((G0.submatrix (Fin.cast h1) (Fin.cast h1)) i j * transportedChartRingMap ci lam x'' Y'' β'' SJ'' hci.2.1 (fun e => (hJ e).le) (D1.derivation j f) : (transportedChartData ci lam x'' Y'' β'' SJ'').chartRing) :
        (transportedChartData ci lam x'' Y'' β'' SJ'').AdjoinRadicalAway) = F (Fin.cast h1 j) := by
      intro j
      rw [Subalgebra.coe_mul]
      show _ * transportedAdjoinRadicalMap ci lam x'' Y'' β'' SJ'' ((D1.derivation j f : ci.chartRing) : ci.AdjoinRadicalAway) = _
      rw [hD1D, eR]
      rfl
    show (transportedChartData ci lam x'' Y'' β'' SJ'').actionLocal Dth ((transportedChartData ci lam x'' Y'' β'' SJ'').chartBasis (Fin.cast h1 i)) (transportedAdjoinRadicalMap ci lam x'' Y'' β'' SJ'' (f : ci.AdjoinRadicalAway)) = _
    rw [eL, AddSubmonoidClass.coe_finsetSum]
    simp only [eG]
    rw [finset_sum_fin_cast h1 F]
    simp only [F, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [transportedRows_coeff_identity lam gL hgL (chartRows ci) (chartRows (transportedChartData ci lam x'' Y'' β'' SJ'')) Qp hQp (Fin.cast h1 i) k, _root_.map_sum, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl (fun jj _ => ?_)
    rw [_root_.map_mul]
    have := chartRowScale_mul_chartRowScaleInv (transportedChartData ci lam x'' Y'' β'' SJ'') jj
    linear_combination (-(chartRowScale (transportedChartData ci lam x'' Y'' β'' SJ'') (Fin.cast h1 i) * (transportedChartData ci lam x'' Y'' β'' SJ'').toAdjoinRadicalAway (Qp (Fin.cast h1 i) jj) *
      (transportedChartData ci lam x'' Y'' β'' SJ'').toAdjoinRadicalAway (lam (chartRows ci jj k)) * transportedAdjoinRadicalMap ci lam x'' Y'' β'' SJ'' (Dt k f))) * this
  ·
    rw [hZR, hD1R]
    exact transported_chartIdeal_eq_map ci lam x'' Y'' β'' SJ'' Δ ⟨Δ.rank, DL, cLc, RL⟩ rfl vc hci (fun e => (hJ e).le) hR (chartHypotheses_rel_mem_reesIdeal_one hch)

end chOf5

end Foliation.AllRanks.Global.Stages

end
