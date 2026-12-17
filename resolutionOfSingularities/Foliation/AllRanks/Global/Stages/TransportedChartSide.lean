import Foliation.AllRanks.Global.Stages.TransportedChartDatum

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

namespace Foliation.AllRanks.Global.Stages

open Resolution Stages Polynomial

theorem isBaseChangeMove_of_ringEquiv {T1 : Type u} [CommRing T1] (D1 : PointedDatum.{u, u} T1) {A B : Type u} [CommRing A] [CommRing B]
    (ε : A ≃+* D1.M) (Dc : DerivationDatum A) (hr : D1.Δ.rank = Dc.rank)
    (hD : ∀ i f, D1.Δ.derivation (Fin.cast hr.symm i) (ε f) = ε (Dc.derivation i f)) (hR : D1.Δ.ideal = Dc.ideal.map (ε : A →+* D1.M))
    (Z : DerivationDatum B) (τ : A →+* B) (h : Z.rank = Dc.rank) (G : Matrix (Fin Dc.rank) (Fin Dc.rank) B) (hG : IsUnit G.det)
    (hact : ∀ i f, Z.derivation (Fin.cast h.symm i) (τ f) = ∑ j, G i j * τ (Dc.derivation j f)) (hZR : Z.ideal = Dc.ideal.map τ)
    (ph : B →+* T1) (hph : ∀ a, ph (τ a) = D1.π (ε a)) (n : ℕ) (hn : n = D1.n) :
    IsBaseChangeMove D1 ⟨B, Z, n, ph⟩ := by
  rcases D1 with ⟨M1, ⟨r1, DD1, c1, R1⟩, n1, π1⟩
  rcases Dc with ⟨rc, DDc, cc, RRc⟩
  rcases Z with ⟨rz, DDz, cz, Rz⟩
  dsimp only at hr h hD hR hact hZR hph hn ⊢
  subst hr
  subst h
  simp only [Fin.cast_eq_self] at hD hact
  refine ⟨τ.comp (ε.symm : M1 →+* A), rfl, G, hG, fun i x => ?_, ?_, ?_, hn⟩
  · simp only [Fin.cast_eq_self, RingHom.comp_apply, RingEquiv.coe_toRingHom]
    rw [hact]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have := hD j (ε.symm x)
    rw [RingEquiv.apply_symm_apply] at this
    rw [this, RingEquiv.symm_apply_apply]
  · have e : (τ.comp (ε.symm : M1 →+* A)).comp (ε : A →+* M1) = τ := by
      ext a
      simp
    rw [hZR, hR, Ideal.map_map, e]
  · ext x
    simp [hph]

theorem eq_of_equivInvariantPair_same_fst {n : ℕ} {a a' : List ℚ} {b : ℕ × List ℚ} (h : EquivInvariantPair (n, a) b) (h' : EquivInvariantPair (n, a') b) :
    a = a' := by
  obtain ⟨k, k', hk, hl⟩ := h
  obtain ⟨l, l', hl', hll⟩ := h'
  dsimp only at hk hl hl' hll
  have e1 : List.replicate l' (1 : ℚ) ++ (List.replicate k (1 : ℚ) ++ a) =
      List.replicate l' (1 : ℚ) ++ (List.replicate k' (1 : ℚ) ++ b.2) := by rw [hl]
  have e2 : List.replicate k' (1 : ℚ) ++ (List.replicate l (1 : ℚ) ++ a') =
      List.replicate k' (1 : ℚ) ++ (List.replicate l' (1 : ℚ) ++ b.2) := by rw [hll]
  simp only [← List.append_assoc, List.replicate_append_replicate] at e1 e2
  have hkl : l' + k = k' + l := by omega
  rw [hkl, add_comm l' k', ← e2] at e1
  exact List.append_cancel_left e1

theorem chartHypotheses_withRadicand_of_mem {A : Type u} [CommRing A] {r : ℕ} (c : BlowupChartData A r) (Δ : DerivationDatum A) (hr : Δ.rank = r) (v : List ℚ)
    (h : c.ChartHypotheses Δ hr v) (F' : A) (hF : F' ∈ c.reesIdeal c.exponent) : ({c with radicand := F'} : BlowupChartData A r).ChartHypotheses Δ hr v := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, -, a12, a13, a14, a15, a16⟩ := h
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, hF, a12, a13, a14, a15, a16⟩

section side

variable {M L : Type u} [CommRing M] [CommRing L] {r : ℕ} (ci : BlowupChartData M r) (lam : M →+* L)
    (x'' : Fin ci.numContacts → L) (Y'' : Fin ci.numContacts → Fin r → L) (β'' : Fin ci.complementRank → Fin r → L) (SJ'' : List (L × ℕ))

theorem exists_transported_chart_isBaseChangeMove {T1 : Type u} [CommRing T1] [IsDomain T1] (Δ : DerivationDatum M) (ΔL : DerivationDatum L) (hr : Δ.rank = r)
    (hrL : ΔL.rank = r) (gL : Matrix (Fin r) (Fin r) L) (hgL : IsUnit gL.det)
    (hact : ∀ i a, ΔL.derivation (Fin.cast hrL.symm i) (lam a) = ∑ j, gL i j * lam (Δ.derivation (Fin.cast hr.symm j) a))
    (hR : ΔL.ideal = Δ.ideal.map lam) (vc : List ℚ) (hci : ci.ChartHypotheses Δ hr vc)
    (hch : (transportedChartData ci lam x'' Y'' β'' SJ'').ChartHypotheses ΔL hrL vc) (hJ : ∀ e, (ci.reesIdeal e).map lam = (transportedChartData ci lam x'' Y'' β'' SJ'').reesIdeal e)
    (πL : L →+* T1) (hπR : ∀ f ∈ ΔL.ideal, πL f = 0)
    (D1 : PointedDatum.{u, u} T1) (ε : ci.chartRing ≃+* D1.M) (Dt : Fin r → IntDerivation ci.AdjoinRadicalAway) (hDt : ci.IsActionExtension Δ hr Dt)
    (Dc : DerivationDatum ci.chartRing) (hDc : ci.IsChartDatum Δ hr Dt Dc) (hrε : D1.Δ.rank = Dc.rank)
    (hDε : ∀ i f, D1.Δ.derivation (Fin.cast hrε.symm i) (ε f) = ε (Dc.derivation i f))
    (hRε : D1.Δ.ideal = Dc.ideal.map (ε : ci.chartRing →+* D1.M))
    (hπ : ∀ f, πL (lam f) = D1.π (ε (algebraMap M ci.chartRing f))) (y : T1) (hy : y ≠ 0)
    (hs : D1.π (ε ci.radicalInChart) = y) :
    ∃ (Dth : Fin r → IntDerivation (transportedChartData ci lam x'' Y'' β'' SJ'').AdjoinRadicalAway) (Z : DerivationDatum (transportedChartData ci lam x'' Y'' β'' SJ'').chartRing) (ph : (transportedChartData ci lam x'' Y'' β'' SJ'').chartRing →+* T1),
      (transportedChartData ci lam x'' Y'' β'' SJ'').IsActionExtension ΔL hrL Dth ∧ (transportedChartData ci lam x'' Y'' β'' SJ'').IsChartDatum ΔL hrL Dth Z ∧
      (∀ f, ph (algebraMap L _ f) = πL f) ∧ ph (transportedChartData ci lam x'' Y'' β'' SJ'').radicalInChart = y ∧
      (⟨_, Z, D1.n, ph⟩ : PointedDatum.{u, u} T1).IsDatumWithIdealInKer ∧ IsBaseChangeMove D1 ⟨_, Z, D1.n, ph⟩ := by
  obtain ⟨⟨Dth, hDth⟩, -, -⟩ := AnyUniverse.fieldsExtendUniquelyToChart ΔL hrL _ vc hch
  obtain ⟨⟨Z, hZ, hZd⟩, -⟩ := AnyUniverse.blowupChartIsDatum ΔL hrL _ vc hch Dth hDth
  let p1 : ci.chartRing →+* T1 := D1.π.comp (ε : ci.chartRing →+* D1.M)
  have hs0 : p1 ci.radicalInChart ≠ 0 := by
    show D1.π (ε ci.radicalInChart) ≠ 0
    rw [hs]
    exact hy
  obtain ⟨ph, hph1, hphL, hphs⟩ := exists_transportedChartRing_map_extending ci lam x'' Y'' β'' SJ'' Δ ΔL hr hrL vc hci hch hJ p1 πL hπ hs0
  obtain ⟨hZr, G, hG, hGact, hZR⟩ := transported_chartDatum_isBaseChange ci lam x'' Y'' β'' SJ'' Δ ΔL hr hrL gL hgL hact hR vc hci hch hJ
    Dt hDt Dc hDc Dth hDth Z hZ
  have hphy : ph (transportedChartData ci lam x'' Y'' β'' SJ'').radicalInChart = y := hphs.trans hs
  refine ⟨Dth, Z, ph, hDth, hZ, hphL, hphy, ⟨hZd, ?_⟩, ?_⟩
  · obtain ⟨-, -, -, hZR'⟩ := hZ
    show Z.ideal ≤ RingHom.ker ph
    rw [hZR']
    apply chartIdeal_le_ker _ ΔL ph (by rw [hphy]; exact hy)
    intro f hf
    rw [hphL]
    exact hπR f hf
  · exact isBaseChangeMove_of_ringEquiv D1 ε Dc hrε hDε hRε Z _ hZr G hG hGact hZR ph (fun a => hph1 a) D1.n rfl

end side

end Foliation.AllRanks.Global.Stages

end
