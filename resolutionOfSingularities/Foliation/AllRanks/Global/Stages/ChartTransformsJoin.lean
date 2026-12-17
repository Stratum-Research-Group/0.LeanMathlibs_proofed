import Foliation.AllRanks.Global.Stages.TransportedChartSide
import Foliation.AllRanks.Global.Stages.SameDatumTwoRadicands

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

namespace Foliation.AllRanks.Global.Stages

open Resolution Stages Polynomial

private theorem zigzag_trans_pDatum {T : Type u} [CommRing T] {A B C : PointedDatum.{u, u} T} (h1 : MoveZigzag A B)
    (h2 : MoveZigzag B C) : MoveZigzag A C := by
  induction h1 with
  | refl _ _ => exact h2
  | head hok hm _ ih => exact MoveZigzag.head hok hm (ih h2)

set_option maxHeartbeats 10000000 in
theorem moveZigzag_of_chartTransforms_of_baseChangeMove {T T1 : Type u} [CommRing T] [IsLocalRing T] [CommRing T1] [IsDomain T1] [IsLocalRing T1]
    (ι : T →+* T1) (n0 : ℕ) (v : List ℚ) (w N : ℕ)
    (D D' : PointedDatum.{u, u} T) (hD : D.IsDatumWithIdealInKer) (hD' : D'.IsDatumWithIdealInKer) (hm : IsBaseChangeMove D D')
    (y y' z : T1) (hz : IsUnit z) (hyz : y' = z * y) (hy : y ≠ 0)
    (D1 D1' : PointedDatum.{u, u} T1) (hD1 : D1.IsDatumWithIdealInKer) (hD1' : D1'.IsDatumWithIdealInKer)
    (ht : IsChartTransform ι n0 v w N D y D1) (ht' : IsChartTransform ι n0 v w N D' y' D1') : MoveZigzag D1 D1' := by
  classical
  rcases D' with ⟨M', ⟨r', DD', c', R'⟩, n', π'⟩
  obtain ⟨σ, hrr, g, hg, hgact, hgR, hgπ, hgn⟩ := hm
  dsimp only at hrr hgact hgR hgπ hgn
  subst hrr
  obtain ⟨hn1, h, Dh, hhU, hDh, vc, ci, hvc, hci, hcw, hcN, Dt, Dc, ε, hrε, hDt, hDc, hDε, hRε, hπε, hsε⟩ := ht
  obtain ⟨hn1', h', Dh', hhU', hDh', vc', ci', hvc', hci', hcw', hcN', Dt', Dc', ε', hrε', hDt', hDc', hDε', hRε',
    hπε', hsε'⟩ := ht'

  have hvv : vc' = vc := by
    have e : EquivInvariantPair (n', vc') (n0, v) := hvc'
    rw [hgn] at e
    exact eq_of_equivInvariantPair_same_fst e hvc
  rw [hvv] at hci'

  obtain ⟨p', k', a', x', Y', β', w', N', wa', SJ', F'⟩ := ci'
  have hva : vc = List.ofFn ci.invariant := hci.2.2.2.1
  have hva' : vc = List.ofFn a' := hci'.2.2.2.1
  have hp : p' = ci.numContacts := by
    have e := congrArg List.length (hva'.symm.trans hva)
    simpa using e
  subst hp
  have ha : a' = ci.invariant := List.ofFn_injective (hva'.symm.trans hva)
  subst ha
  have hw : w' = ci.denominator := hcw'.trans hcw.symm
  subst hw
  have hN : N' = ci.exponent := hcN'.trans hcN.symm
  subst hN
  have hwa : wa' = ci.scaledWeight := by
    funext l
    have e1 : (wa' l : ℚ) = ci.denominator / ci.invariant l := hci'.2.2.2.2.2.2.2.2.1 l
    have e2 : (ci.scaledWeight l : ℚ) = ci.denominator / ci.invariant l := hci.2.2.2.2.2.2.2.2.1 l
    exact_mod_cast e1.trans e2.symm
  subst hwa
  have hk : k' = ci.complementRank := by
    have e1 : ci.numContacts + k' = D.Δ.rank := hci'.2.2.2.2.1
    have e2 : ci.numContacts + ci.complementRank = D.Δ.rank := hci.2.2.2.2.1
    omega
  subst hk
  simp only [Fin.cast_eq_self] at hgact

  let Δh : DerivationDatum (Localization.Away h) := D.Δ.baseChange (algebraMap D.M (Localization.Away h)) Dh
  let Δ' : DerivationDatum M' := ⟨D.Δ.rank, DD', c', R'⟩
  let Δh' : DerivationDatum (Localization.Away h') := Δ'.baseChange (algebraMap M' (Localization.Away h')) Dh'
  let ci'c : BlowupChartData (Localization.Away h') D.Δ.rank := ⟨ci.numContacts, ci.complementRank, ci.invariant, x', Y', β', ci.denominator, ci.exponent, ci.scaledWeight, SJ', F'⟩
  have hΔh : Δh.IsLieDatum := hci.1
  have hΔh' : Δh'.IsLieDatum := hci'.1
  have hDh'' : ∀ i f, Dh' i (algebraMap M' (Localization.Away h') f) = algebraMap M' _ (DD' i f) := hDh'

  let s0 : Localization.Away h' := algebraMap M' (Localization.Away h') (σ h)
  let κ : Localization.Away h' →+* Localization.Away s0 := algebraMap _ _
  let θ' : M' →+* Localization.Away s0 := κ.comp (algebraMap M' (Localization.Away h'))
  let θ : D.M →+* Localization.Away s0 := θ'.comp σ
  have hθU : IsUnit (θ h) := IsLocalization.Away.algebraMap_isUnit s0
  let lam : Localization.Away h →+* Localization.Away s0 := IsLocalization.Away.lift h hθU
  have hlam : ∀ a, lam (algebraMap D.M _ a) = θ a := fun a => IsLocalization.Away.lift_eq h hθU a

  choose DL hDL using fun i => Foliation.AllRanks.Global.Stages.RootAdjoinedRingAway.exists_intDerivation_localizationAway s0 (Dh' i)
  have hcompat : Δh'.CompatibleDerivations κ DL := fun i f => hDL i f
  have hNL : IsNoetherianRing (Localization.Away s0) := by
    have : IsNoetherianRing (Localization.Away h') := hΔh'.1
    exact IsLocalization.isNoetherianRing (Submonoid.powers s0) _ inferInstance
  have hextL : ∀ E : IntDerivation (Localization.Away s0), (∀ m, E (κ m) = 0) → ∀ b, E b = 0 := fun E hE b =>
    Foliation.AllRanks.Global.Stages.RootAdjoinedRingAway.leibniz_eq_zero_of_isLocalization (Submonoid.powers s0) (RingHom.id _) (fun x => E x)
      (fun a b => by rw [intDerivation_map_mul]; rfl) hE b
  let ΔL : DerivationDatum (Localization.Away s0) := Δh'.baseChange κ DL
  have hΔL : ΔL.IsLieDatum := StageRestriction.isLieDatum_baseChange κ hextL hNL Δh' hΔh' DL hcompat

  let x'' : Fin ci.numContacts → Localization.Away s0 := fun l => κ (x' l)
  let Y'' : Fin ci.numContacts → Fin D.Δ.rank → Localization.Away s0 := fun l i => κ (Y' l i)
  let β'' : Fin ci.complementRank → Fin D.Δ.rank → Localization.Away s0 := fun t i => κ (β' t i)
  let SJ'' : List (Localization.Away s0 × ℕ) := SJ'.map (fun q => (κ q.1, q.2))
  let ci'' : BlowupChartData (Localization.Away s0) D.Δ.rank := ⟨ci.numContacts, ci.complementRank, ci.invariant, x'', Y'', β'', ci.denominator, ci.exponent, ci.scaledWeight, SJ'', κ F'⟩
  have hci'' : ci''.ChartHypotheses ΔL rfl vc := (chartHyp_baseChange Δh' κ DL rfl ci'c vc hci' hΔL hcompat).1

  let gL : Matrix (Fin D.Δ.rank) (Fin D.Δ.rank) (Localization.Away s0) := g.map θ'
  have hgL : IsUnit gL.det := by
    have e := RingHom.map_det θ' g
    rw [RingHom.mapMatrix_apply] at e
    rw [← e]
    exact hg.map θ'
  have hactL : ∀ i (f : Localization.Away h), DL i (lam f) = ∑ j, gL i j * lam (Dh j f) := by
    intro i
    apply intDerivation_away_comp_eq_sum h lam (DL i) Dh (gL i)
    intro a
    have e1 : ∀ j, lam (Dh j (algebraMap D.M _ a)) = θ (D.Δ.derivation j a) := fun j => by
      rw [hDh j a, hlam]
    simp only [e1]
    rw [hlam]
    show DL i (κ (algebraMap M' _ (σ a))) = ∑ j, gL i j * θ (D.Δ.derivation j a)
    rw [hDL, hDh'', hgact, _root_.map_sum, _root_.map_sum]
    simp only [_root_.map_mul]
    rfl
  have hlamc : lam.comp (algebraMap D.M (Localization.Away h)) = θ := RingHom.ext hlam
  have hRL : ΔL.ideal = Δh.ideal.map lam := by
    show Ideal.map κ (Ideal.map (algebraMap M' (Localization.Away h')) R') =
      Ideal.map lam (Ideal.map (algebraMap D.M (Localization.Away h)) D.Δ.ideal)
    rw [hgR, Ideal.map_map, Ideal.map_map, Ideal.map_map, hlamc]
  have hJ : ∀ e, (ci.reesIdeal e).map lam = ci''.reesIdeal e := fun e =>
    reesIdeal_map_eq_of_baseChange Δh ΔL lam hΔh hΔL rfl gL hgL (fun i f => hactL i f) hRL vc ci hci ci'' hci'' e
  have hF : lam ci.radicand ∈ ci''.reesIdeal ci''.exponent := by
    rw [← hJ]
    exact Ideal.mem_map_of_mem lam hci.2.2.2.2.2.2.2.2.2.2.1
  let ch := transportedChartData ci lam x'' Y'' β'' SJ''
  have hch : ch.ChartHypotheses ΔL rfl vc := chartHypotheses_withRadicand_of_mem ci'' ΔL rfl vc hci'' (lam ci.radicand) hF

  let π0 : Localization.Away h' →+* T1 :=
    D1'.π.comp ((ε' : ci'c.chartRing →+* D1'.M).comp (algebraMap (Localization.Away h') ci'c.chartRing))
  have hπε'' : ∀ f : M', π0 (algebraMap M' (Localization.Away h') f) = ι (π' f) := hπε'
  have hσπ : ∀ a, π' (σ a) = D.π a := fun a => RingHom.congr_fun hgπ a
  have hs0U : IsUnit (π0 s0) := by
    show IsUnit (π0 (algebraMap M' (Localization.Away h') (σ h)))
    rw [hπε'', hσπ]
    exact hhU
  let πL : Localization.Away s0 →+* T1 := IsLocalization.Away.lift s0 hs0U
  have hπLκ : ∀ f, πL (κ f) = π0 f := fun f => IsLocalization.Away.lift_eq s0 hs0U f
  have hπR : ∀ f ∈ ΔL.ideal, πL f = 0 := by
    have hle : ΔL.ideal ≤ RingHom.ker πL := by
      show Ideal.map κ (Ideal.map (algebraMap M' (Localization.Away h')) R') ≤ RingHom.ker πL
      rw [Ideal.map_map, Ideal.map_le_iff_le_comap]
      intro f hf
      rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply, hπLκ, hπε'']
      have h0 : π' f = 0 := RingHom.mem_ker.mp (hD'.2 hf)
      rw [h0, _root_.map_zero]
    exact fun f hf => RingHom.mem_ker.mp (hle hf)
  have hπ : ∀ f, πL (lam f) = D1.π (ε (algebraMap (Localization.Away h) ci.chartRing f)) := by
    have e : πL.comp lam =
        D1.π.comp ((ε : ci.chartRing →+* D1.M).comp (algebraMap (Localization.Away h) ci.chartRing)) := by
      apply IsLocalization.ringHom_ext (Submonoid.powers h)
      apply RingHom.ext
      intro a
      show πL (lam (algebraMap D.M _ a)) = D1.π (ε (algebraMap _ ci.chartRing (algebraMap D.M _ a)))
      rw [hlam, hπε]
      show πL (κ (algebraMap M' (Localization.Away h') (σ a))) = ι (D.π a)
      rw [hπLκ, hπε'', hσπ]
    exact fun f => RingHom.congr_fun e f

  obtain ⟨Dth, Z, ph, hDth, hZ, hphL, hphy, hZok, hmv1⟩ :=
    exists_transported_chart_isBaseChangeMove ci lam x'' Y'' β'' SJ'' Δh ΔL rfl rfl gL hgL (fun i f => hactL i f) hRL vc hci hch hJ πL hπR D1 ε Dt
      hDt Dc hDc hrε hDε hRε hπ y hy hsε

  have hact1 : ∀ i (a : Localization.Away h'),
      DL i (κ a) = ∑ j, (1 : Matrix (Fin D.Δ.rank) (Fin D.Δ.rank) (Localization.Away s0)) i j * κ (Dh' j a) := by
    intro i a
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact hDL i a
  have h1U : IsUnit (1 : Matrix (Fin D.Δ.rank) (Fin D.Δ.rank) (Localization.Away s0)).det := by
    rw [Matrix.det_one]
    exact isUnit_one
  have hJ' : ∀ e, (ci'c.reesIdeal e).map κ = ci''.reesIdeal e := fun e =>
    reesIdeal_map_eq_of_baseChange Δh' ΔL κ hΔh' hΔL rfl 1 h1U (fun i f => hact1 i f) rfl vc ci'c hci' ci'' hci'' e
  have hy' : y' ≠ 0 := by
    rw [hyz]
    exact mul_ne_zero hz.ne_zero hy
  obtain ⟨Dth', Z', ph', hDth', hZ', hphL', hphy', hZok', hmv2⟩ :=
    exists_transported_chart_isBaseChangeMove ci'c κ x'' Y'' β'' SJ'' Δh' ΔL rfl rfl 1 h1U (fun i f => hact1 i f) rfl vc hci' hci'' hJ' πL hπR D1' ε'
      Dt' hDt' Dc' hDc' hrε' hDε' hRε' hπLκ y' hy' hsε'
  have hnn : D1'.n = D1.n := hn1'.trans (hgn.trans hn1.symm)
  rw [hnn] at hZok' hmv2

  have zz := moveZigzag_of_same_datum_two_radicands ΔL vc ch (κ F') hch hci'' Dth hDth Z hZ Dth' hDth' Z' hZ' πL y z hy hz D1.n ph ph' hphL
    hphL' hphy (hphy'.trans hyz) hZok hZok'
  exact MoveZigzag.head hD1 (Or.inl hmv1)
    (zigzag_trans_pDatum zz (MoveZigzag.head hZok' (Or.inr (Or.inl hmv2)) (MoveZigzag.refl _ hD1')))

end Foliation.AllRanks.Global.Stages

end
