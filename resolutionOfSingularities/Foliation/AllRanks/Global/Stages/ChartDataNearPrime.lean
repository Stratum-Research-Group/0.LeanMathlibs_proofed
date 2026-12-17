import Foliation.AllRanks.Global.Stages.RootAdjoinTransformExists

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Foliation.AllRanks.Global.Stages

open Resolution Stages Polynomial

universe u

variable {M : Type u} [CommRing M]

def blowupChartDataMap {M' : Type u} [CommRing M'] {r : ℕ} (σ : M →+* M') (ci : BlowupChartData M r) : BlowupChartData M' r :=
  ⟨ci.numContacts, ci.complementRank, ci.invariant, σ ∘ ci.contact, fun l i => σ (ci.transversalField l i), fun t i => σ (ci.β t i), ci.denominator, ci.exponent, ci.scaledWeight,
    ci.idealGens.map (fun g => (σ g.1, g.2)), σ ci.radicand⟩

theorem blowupChartDataMap_reesIdeal {M' : Type u} [CommRing M'] {r : ℕ} (σ : M →+* M') (ci : BlowupChartData M r) (e : ℚ) :
    (blowupChartDataMap σ ci).reesIdeal e = (ci.reesIdeal e).map σ := by
  unfold BlowupChartData.reesIdeal
  rw [← rees_imageGens]
  congr 1
  ext ⟨g, b⟩
  constructor
  · rintro ⟨g', n, hm, he⟩
    obtain ⟨⟨g0, n0⟩, hm0, he0⟩ := List.mem_map.mp hm
    simp only [Prod.mk.injEq] at he0
    obtain ⟨rfl, rfl⟩ := he0
    exact ⟨(g0, (n0 : ℚ) / ci.denominator), ⟨g0, n0, hm0, rfl⟩, he.symm⟩
  · rintro ⟨p, ⟨g0, n0, hm0, rfl⟩, he⟩
    exact ⟨σ g0, n0, List.mem_map.mpr ⟨(g0, n0), hm0, rfl⟩, he.symm⟩

theorem chartHypotheses_congr_datum {r : ℕ} (ci : BlowupChartData M r) {Δ1 Δ2 : DerivationDatum M} (e : Δ1 = Δ2) (hr1 : Δ1.rank = r) (hr2 : Δ2.rank = r)
    (v : List ℚ) (h : ci.ChartHypotheses Δ1 hr1 v) : ci.ChartHypotheses Δ2 hr2 v := by
  subst e
  exact h

theorem chartHypotheses_withRadicand {r : ℕ} (ci : BlowupChartData M r) (Δ : DerivationDatum M) (hr : Δ.rank = r) (v : List ℚ) (h : ci.ChartHypotheses Δ hr v)
    (F' : M) (hF : F' ∈ ci.reesIdeal ci.exponent) : ({ci with radicand := F'} : BlowupChartData M r).ChartHypotheses Δ hr v := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, -, a12, a13, a14, a15, a16⟩ := h
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, hF, a12, a13, a14, a15, a16⟩

theorem chartHypotheses_generator_weights {r : ℕ} {ci : BlowupChartData M r} {Δ : DerivationDatum M} {hr : Δ.rank = r} {v : List ℚ} (h : ci.ChartHypotheses Δ hr v) :
    ∀ q ∈ ci.idealGens, 0 < q.2 ∧ ∃ m : ℕ, ci.exponent * ci.denominator = m * q.2 :=
  h.2.2.2.2.2.2.2.2.2.1

theorem chartHypotheses_at_prime' {r : ℕ} {ci : BlowupChartData M r} {Δ : DerivationDatum M} {hr : Δ.rank = r} {v : List ℚ} (h : ci.ChartHypotheses Δ hr v) :
    ∀ P : Ideal M, P.IsPrime → Δ.ideal ≤ P →
      InvariantLexLe (Δ.invariantAt P) v ∧ (Δ.invariantAt P = v → FiltrationEqAt P ci.reesIdeal (Δ.terminalReesAt P) ∧ Δ.IsCompleteContactSystem P ci.contactList) ∧
      (InvariantLexLt (Δ.invariantAt P) v → FiltrationTrivialAt P ci.reesIdeal) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem derivationDatum_baseChange_baseChange {A B : Type u} [CommRing A] [CommRing B] (Δ : DerivationDatum M) (f : M →+* A) (g : A →+* B)
    (D1 : Fin Δ.rank → IntDerivation A) (D2 : Fin Δ.rank → IntDerivation B) :
    (Δ.baseChange f D1).baseChange g D2 = Δ.baseChange (g.comp f) D2 := by
  unfold DerivationDatum.baseChange
  rw [Ideal.map_map]
  rfl

def awayToAwayMul (h a : M) : Localization.Away h →+* Localization.Away (h * a) :=
  IsLocalization.Away.lift (S := Localization.Away h) (g := algebraMap M (Localization.Away (h * a))) h
    (isUnit_algebraMap_away_mul_left h a)

theorem awayToAwayMul_algebraMap (h a : M) (f : M) :
    awayToAwayMul h a (algebraMap M (Localization.Away h) f) = algebraMap M (Localization.Away (h * a)) f :=
  localizationAway_lift_algebraMap h _ f

theorem awayToAwayMul_comp_algebraMap (h a : M) :
    (awayToAwayMul h a).comp (algebraMap M (Localization.Away h)) = algebraMap M (Localization.Away (h * a)) :=
  RingHom.ext (awayToAwayMul_algebraMap h a)

theorem compatibleDerivations_awayToAwayMul (Δ : DerivationDatum M) (h a : M) (Dh : Fin Δ.rank → IntDerivation (Localization.Away h))
    (Dh2 : Fin Δ.rank → IntDerivation (Localization.Away (h * a)))
    (hc : Δ.CompatibleDerivations (algebraMap M _) Dh) (hc2 : Δ.CompatibleDerivations (algebraMap M _) Dh2) :
    (Δ.baseChange (algebraMap M (Localization.Away h)) Dh).CompatibleDerivations (awayToAwayMul h a) Dh2 := by
  letI : Algebra ℤ (Localization.Away (h * a)) := Ring.toIntAlgebra _
  letI : Algebra ℤ (Localization.Away h) := Ring.toIntAlgebra _
  intro i f
  show Dh2 i (awayToAwayMul h a f) = awayToAwayMul h a (Dh i f)
  obtain ⟨⟨m, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers h) f
  simp only at hs
  obtain ⟨k, hk⟩ := s.2
  have hsu : IsUnit (algebraMap M (Localization.Away (h * a)) (s : M)) := by
    rw [← hk, _root_.map_pow]; exact (isUnit_algebraMap_away_mul_left h a).pow k
  have e1 := congrArg (Dh2 i) (congrArg (awayToAwayMul h a) hs)
  rw [_root_.map_mul, awayToAwayMul_algebraMap, awayToAwayMul_algebraMap, Derivation.leibniz, hc2, hc2, smul_eq_mul, smul_eq_mul] at e1
  have e2 := congrArg (awayToAwayMul h a) (congrArg (Dh i) hs)
  rw [Derivation.leibniz, hc, hc, smul_eq_mul, smul_eq_mul, _root_.map_add, _root_.map_mul, _root_.map_mul, awayToAwayMul_algebraMap,
    awayToAwayMul_algebraMap, awayToAwayMul_algebraMap] at e2
  have e3 : (Dh2 i (awayToAwayMul h a f) - awayToAwayMul h a (Dh i f)) * algebraMap M _ (s : M) = 0 := by
    linear_combination e1 - e2
  rcases hsu.exists_right_inv with ⟨t, ht⟩
  have := congrArg (· * t) e3
  simp only [zero_mul, mul_assoc, ht, mul_one] at this
  exact sub_eq_zero.mp this

theorem isUnit_of_notMem_map_prime_away {L : Type u} [CommRing L] (q : Ideal M) (hq : q.IsPrime) (h : M) (hh : h ∉ q)
    (φ : Localization.Away h →+* L) (hunit : ∀ a ∉ q, IsUnit (φ (algebraMap M _ a)))
    (x : Localization.Away h) (hx : x ∉ q.map (algebraMap M (Localization.Away h))) : IsUnit (φ x) := by
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers h) x
  simp only at hs
  have hsq : (s : M) ∉ q := by
    obtain ⟨k, hk⟩ := s.2
    rw [← hk]; exact fun hm => hh (hq.mem_of_pow_mem k hm)
  have haq : a ∉ q := by
    intro ha
    apply hx
    have hm : x * algebraMap M _ (s : M) ∈ q.map (algebraMap M (Localization.Away h)) := by
      rw [hs]; exact Ideal.mem_map_of_mem _ ha
    have hsu := IsLocalization.map_units (Localization.Away h) s
    obtain ⟨t, ht⟩ := hsu.exists_right_inv
    have := Ideal.mul_mem_right t _ hm
    rwa [mul_assoc, ht, mul_one] at this
  have hu := hunit a haq
  rw [← hs, _root_.map_mul] at hu
  exact isUnit_of_mul_isUnit_left hu

theorem isPrime_map_away_and_comap_eq (q : Ideal M) (hq : q.IsPrime) (h : M) (hh : h ∉ q) :
    (q.map (algebraMap M (Localization.Away h))).IsPrime ∧
      (q.map (algebraMap M (Localization.Away h))).comap (algebraMap M (Localization.Away h)) = q := by
  have hdis : Disjoint (Submonoid.powers h : Set M) (q : Set M) := by
    rw [Set.disjoint_left]
    rintro _ ⟨k, rfl⟩ hm
    exact hh (hq.mem_of_pow_mem k hm)
  exact ⟨IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers h) _ q hq hdis,
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers h) (Localization.Away h) hq hdis⟩

theorem reesIdeal_near_terminalReesAt (Δ : DerivationDatum M) (hD : Δ.IsLieDatum) (q : Ideal M) (hq : q.IsPrime) (hR : Δ.ideal ≤ q) (h : M) (hh : h ∉ q)
    (Dh : Fin Δ.rank → IntDerivation (Localization.Away h)) (hc : Δ.CompatibleDerivations (algebraMap M _) Dh)
    (ci : BlowupChartData (Localization.Away h) Δ.rank)
    (hci : ci.ChartHypotheses (Δ.baseChange (algebraMap M (Localization.Away h)) Dh) rfl (Δ.invariantAt q)) (e : ℚ) :
    ∀ f ∈ ci.reesIdeal e, ∃ u ∉ q.map (algebraMap M (Localization.Away h)),
      u * f ∈ (Δ.terminalReesAt q e).map (algebraMap M (Localization.Away h)) := by
  obtain ⟨hqh, hcq⟩ := isPrime_map_away_and_comap_eq q hq h hh
  have hRh : (Δ.baseChange (algebraMap M (Localization.Away h)) Dh).ideal ≤ q.map (algebraMap M _) :=
    Ideal.map_mono hR
  have h3 := AnyUniverse.invariantBaseChange Δ (algebraMap M (Localization.Away h)) Dh q _ hD hci.1 hc hq hR hqh hcq
  obtain ⟨-, hEq, -⟩ := chartHypotheses_at_prime' hci _ hqh hRh
  have hE1 := (hEq h3.2.1).1
  intro f hf
  obtain ⟨u1, hu1, h1⟩ := hE1.1 e f hf
  obtain ⟨u2, hu2, h2⟩ := h3.2.2.1 e _ h1
  exact ⟨u2 * u1, fun hm => (hqh.mem_or_mem hm).elim hu2 hu1, by rw [mul_assoc]; exact h2⟩

theorem map_reesIdeal_mem_span_of_terminalReesAt {L : Type u} [CommRing L] (Δ : DerivationDatum M) (hD : Δ.IsLieDatum) (q : Ideal M) (hq : q.IsPrime)
    (hR : Δ.ideal ≤ q) (h : M) (hh : h ∉ q)
    (Dh : Fin Δ.rank → IntDerivation (Localization.Away h)) (hc : Δ.CompatibleDerivations (algebraMap M _) Dh)
    (ci : BlowupChartData (Localization.Away h) Δ.rank)
    (hci : ci.ChartHypotheses (Δ.baseChange (algebraMap M (Localization.Away h)) Dh) rfl (Δ.invariantAt q)) (e : ℚ)
    (φ : Localization.Away h →+* L) (hunit : ∀ a ∉ q, IsUnit (φ (algebraMap M _ a))) (G : L)
    (hG : ∀ f ∈ Δ.terminalReesAt q e, φ (algebraMap M _ f) ∈ Ideal.span {G}) :
    ∀ f ∈ ci.reesIdeal e, φ f ∈ Ideal.span {G} := by
  intro f hf
  obtain ⟨u, hu, huf⟩ := reesIdeal_near_terminalReesAt Δ hD q hq hR h hh Dh hc ci hci e f hf
  have hle : (Δ.terminalReesAt q e).map (algebraMap M (Localization.Away h)) ≤ (Ideal.span {G}).comap φ := by
    rw [Ideal.map_le_iff_le_comap]
    intro j hj
    exact hG j hj
  have h1 : φ u * φ f ∈ Ideal.span {G} := by rw [← _root_.map_mul]; exact hle huf
  obtain ⟨t, ht⟩ := (isUnit_of_notMem_map_prime_away q hq h hh φ hunit u hu).exists_left_inv
  have := Ideal.mul_mem_left _ t h1
  rwa [← mul_assoc, ht, one_mul] at this

theorem exists_chartData_near_prime_with_radicand (Δ : DerivationDatum M) (hD : Δ.IsLieDatum) (q : Ideal M) (hq : q.IsPrime) (hR : Δ.ideal ≤ q) (w N : ℕ)
    (hcov : HasChartInputCover.{u} (Δ.invariantAt q) w N) (F : M) (hF : F ∈ Δ.terminalReesAt q N) :
    ∃ h ∉ q, ∃ Dh : Fin Δ.rank → IntDerivation (Localization.Away h), Δ.CompatibleDerivations (algebraMap M _) Dh ∧
      ∃ ci : BlowupChartData (Localization.Away h) Δ.rank,
        ci.ChartHypotheses (Δ.baseChange (algebraMap M (Localization.Away h)) Dh) rfl (Δ.invariantAt q) ∧ ci.denominator = w ∧ ci.exponent = N ∧
          ci.radicand = algebraMap M _ F := by
  classical
  rcases hcov Δ hD q hq (fun h => invariantLexLt_irrefl' _ h.2) with ⟨h, hh, hP⟩ | ⟨-, -, h, hh, Dh, hc, ci, hci, hw, hN⟩
  · exact absurd (hP q hq hR hh) (invariantLexLt_irrefl' _)

  obtain ⟨hqh, hcq⟩ := isPrime_map_away_and_comap_eq q hq h hh
  have hFmap : algebraMap M (Localization.Away h) F ∈ (Δ.terminalReesAt q N).map (algebraMap M _) := Ideal.mem_map_of_mem _ hF
  have hRh : (Δ.baseChange (algebraMap M (Localization.Away h)) Dh).ideal ≤ q.map (algebraMap M _) :=
    Ideal.map_mono hR
  have h3 := AnyUniverse.invariantBaseChange Δ (algebraMap M (Localization.Away h)) Dh q _ hD hci.1 hc hq hR hqh hcq
  obtain ⟨-, hEq, -⟩ := chartHypotheses_at_prime' hci _ hqh hRh
  have hE1 := (hEq h3.2.1).1
  obtain ⟨u1, hu1, h1⟩ := h3.2.2.2 (N : ℚ) _ hFmap
  obtain ⟨u2, hu2, h2⟩ := hE1.2 (N : ℚ) _ h1
  have hu : u2 * u1 ∉ q.map (algebraMap M (Localization.Away h)) :=
    fun hm => (hqh.mem_or_mem hm).elim hu2 hu1
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers h) (u2 * u1)
  simp only at hs
  have haq : a ∉ q := by
    intro ha
    apply hu
    have hm : u2 * u1 * algebraMap M _ (s : M) ∈ q.map (algebraMap M (Localization.Away h)) := by
      rw [hs]; exact Ideal.mem_map_of_mem _ ha
    obtain ⟨t, ht⟩ := (IsLocalization.map_units (Localization.Away h) s).exists_right_inv
    have := Ideal.mul_mem_right t _ hm
    rwa [mul_assoc, ht, mul_one] at this
  have haJ : algebraMap M (Localization.Away h) a * algebraMap M _ F ∈ ci.reesIdeal ci.exponent := by
    rw [← hs, hN, mul_comm (u2 * u1), mul_assoc, mul_assoc]
    exact Ideal.mul_mem_left _ _ h2

  have hh2 : h * a ∉ q := fun hm => (hq.mem_or_mem hm).elim hh haq
  obtain ⟨Dh2, hc2, hdat2⟩ := exists_datum_localization Δ hD (h * a)
  have hcomp := compatibleDerivations_awayToAwayMul Δ h a Dh Dh2 hc hc2
  have hbc : (Δ.baseChange (algebraMap M (Localization.Away h)) Dh).baseChange (awayToAwayMul h a) Dh2 =
      Δ.baseChange (algebraMap M (Localization.Away (h * a))) Dh2 := by
    rw [derivationDatum_baseChange_baseChange, awayToAwayMul_comp_algebraMap]
  have hbcdat : ((Δ.baseChange (algebraMap M (Localization.Away h)) Dh).baseChange (awayToAwayMul h a) Dh2).IsLieDatum := by
    rw [hbc]; exact hdat2
  have H : (blowupChartDataMap (awayToAwayMul h a) ci).ChartHypotheses
      ((Δ.baseChange (algebraMap M (Localization.Away h)) Dh).baseChange (awayToAwayMul h a) Dh2) rfl (Δ.invariantAt q) :=
    (AnyUniverse.blowupChartBaseChange (Δ.baseChange (algebraMap M (Localization.Away h)) Dh) (awayToAwayMul h a) Dh2 rfl ci
      (Δ.invariantAt q) hci hbcdat hcomp).1
  have H2 : (blowupChartDataMap (awayToAwayMul h a) ci).ChartHypotheses (Δ.baseChange (algebraMap M (Localization.Away (h * a))) Dh2) rfl
      (Δ.invariantAt q) := chartHypotheses_congr_datum _ hbc rfl rfl _ H
  have hFJ : algebraMap M (Localization.Away (h * a)) F ∈ (blowupChartDataMap (awayToAwayMul h a) ci).reesIdeal (blowupChartDataMap (awayToAwayMul h a) ci).exponent := by
    show _ ∈ (blowupChartDataMap (awayToAwayMul h a) ci).reesIdeal ci.exponent
    rw [blowupChartDataMap_reesIdeal]
    have hm := Ideal.mem_map_of_mem (awayToAwayMul h a) haJ
    rw [_root_.map_mul, awayToAwayMul_algebraMap, awayToAwayMul_algebraMap] at hm
    obtain ⟨t, ht⟩ := (isUnit_algebraMap_away_mul_right h a).exists_left_inv
    have := Ideal.mul_mem_left _ t hm
    rwa [← mul_assoc, ht, one_mul] at this
  exact ⟨h * a, hh2, Dh2, hc2, {blowupChartDataMap (awayToAwayMul h a) ci with radicand := algebraMap M _ F},
    chartHypotheses_withRadicand _ _ rfl _ H2 _ hFJ, hw, hN, rfl⟩

end Foliation.AllRanks.Global.Stages

end
