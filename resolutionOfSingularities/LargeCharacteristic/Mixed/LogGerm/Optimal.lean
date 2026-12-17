import LargeCharacteristic.Mixed.LogGerm.Polyhedron
import LargeCharacteristic.Mixed.LogGerm.OptimalParts
import LargeCharacteristic.Foundations.GaugeACC
import LargeCharacteristic.CentreIdealFacts
import LargeCharacteristic.FormalInverseFunction
import LargeCharacteristic.LocalInvariant.Independence
import LargeCharacteristic.Mixed.LogGerm.StratumInv
import LargeCharacteristic.Mixed.LogGerm.Basic
import LargeCharacteristic.Mixed.LogGerm.PolyhedronDensity

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

section Optimal

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}
  {Ng : ℕ} (g : Gauge Ng) {m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D}
  {w : Fin a → ℚ}

def logSeriesIdeal {A : Type u} [CommRing A] (w : Fin a → ℚ) (l : ℝ) :
    Ideal (MvPowerSeries (Fin a) A) :=
  Ideal.span {P | ∃ b : Fin a →₀ ℕ, l ≤ ∑ j, (b j : ℝ) * (w j : ℝ) ∧
    P = MvPowerSeries.monomial b 1}

private theorem logOptimalNopt_weight_eq {nY : Fin a → ℕ} {nE : Fin s → ℕ}
    (b : LogConeVar a nE →₀ ℕ) {d : ℕ}
    (hw : Finsupp.weight (Sum.elim nY fun j' => nE j'.1) b = d) :
    ∑ j, b (Sum.inl j) * nY j + ∑ j : {j : Fin s // 0 < nE j}, b (Sum.inr j) * nE j.1 = d := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type] at hw
  simpa [smul_eq_mul] using hw

private theorem logOptimalNopt_lift_weight {N : ℕ} (hN : 0 < N) {nY : Fin a → ℕ}
    {nE : Fin s → ℕ} (hwN : ∀ j, w j = (nY j : ℚ) / N) (b : LogConeVar a nE →₀ ℕ) {d : ℕ}
    (hw : ∑ j, b (Sum.inl j) * nY j + ∑ j : {j : Fin s // 0 < nE j}, b (Sum.inr j) * nE j.1 = d) :
    ∑ j, (b (Sum.inl j) : ℝ) * (w j : ℝ) +
      ∑ j, ((if h : 0 < nE j then b (Sum.inr ⟨j, h⟩) else 0 : ℕ) : ℝ) *
        (((nE j : ℚ) / N : ℚ) : ℝ) = (d : ℝ) / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hsplit := Fintype.sum_subtype_add_sum_subtype (fun j : Fin s => 0 < nE j)
    (fun j => ((if h : 0 < nE j then b (Sum.inr ⟨j, h⟩) else 0 : ℕ) : ℝ) *
      (((nE j : ℚ) / N : ℚ) : ℝ))
  have h2 : ∑ j : {j : Fin s // ¬ 0 < nE j},
      ((if h : 0 < nE j.1 then b (Sum.inr ⟨j.1, h⟩) else 0 : ℕ) : ℝ) *
        (((nE j.1 : ℚ) / N : ℚ) : ℝ) = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [dif_neg j.2]; simp
  have h1 : ∑ j : {j : Fin s // 0 < nE j},
      ((if h : 0 < nE j.1 then b (Sum.inr ⟨j.1, h⟩) else 0 : ℕ) : ℝ) *
        (((nE j.1 : ℚ) / N : ℚ) : ℝ) =
      (∑ j : {j : Fin s // 0 < nE j}, ((b (Sum.inr j) * nE j.1 : ℕ) : ℝ)) / N := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dif_pos j.2]
    push_cast
    ring
  rw [← hsplit, h2, add_zero, h1]
  have hY : ∑ j, (b (Sum.inl j) : ℝ) * (w j : ℝ) = (∑ j, ((b (Sum.inl j) * nY j : ℕ) : ℝ)) / N := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hwN j]
    push_cast
    ring
  rw [hY, ← add_div]
  congr 1
  rw [← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_add, hw]

private theorem logOptimalNopt_lift_mem {N : ℕ} (hN : 0 < N) {nY : Fin a → ℕ}
    {nE : Fin s → ℕ} (hwN : ∀ j, w j = (nY j : ℚ) / N) (σ : logConeBase x Y e N nY nE → D)
    (P : MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) {d : ℕ}
    (hP1 : P ∈ Ideal.span (MvPolynomial.X '' Set.range Sum.inr))
    (hP2 : P.IsWeightedHomogeneous (Sum.elim nY fun j' => nE j'.1) d) {v : ℝ}
    (hv : v = (d : ℝ) / N) :
    logPartsLift x Y e σ P ∈ Ideal.span {z | ∃ j, 0 < nE j ∧ z = e j} ⊓
      logMonomialIdeal Y w e (fun j => (nE j : ℚ) / N) v := by
  refine Ideal.sum_mem _ fun b hb => ?_
  have hcoef : P.coeff b ≠ 0 := MvPolynomial.mem_support_iff.1 hb
  have hw := logOptimalNopt_weight_eq b (hP2 hcoef)
  obtain ⟨_, ⟨j₀, rfl⟩, hj₀⟩ := (MvPolynomial.mem_ideal_span_X_image.1 hP1) b hb
  constructor
  · apply Ideal.mul_mem_left
    have hdvd := Finset.dvd_prod_of_mem
      (fun j => e j ^ (if h : 0 < nE j then b (Sum.inr ⟨j, h⟩) else 0)) (Finset.mem_univ j₀.1)
    simp only [dif_pos j₀.2] at hdvd
    refine Ideal.mem_of_dvd _ hdvd ?_
    exact Ideal.pow_mem_of_mem _
      (Ideal.subset_span (s := {z | ∃ j, 0 < nE j ∧ z = e j}) ⟨j₀.1, j₀.2, rfl⟩) _
      (Nat.pos_of_ne_zero hj₀)
  · rw [mul_assoc]
    apply Ideal.mul_mem_left
    refine Ideal.subset_span ⟨fun j => b (Sum.inl j),
      fun j => if h : 0 < nE j then b (Sum.inr ⟨j, h⟩) else 0, ?_, rfl⟩
    rw [logOptimalNopt_lift_weight hN hwN b hw, hv]

private theorem logOptimalNopt_lift_mem_ray {N : ℕ} (hN : 0 < N) {nY : Fin a → ℕ}
    {nE : Fin s → ℕ} (hwN : ∀ j, w j = (nY j : ℚ) / N) (σ : logConeBase x Y e N nY nE → D)
    (P : MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) {d : ℕ}
    (hP1 : P ∈ Ideal.span (MvPolynomial.X '' Set.range Sum.inr))
    (hP2 : P.IsWeightedHomogeneous (Sum.elim nY fun j' => nE j'.1) d) (hpos : ∀ j, 0 < nE j)
    {q : Fin s → ℝ} (hqε : ∑ j, q j * ((nE j : ℝ) / N) = 1)
    (hray : ∀ b ∈ P.support, ∃ l : ℝ, ∀ j : {j : Fin s // 0 < nE j}, (b (Sum.inr j) : ℝ) = l * q j.1)
    {v : ℝ} (hv : v = (d : ℝ) / N) :
    logPartsLift x Y e σ P ∈ Ideal.span {z | ∃ (b : Fin a → ℕ) (γ : Fin s → ℕ), γ ≠ 0 ∧
      (∀ j, (γ j : ℝ) = (v - ∑ k, (b k : ℝ) * (w k : ℝ)) * q j) ∧
        z = (∏ k, Y k ^ b k) * ∏ k, e k ^ γ k} := by
  refine Ideal.sum_mem _ fun b hb => ?_
  have hcoef : P.coeff b ≠ 0 := MvPolynomial.mem_support_iff.1 hb
  have hw := logOptimalNopt_weight_eq b (hP2 hcoef)
  obtain ⟨_, ⟨j₀, rfl⟩, hj₀⟩ := (MvPolynomial.mem_ideal_span_X_image.1 hP1) b hb
  obtain ⟨l, hl⟩ := hray b hb
  rw [mul_assoc]
  apply Ideal.mul_mem_left
  set γ : Fin s → ℕ := fun j => if h : 0 < nE j then b (Sum.inr ⟨j, h⟩) else 0 with hγ
  have hγj : ∀ j, (γ j : ℝ) = l * q j := fun j => by
    rw [hγ]
    simp only [dif_pos (hpos j)]
    exact hl ⟨j, hpos j⟩
  have hwt := logOptimalNopt_lift_weight hN hwN b hw
  have hγε : ∑ j, (γ j : ℝ) * (((nE j : ℚ) / N : ℚ) : ℝ) = l := by
    have : ∑ j, (γ j : ℝ) * (((nE j : ℚ) / N : ℚ) : ℝ) = l * ∑ j, q j * ((nE j : ℝ) / N) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hγj j]
      push_cast
      ring
    rw [this, hqε, mul_one]
  refine Ideal.subset_span ⟨fun j => b (Sum.inl j), γ, ?_, fun j => ?_, rfl⟩
  · intro h0
    apply hj₀
    have := congrFun h0 j₀.1
    simp only [hγ, dif_pos j₀.2, Pi.zero_apply] at this
    exact this
  · rw [hγj j]
    congr 1
    rw [hv, ← hwt, hγε]
    ring

private theorem logOptimalNopt_pair_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (Z γ : ι → ℤ)
    (p : ι × ι) :
    ∑ j, γ j * ((if j = p.1 then Z p.2 else 0) - (if j = p.2 then Z p.1 else 0)) =
      γ p.1 * Z p.2 - γ p.2 * Z p.1 := by
  simp [mul_sub, Finset.sum_sub_distrib, mul_ite]

theorem logSolve {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}
    (hS : IsLogConeSetting (e := e) g p₀ N₀ x Y u w N nY nE)
    [NeZero Ng] (hNg : Ng = N₀) (hg : g.Good (ringChar (ResidueField D)))
    [IsDomain (logConeBase x Y e N nY nE)]
    (F : MonicSystem (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (Fin m))
    (hF : IsLogConeSystem x Y e N nY nE F)
    (hsol : logSystemInv g (F.map (MvPolynomial.coeToMvPowerSeries.ringHom)) ≤ logInv1 D e g)
    (hopt : logSystemInv g (F.map (logConeRestrict x Y e N nY nE)) =
      ENNReal.ofReal (g.psi fun j => (w j : ℝ)))
    (hadm : ∀ i l, 1 ≤ l → l ≤ F.deg →
      ((F.map (logConeRestrict x Y e N nY nE)).f i).coeff (F.deg - l) ∈ logSeriesIdeal w l) :
    ∃ (c : Fin m → D) (h : Fin a → D),
      (∀ i, c i ∈ Ideal.span {z | ∃ j, 0 < nE j ∧ z = e j} ⊓
        logMonomialIdeal Y w e (fun j => (nE j : ℚ) / N) 1) ∧
      (∀ j, h j ∈ Ideal.span {z | ∃ j, 0 < nE j ∧ z = e j} ⊓
        logMonomialIdeal Y w e (fun j => (nE j : ℚ) / N) (w j)) ∧
      IsLogGermLift (e := e) g (x - c) (Y + h) u w ∧
      (∃ t : ℝ, 1 < t ∧ (fun j => (nE j : ℝ) / N / t) ∈ logOmega (e := e) (x - c) (Y + h) w) ∧
      ((∀ j, 0 < nE j) → logTau D e x Y w (fun j => (nE j : ℝ) / N) = 1 →
        ∀ q, LogExposes (e := e) x Y w (fun j => (nE j : ℝ) / N) q →
          (∀ i, c i ∈ Ideal.span {z | ∃ (b : Fin a → ℕ) (γ : Fin s → ℕ), γ ≠ 0 ∧
            (∀ j, (γ j : ℝ) = (1 - ∑ k, (b k : ℝ) * (w k : ℝ)) * q j) ∧
              z = (∏ k, Y k ^ b k) * ∏ k, e k ^ γ k}) ∧
          ∀ j', h j' ∈ Ideal.span {z | ∃ (b : Fin a → ℕ) (γ : Fin s → ℕ), γ ≠ 0 ∧
            (∀ j, (γ j : ℝ) = ((w j' : ℝ) - ∑ k, (b k : ℝ) * (w k : ℝ)) * q j) ∧
              z = (∏ k, Y k ^ b k) * ∏ k, e k ^ γ k}) := by
  classical
  have hD := hS.germ
  have hL := hS.lift
  have hN := hS.N_pos
  have hwN := hS.w_eq
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN

  obtain ⟨F₀, hF₀, -, hhom₀, -⟩ := logCone_exists_system hS.toIsLogConeData
  have hdeg : F.deg = F₀.deg := hF.deg_eq.trans hF₀.deg_eq.symm
  have hfeq : ∀ i, F.f i = F₀.f i := fun i =>
    Polynomial.map_injective _ (IsFractionRing.injective _ _) ((hF.map_eq i).trans (hF₀.map_eq i).symm)
  have hhom : ∀ i l (b : LogConeVar a nE →₀ ℕ), l ≤ F.deg →
      b ∈ ((F.f i).coeff (F.deg - l)).support →
      ∑ j, b (Sum.inl j) * nY j + ∑ j : {j : Fin s // 0 < nE j}, b (Sum.inr j) * nE j.1 = l * N := by
    intro i l b hl hb
    rw [hfeq i, hdeg] at hb
    exact hhom₀ i l b (hdeg ▸ hl) hb

  obtain ⟨r, Δ, hΔ, hpar⟩ : ∃ (r : ℕ) (Δ : Fin r → {j : Fin s // 0 < nE j} → ℤ),
      (∀ k i n, ∀ b ∈ ((F.f i).coeff n).support, ∑ j, (b (Sum.inr j) : ℤ) * Δ k j = 0) ∧
      ∀ q, (∀ j, 0 < nE j) → logTau D e x Y w (fun j => (nE j : ℝ) / N) = 1 →
        LogExposes (e := e) x Y w (fun j => (nE j : ℝ) / N) q →
        ∀ γ : {j : Fin s // 0 < nE j} → ℕ, (∀ k, ∑ j, (γ j : ℤ) * Δ k j = 0) →
          ∃ l : ℝ, ∀ j, (γ j : ℝ) = l * q j.1 := by
    by_cases hv : (∀ j, 0 < nE j) ∧ logTau D e x Y w (fun j => (nE j : ℝ) / N) = 1 ∧
        ∃ q, LogExposes (e := e) x Y w (fun j => (nE j : ℝ) / N) q
    · obtain ⟨hpos, hτ, q, hq⟩ := hv
      have hpts : ∀ q' ∈ logConePoints (e := e) x Y w N nY nE F, q' = q := by
        intro q' hq'
        have h1 := (logTau_slope g hS hpos hτ F hF).2.2.1 q' hq'
        by_contra hne
        have hΓ : q' ∈ logGamma (e := e) x Y w :=
          ⟨N, nY, nE, hN, hwN, hpos, hτ, inferInstance, F, hF, hq'⟩
        have := hq.2.2 q' hΓ hne
        linarith
      choose z hz using (logOmega_eq_halfspaces g hD hL).2.2.1 N hN (fun j => ⟨nY j, hwN j⟩) q hq.1
      have hD0 : (0 : ℝ) < ((N * logMu D e).factorial : ℕ) := by exact_mod_cast Nat.factorial_pos _
      let Z : {j : Fin s // 0 < nE j} → ℤ := fun j => z j.1
      have hZq : ∀ j : {j : Fin s // 0 < nE j}, (Z j : ℝ) = ((N * logMu D e).factorial : ℕ) * q j.1 := by
        intro j
        simp only [Z, hz j.1]
        push_cast
        field_simp
      let E := Fintype.equivFin ({j : Fin s // 0 < nE j} × {j : Fin s // 0 < nE j})
      refine ⟨Fintype.card ({j : Fin s // 0 < nE j} × {j : Fin s // 0 < nE j}),
        fun k j => (if j = (E.symm k).1 then Z (E.symm k).2 else 0) -
          (if j = (E.symm k).2 then Z (E.symm k).1 else 0), ?_, ?_⟩
      · intro k i n b hb
        rw [logOptimalNopt_pair_sum Z (fun j => (b (Sum.inr j) : ℤ)) (E.symm k)]
        set p := E.symm k
        by_cases hγ0 : ∀ j, b (Sum.inr j) = 0
        · simp [hγ0]
        push Not at hγ0
        obtain ⟨j₀, hj₀⟩ := hγ0

        have hn : n < F.deg := by
          by_contra hn
          push Not at hn
          rcases hn.lt_or_eq with hn | hn
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((F.natDegree_eq i).symm ▸ hn)] at hb
            simp at hb
          · rw [← hn, ← F.natDegree_eq i, (F.monic i).coeff_natDegree] at hb
            simp only [MvPolynomial.support_one, Finset.mem_singleton] at hb
            exact hj₀ (by rw [hb]; rfl)
        set l := F.deg - n with hl
        have hl1 : 1 ≤ l := by omega
        have hlle : l ≤ F.deg := by omega
        have hnl : n = F.deg - l := by omega
        rw [hnl] at hb
        have hw := hhom i l b hlle hb
        have hbw : ∑ k, (b (Sum.inl k) : ℝ) * (w k : ℝ) < l := by
          have hpos0 : 0 < ∑ j : {j : Fin s // 0 < nE j}, b (Sum.inr j) * nE j.1 :=
            lt_of_lt_of_le (Nat.mul_pos (Nat.pos_of_ne_zero hj₀) j₀.2)
              (Finset.single_le_sum (f := fun j : {j : Fin s // 0 < nE j} => b (Sum.inr j) * nE j.1)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ j₀))
          have hlt : ∑ j, b (Sum.inl j) * nY j < l * N := by omega
          have hltR : (∑ j, ((b (Sum.inl j) * nY j : ℕ) : ℝ)) < (l : ℝ) * N := by exact_mod_cast hlt
          have : ∑ k, (b (Sum.inl k) : ℝ) * (w k : ℝ) = (∑ j, ((b (Sum.inl j) * nY j : ℕ) : ℝ)) / N := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hwN j]
            push_cast
            ring
          rw [this, div_lt_iff₀ hN']
          exact hltR
        set q' : Fin s → ℝ := fun j => if h : 0 < nE j then
          (b (Sum.inr ⟨j, h⟩) : ℝ) / ((l : ℝ) - ∑ k, (b (Sum.inl k) : ℝ) * (w k : ℝ)) else 0 with hq'
        have hq'pt : q' ∈ logConePoints (e := e) x Y w N nY nE F :=
          ⟨i, l, b, hl1, hlle, hb, ⟨j₀, hj₀⟩, hbw, fun j => rfl⟩
        have hq'q := hpts q' hq'pt
        have hγq : ∀ j : {j : Fin s // 0 < nE j}, (b (Sum.inr j) : ℝ) =
            ((l : ℝ) - ∑ k, (b (Sum.inl k) : ℝ) * (w k : ℝ)) * q j.1 := by
          intro j
          rw [← hq'q]
          simp only [hq', dif_pos j.2]
          field_simp [(sub_pos.2 hbw).ne']
        have hR : (((b (Sum.inr p.1) : ℤ) * Z p.2 - (b (Sum.inr p.2) : ℤ) * Z p.1 : ℤ) : ℝ) = 0 := by
          push_cast
          rw [hZq p.1, hZq p.2, hγq p.1, hγq p.2]
          ring
        exact_mod_cast hR
      · intro q₂ _ _ hq₂ γ hγ
        have hq₂q : q₂ = q := by
          by_contra hne
          have := hq.2.2 q₂ hq₂.1 hne
          linarith [hq₂.2.1]
        subst hq₂q
        have hqne : ∃ j₀ : {j : Fin s // 0 < nE j}, Z j₀ ≠ 0 := by
          by_contra h0
          push Not at h0
          have hq0 : ∀ j, q₂ j = 0 := fun j => by
            have := hZq ⟨j, hpos j⟩
            rw [h0] at this
            simp only [Int.cast_zero] at this
            have hD0' := hD0.ne'
            exact (mul_eq_zero.1 this.symm).resolve_left hD0'
          have := hq.2.1
          simp [hq0] at this
        obtain ⟨j₀, hj₀⟩ := hqne
        refine ⟨(γ j₀ : ℝ) * ((N * logMu D e).factorial : ℕ) / Z j₀, fun j => ?_⟩
        have hk := hγ (E (j, j₀))
        simp only [Equiv.symm_apply_apply] at hk
        rw [logOptimalNopt_pair_sum Z (fun j => (γ j : ℤ)) (j, j₀)] at hk
        have hkR : (γ j : ℝ) * Z j₀ = (γ j₀ : ℝ) * Z j := by
          have : ((γ j : ℤ) * Z j₀ : ℤ) = (γ j₀ : ℤ) * Z j := by linarith
          exact_mod_cast this
        have hZ0 : (Z j₀ : ℝ) ≠ 0 := by exact_mod_cast hj₀
        have hqj : q₂ j.1 = (Z j : ℝ) / ((N * logMu D e).factorial : ℕ) := by
          rw [hZq j]
          field_simp
        rw [hqj, show (γ j₀ : ℝ) * ((N * logMu D e).factorial : ℕ) / Z j₀ *
            ((Z j : ℝ) / ((N * logMu D e).factorial : ℕ)) = (γ j₀ * Z j) / Z j₀ by
          field_simp, ← hkR, mul_div_assoc, div_self hZ0, mul_one]
    · exact ⟨0, Fin.elim0, fun k => k.elim0, fun q hpos hτ hq => absurd ⟨hpos, hτ, q, hq⟩ hv⟩

  obtain ⟨h₀, c₀, hh, hc, hP⟩ := logParts_solveCore_cone g hS hNg hg F hF hsol hopt hadm Δ hΔ
  obtain ⟨σ, hσ⟩ : ∃ σ : logConeBase x Y e N nY nE → D, ∀ β, Ideal.Quotient.mk _ (σ β) = β :=
    ⟨Function.surjInv Ideal.Quotient.mk_surjective, Function.surjInv_eq Ideal.Quotient.mk_surjective⟩
  have hcm : ∀ i, logPartsLift x Y e σ (c₀ i) ∈ Ideal.span {z | ∃ j, 0 < nE j ∧ z = e j} ⊓
      logMonomialIdeal Y w e (fun j => (nE j : ℚ) / N) 1 := fun i =>
    logOptimalNopt_lift_mem hN hwN σ (c₀ i) (hc i).1 (hc i).2.1 (by field_simp)
  have hhm : ∀ j, logPartsLift x Y e σ (h₀ j) ∈ Ideal.span {z | ∃ j, 0 < nE j ∧ z = e j} ⊓
      logMonomialIdeal Y w e (fun j => (nE j : ℚ) / N) (w j) := fun j =>
    logOptimalNopt_lift_mem hN hwN σ (h₀ j) (hh j).1 (hh j).2.1 (by rw [hwN j]; push_cast; rfl)
  have hJe : Ideal.span {z | ∃ j, 0 < nE j ∧ z = e j} ≤ Ideal.span (Set.range e) := by
    refine Ideal.span_mono fun z hz => ?_
    obtain ⟨j, -, rfl⟩ := hz
    exact ⟨j, rfl⟩
  have hL' : IsLogGermLift (e := e) g (x - fun i => logPartsLift x Y e σ (c₀ i))
      (Y + fun j => logPartsLift x Y e σ (h₀ j)) u w := by
    refine logLift_of_sub_mem g hD hL (fun i => ?_) (fun j => ?_)
    · have e1 : (x - fun i => logPartsLift x Y e σ (c₀ i)) i - x i = -logPartsLift x Y e σ (c₀ i) := by
        simp
      rw [e1]
      exact Submodule.neg_mem _ (hJe (hcm i).1)
    · have e1 : (Y + fun j => logPartsLift x Y e σ (h₀ j)) j - Y j = logPartsLift x Y e σ (h₀ j) := by
        simp
      rw [e1]
      exact hJe (hhm j).1
  obtain ⟨t, ht, htmem⟩ := logParts_solve_lift g hS hNg hg F hF h₀ c₀
    (fun j => ⟨(hh j).1, (hh j).2.1⟩) (fun i => ⟨(hc i).1, (hc i).2.1⟩) hP σ hσ hL'
  refine ⟨fun i => logPartsLift x Y e σ (c₀ i), fun j => logPartsLift x Y e σ (h₀ j), hcm, hhm,
    hL', ⟨t, ht, htmem⟩, fun hpos hτ q hq => ⟨fun i => ?_, fun j' => ?_⟩⟩
  · exact logOptimalNopt_lift_mem_ray hN hwN σ (c₀ i) (hc i).1 (hc i).2.1 hpos hq.2.1
      (fun b hb => hpar q hpos hτ hq (fun j => b (Sum.inr j)) fun k => (hc i).2.2 k b hb)
      (by field_simp)
  · exact logOptimalNopt_lift_mem_ray hN hwN σ (h₀ j') (hh j').1 (hh j').2.1 hpos hq.2.1
      (fun b hb => hpar q hpos hτ hq (fun j => b (Sum.inr j)) fun k => (hh j').2.2 k b hb)
      (by rw [hwN j']; push_cast; rfl)

private theorem logOptimalNopt_level_smul {R : Type*} [CommRing R] {n : ℕ} (z : Fin n → R)
    (ω : Fin n → ℝ) (r : ℝ) {c : ℝ} (hc : 0 < c) :
    valuativeLevel z (fun i => c * ω i) (c * r) = valuativeLevel z ω r := by
  have hc0 : c ≠ 0 := hc.ne'
  ext g
  constructor
  · intro hg v hv h0 t ht hz
    have h := hg v hv h0 (t / c) (div_nonneg ht hc.le) fun i => by
      refine le_trans (le_of_eq ?_) (hz i)
      congr 1
      field_simp
    refine le_trans (le_of_eq ?_) h
    congr 1
    field_simp
  · intro hg v hv h0 t ht hz
    have h := hg v hv h0 (c * t) (mul_nonneg hc.le ht) fun i => by
      refine le_trans (le_of_eq ?_) (hz i)
      congr 1
      ring
    refine le_trans (le_of_eq ?_) h
    congr 1
    ring

private theorem logOptimalNopt_one_lt_tau {ε : Fin s → ℝ} {t : ℝ} (ht : 1 < t)
    (hmem : t⁻¹ • ε ∈ logOmega (e := e) x Y w) : 1 < logTau D e x Y w ε := by
  have hle : ENNReal.ofReal t ≤ logTau D e x Y w ε :=
    le_iSup_of_le t (le_iSup_of_le (by linarith) (le_iSup_of_le hmem le_rfl))
  refine lt_of_lt_of_le ?_ hle
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 ht

private theorem logOptimalNopt_prod_X_pow {A : Type u} [CommRing A] (b : Fin a →₀ ℕ) :
    ∏ j, (MvPowerSeries.X j : MvPowerSeries (Fin a) A) ^ b j = MvPowerSeries.monomial b 1 := by
  rw [← MvPolynomial.coe_monomial, ← MvPolynomial.prod_X_pow_eq_monomial]
  rw [← Finsupp.prod, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [show ((∏ j, (MvPolynomial.X j) ^ b j : MvPolynomial (Fin a) A) : MvPowerSeries (Fin a) A) =
      MvPolynomial.coeToMvPowerSeries.ringHom (∏ j, (MvPolynomial.X j) ^ b j) from rfl, map_prod]
  simp only [map_pow, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X]

private theorem logOptimalNopt_restrict_mem {x : Fin m → D} {Y : Fin a → D} {N : ℕ}
    {nY : Fin a → ℕ} {nE : Fin s → ℕ} (hN : 0 < N) (hw : ∀ j, w j = (nY j : ℚ) / N) (l : ℕ)
    (P : MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
    (hP : ∀ b ∈ P.support, ∑ j, b (Sum.inl j) * nY j +
      ∑ j : {j : Fin s // 0 < nE j}, b (Sum.inr j) * nE j.1 = l * N) :
    logConeRestrict x Y e N nY nE P ∈ logSeriesIdeal w l := by
  rw [P.as_sum, map_sum]
  refine Ideal.sum_mem _ fun b hb => ?_
  have hb' := hP b hb
  simp only [logConeRestrict, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MvPolynomial.aeval_monomial]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type]
  by_cases hz : ∀ j, b (Sum.inr j) = 0
  · simp only [hz, pow_zero, Finset.prod_const_one, mul_one]
    apply Ideal.mul_mem_left
    apply Ideal.subset_span
    refine ⟨Finsupp.equivFunOnFinite.symm fun j => b (Sum.inl j), ?_, ?_⟩
    · have hsum : ∑ j, b (Sum.inl j) * nY j = l * N := by simpa [hz] using hb'
      have hsumR : ∑ j, ((b (Sum.inl j) : ℕ) : ℝ) * (nY j : ℝ) = (l : ℝ) * N := by
        exact_mod_cast hsum
      have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      have key : ∑ j, (((Finsupp.equivFunOnFinite.symm fun j => b (Sum.inl j)) j : ℕ) : ℝ) *
          ((w j : ℚ) : ℝ) = l := by
        simp only [Finsupp.coe_equivFunOnFinite_symm, hw, Rat.cast_div, Rat.cast_natCast]
        simp_rw [mul_div_assoc']
        rw [← Finset.sum_div, hsumR, mul_div_assoc, div_self hN'.ne', mul_one]
      exact key.ge
    · rw [← logOptimalNopt_prod_X_pow]
      rfl
  · push Not at hz
    obtain ⟨j, hj⟩ := hz
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [zero_pow hj]), mul_zero, mul_zero]
    exact Ideal.zero_mem _

private theorem logOptimalNopt_exists_of_one_lt_tau {ε : Fin s → ℝ}
    (h : 1 < logTau D e x Y w ε) : ∃ t : ℝ, 1 < t ∧ t⁻¹ • ε ∈ logOmega (e := e) x Y w := by
  unfold logTau at h
  obtain ⟨t, ht⟩ := lt_iSup_iff.1 h
  obtain ⟨ht0, ht⟩ := lt_iSup_iff.1 ht
  obtain ⟨hm, ht⟩ := lt_iSup_iff.1 ht
  refine ⟨t, ?_, hm⟩
  rwa [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff ht0] at ht

private theorem logOptimalNopt_common_denom {k : ℕ} (q : Fin k → ℚ) (hq : ∀ j, 0 ≤ q j) (M : ℕ)
    (hM : 0 < M) (hdvd : ∀ j, (q j).den ∣ M) : ∃ n : Fin k → ℕ, ∀ j, q j = (n j : ℚ) / M := by
  refine ⟨fun j => (q j).num.toNat * (M / (q j).den), fun j => ?_⟩
  have hnum : 0 ≤ (q j).num := Rat.num_nonneg.2 (hq j)
  obtain ⟨c, hc⟩ := hdvd j
  have hden : 0 < (q j).den := (q j).den_pos
  have hc' : M / (q j).den = c := by rw [hc, Nat.mul_div_cancel_left _ hden]
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hc
    omega
  have hcq : (c : ℚ) ≠ 0 := by exact_mod_cast hc0
  have hnumq : (((q j).num.toNat : ℕ) : ℚ) = ((q j).num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg hnum
  have hMq : (M : ℚ) = (q j).den * c := by rw [hc]; push_cast; ring
  simp only [hc']
  rw [Nat.cast_mul, hnumq, hMq, mul_div_mul_right _ _ hcq, Rat.num_div_den]

private theorem logOptimalNopt_setting (hD : IsLogGerm D e p₀ N₀)
    (hL : IsLogGermLift (e := e) g x Y u w) {ε : Fin s → ℝ}
    (hmem : ε ∈ logOmega (e := e) x Y w) (hs : 0 < s) {N : ℕ} {nY : Fin a → ℕ}
    {nE : Fin s → ℕ} (hN : 0 < N) (hwN : ∀ j, w j = (nY j : ℚ) / N)
    (hεN : ∀ j, ε j = (nE j : ℝ) / N) (hpos : ∀ j, 0 < nE j) :
    IsLogConeSetting (e := e) g p₀ N₀ x Y u w N nY nE := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hnY : ∀ j, 0 < nY j := fun j => by
    have h := (hL.2.2.1 j).1
    rw [hwN j] at h
    have hNq : (0 : ℚ) < N := by exact_mod_cast hN
    exact_mod_cast (div_pos_iff_of_pos_right hNq).1 h
  have hweights : Fin.append (fun j => (nY j : ℝ)) (fun j => (nE j : ℝ)) =
      fun k => (N : ℝ) * Fin.append (fun j => ((w j : ℚ) : ℝ)) ε k := by
    funext k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · simp only [Fin.append_left, hwN j, Rat.cast_div, Rat.cast_natCast]
      field_simp
    · simp only [Fin.append_right, hεN j]
      field_simp
  exact
    { germ := hD
      preLift := hL.isLogPreLift g hD
      N_pos := hN
      nY_pos := hnY
      mem := fun i => by
        have e2 := logOptimalNopt_level_smul (Fin.append Y e)
          (Fin.append (fun j => ((w j : ℚ) : ℝ)) ε) 1 hN'
        rw [mul_one] at e2
        rw [hweights, e2]
        exact hmem.2 i
      allowed := Or.inl ⟨⟨0, hs⟩, hpos _⟩
      lift := hL
      w_eq := hwN }

private theorem logOptimalNopt_setting_of_rat (hD : IsLogGerm D e p₀ N₀)
    (hL : IsLogGermLift (e := e) g x Y u w) (hs : 0 < s) (ε : Fin s → ℚ) (hε : ∀ j, 0 < ε j)
    (hmem : (fun j => (ε j : ℝ)) ∈ logOmega (e := e) x Y w) :
    ∃ (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ), 0 < N ∧ (∀ j, w j = (nY j : ℚ) / N) ∧
      (∀ j, (ε j : ℝ) = (nE j : ℝ) / N) ∧ (∀ j, 0 < nE j) ∧
      IsLogConeSetting (e := e) g p₀ N₀ x Y u w N nY nE := by
  obtain ⟨M, hMdef⟩ : ∃ M, M = (∏ j, (w j).den) * ∏ j, (ε j).den := ⟨_, rfl⟩
  have hM : 0 < M := by
    rw [hMdef]
    exact Nat.mul_pos (Finset.prod_pos fun j _ => (w j).den_pos)
      (Finset.prod_pos fun j _ => (ε j).den_pos)
  obtain ⟨nY, hwN⟩ := logOptimalNopt_common_denom w (fun j => (hL.2.2.1 j).1.le) M hM
    (fun j => hMdef ▸ Dvd.dvd.mul_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _)
  obtain ⟨nE, hεN⟩ := logOptimalNopt_common_denom ε (fun j => (hε j).le) M hM
    (fun j => hMdef ▸ Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _)
  have hεN' : ∀ j, (ε j : ℝ) = (nE j : ℝ) / M := fun j => by
    rw [hεN j]
    push_cast
    rfl
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hpos : ∀ j, 0 < nE j := fun j => by
    have h : (0 : ℝ) < ε j := by exact_mod_cast hε j
    rw [hεN' j] at h
    exact_mod_cast (div_pos_iff_of_pos_right hM').1 h
  exact ⟨M, nY, nE, hM, hwN, hεN', hpos, logOptimalNopt_setting g hD hL hmem hs hM hwN hεN' hpos⟩

private theorem logOptimalNopt_subset_of_rat (hD : IsLogGerm D e p₀ N₀) {m' a' f' : ℕ}
    {x' : Fin m' → D} {Y' : Fin a' → D} {u' : Fin f' → D} {w' : Fin a' → ℚ}
    (hL' : IsLogGermLift (e := e) g x' Y' u' w')
    (h : ∀ ε : Fin s → ℚ, (∀ j, 0 < ε j) → (fun j => (ε j : ℝ)) ∈ logOmega (e := e) x Y w →
      (fun j => (ε j : ℝ)) ∈ logOmega (e := e) x' Y' w') :
    logOmega (e := e) x Y w ⊆ logOmega (e := e) x' Y' w' := by
  intro ε hε
  have hbtw : ∀ (n : ℕ) (j : Fin s), ∃ r : ℚ, ε j < r ∧ (r : ℝ) < ε j + 1 / ((n : ℝ) + 1) :=
    fun n j => exists_rat_btwn (lt_add_of_pos_right _ Nat.one_div_pos_of_nat)
  choose r hr1 hr2 using hbtw
  have hmem : ∀ n, (fun j => (r n j : ℝ)) ∈ logOmega (e := e) x' Y' w' := fun n => by
    refine h (r n) (fun j => ?_) ?_
    · have := lt_of_le_of_lt (hε.1 j) (hr1 n j)
      exact_mod_cast this
    · have := logOmega_add_nonneg (e := e) hε (δ := fun j => (r n j : ℝ) - ε j)
        (fun j => (sub_pos.2 (hr1 n j)).le)
      convert this using 1
      funext j
      simp
  have ht : Filter.Tendsto (fun n => fun j => (r n j : ℝ)) Filter.atTop (nhds ε) := by
    refine tendsto_pi_nhds.2 fun j => ?_
    have h0 : Filter.Tendsto (fun n : ℕ => ε j + 1 / ((n : ℝ) + 1)) Filter.atTop (nhds (ε j)) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (ε j)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun n => (hr1 n j).le) (fun n => (hr2 n j).le)
  exact (logOmega_isClosed g hD hL').mem_of_tendsto ht (Filter.Eventually.of_forall hmem)

private theorem logOptimalNopt_solve_at (hD : IsLogGerm D e p₀ N₀)
    (hL : IsLogGermLift (e := e) g x Y u w) [NeZero Ng] (hNg : Ng = N₀)
    (hg : g.Good (ringChar (ResidueField D))) (ε : Fin s → ℚ) (hε : ∀ j, 0 < ε j)
    (h1 : logTau D e x Y w (fun j => (ε j : ℝ)) = 1)
    (hsolv : IsLogSolvableAt (e := e) g x Y w (fun j => (ε j : ℝ))) :
    ∃ (c : Fin m → D) (h : Fin a → D), IsLogGermLift (e := e) g (x - c) (Y + h) u w ∧
      (∃ t : ℝ, 1 < t ∧ t⁻¹ • (fun j => (ε j : ℝ)) ∈ logOmega (e := e) (x - c) (Y + h) w) ∧
      ∀ q, LogExposes (e := e) x Y w (fun j => (ε j : ℝ)) q →
        (∀ i, c i ∈ Ideal.span {z | ∃ (b : Fin a → ℕ) (γ : Fin s → ℕ), γ ≠ 0 ∧
          (∀ j, (γ j : ℝ) = (1 - ∑ k, (b k : ℝ) * (w k : ℝ)) * q j) ∧
            z = (∏ k, Y k ^ b k) * ∏ k, e k ^ γ k}) ∧
        ∀ j', h j' ∈ Ideal.span {z | ∃ (b : Fin a → ℕ) (γ : Fin s → ℕ), γ ≠ 0 ∧
          (∀ j, (γ j : ℝ) = ((w j' : ℝ) - ∑ k, (b k : ℝ) * (w k : ℝ)) * q j) ∧
            z = (∏ k, Y k ^ b k) * ∏ k, e k ^ γ k} := by
  obtain ⟨N, nY, nE, hN, hwN, hεN, hDom, F, hF, hsol⟩ := hsolv
  have := hDom
  have hεpos : ∀ j, 0 < (ε j : ℝ) := fun j => by exact_mod_cast hε j
  have hεN' : ∀ j, (ε j : ℝ) = (nE j : ℝ) / N := fun j => hεN j
  have hmem : (fun j => (ε j : ℝ)) ∈ logOmega (e := e) x Y w :=
    (logTau_one_le_iff g hD hL hεpos).2 h1.ge
  rcases Nat.eq_zero_or_pos s with hs | hs
  · subst hs
    have h2 : (2 : ℝ)⁻¹ • (fun j => (ε j : ℝ)) ∈ logOmega (e := e) x Y w := by
      convert hmem using 1
    exact absurd h1 (ne_of_gt (logOptimalNopt_one_lt_tau (by norm_num) h2))
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hpos : ∀ j, 0 < nE j := fun j => by
    have h := hεpos j
    rw [hεN' j] at h
    exact_mod_cast (div_pos_iff_of_pos_right hN').1 h
  have hS := logOptimalNopt_setting g hD hL hmem hs hN hwN hεN' hpos
  obtain ⟨F₀, hF₀, -, hhom, -⟩ := logCone_exists_system hS.toIsLogConeData
  have hdeg : F.deg = F₀.deg := hF.deg_eq.trans hF₀.deg_eq.symm
  have hfeq : ∀ i, F.f i = F₀.f i := fun i =>
    Polynomial.map_injective _ (IsFractionRing.injective _ _) ((hF.map_eq i).trans (hF₀.map_eq i).symm)
  have hopt' : logSystemInv g (F.map (logConeRestrict x Y e N nY nE)) =
      ENNReal.ofReal (g.psi fun j => (w j : ℝ)) :=
    logCone_restrict_inv_of_supp g hS hNg hg hF (by
      have he : (fun j => if 0 < nE j then e j else 0) = e := funext fun j => if_pos (hpos j)
      rw [he]
      exact hL.2.2.2.1.symm)
  have hadm : ∀ i l, 1 ≤ l → l ≤ F.deg →
      ((F.map (logConeRestrict x Y e N nY nE)).f i).coeff (F.deg - l) ∈ logSeriesIdeal w l := by
    intro i l _ hl
    rw [MonicSystem.map_f, Polynomial.coeff_map]
    refine logOptimalNopt_restrict_mem hN hwN l _ fun b hb => ?_
    rw [hfeq i, hdeg] at hb
    exact hhom i l b (hdeg ▸ hl) hb
  obtain ⟨c, h, -, -, hLift, ⟨t, ht, htmem⟩, hvert⟩ := logSolve g hS hNg hg F hF hsol hopt' hadm
  have hfun : (fun j => (nE j : ℝ) / N) = fun j => (ε j : ℝ) := funext fun j => (hεN' j).symm
  refine ⟨c, h, hLift, ⟨t, ht, ?_⟩, fun q hq => ?_⟩
  · convert htmem using 1
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, hεN' j]
    ring
  · rw [← hfun] at hq h1
    exact hvert hpos h1 q hq

private theorem logOptimalNopt_gamma_nonneg {q : Fin s → ℝ} (hq : q ∈ logGamma (e := e) x Y w)
    (j : Fin s) : 0 ≤ q j := by
  obtain ⟨N, nY, nE, -, -, -, -, hDom, F, -, i, l, b, -, -, -, -, hlt, hqj⟩ := hq
  rw [hqj j]
  split_ifs
  · exact div_nonneg (Nat.cast_nonneg _) (sub_pos.2 hlt).le
  · exact le_rfl

private theorem logOptimalNopt_monomial_mem_pow (b : Fin a → ℕ) (γ : Fin s → ℕ) {k : ℕ}
    (hk : k ≤ ∑ j, γ j) : (∏ j, Y j ^ b j) * ∏ j, e j ^ γ j ∈ Ideal.span (Set.range e) ^ k := by
  apply Ideal.mul_mem_left
  apply Ideal.pow_le_pow_right hk
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun j _ =>
    Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self (f := e) j)) _

private theorem logOptimalNopt_sum_ge {Nw : ℕ} (hNw : 0 < Nw) (kY : Fin a → ℕ)
    (hkY : ∀ j, (w j : ℝ) = kY j / Nw) (K : ℕ) {q : Fin s → ℝ} (hq : ∀ j, 0 ≤ q j)
    (b : Fin a → ℕ) (γ : Fin s → ℕ) (hγ : γ ≠ 0)
    (hγq : ∀ j, (γ j : ℝ) = ((K : ℝ) / Nw - ∑ k, (b k : ℝ) * (w k : ℝ)) * q j) {k : ℕ}
    (hk : (k : ℝ) * Nw ≤ ∑ j, q j) : k ≤ ∑ j, γ j := by
  have hNw' : (0 : ℝ) < Nw := by exact_mod_cast hNw
  set d := (K : ℝ) / Nw - ∑ k, (b k : ℝ) * (w k : ℝ) with hd
  have hsum : (∑ j, (γ j : ℝ)) = d * ∑ j, q j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => hγq j
  obtain ⟨j₀, hj₀⟩ : ∃ j, γ j ≠ 0 := by
    by_contra h
    push Not at h
    exact hγ (funext h)
  have hdpos : 0 < d := by
    have h0 : (0 : ℝ) < γ j₀ := by exact_mod_cast Nat.pos_of_ne_zero hj₀
    rw [hγq j₀] at h0
    by_contra hd'
    push Not at hd'
    exact absurd h0 (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg hd' (hq j₀)))
  set z : ℤ := (K : ℤ) - ∑ k, (b k : ℤ) * kY k with hz
  have hdz : d = (z : ℝ) / Nw := by
    rw [hd, hz]
    push_cast
    rw [sub_div, Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [hkY k]; ring
  have hz0 : (0 : ℝ) < z := by
    have := hdpos
    rw [hdz] at this
    exact (div_pos_iff_of_pos_right hNw').1 this
  have hz1 : (1 : ℝ) ≤ z := by
    have : (0 : ℤ) < z := by exact_mod_cast hz0
    exact_mod_cast this
  have hq0 : 0 ≤ ∑ j, q j := Finset.sum_nonneg fun j _ => hq j
  have hkR : (k : ℝ) ≤ ∑ j, (γ j : ℝ) := by
    rw [hsum, hdz]
    calc (k : ℝ) = k * Nw / Nw := by field_simp
      _ ≤ (∑ j, q j) / Nw := div_le_div_of_nonneg_right hk hNw'.le
      _ = 1 * (∑ j, q j) / Nw := by ring
      _ ≤ z * (∑ j, q j) / Nw := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hz1 hq0) hNw'.le
      _ = (z : ℝ) / Nw * ∑ j, q j := by ring
  exact_mod_cast hkR

private theorem logOptimalNopt_weight_ge {v : ℝ} (b : Fin a → ℕ) (γ : Fin s → ℕ)
    {q ε : Fin s → ℝ} (hε : ∀ j, 0 ≤ ε j)
    (hγq : ∀ j, (γ j : ℝ) = (v - ∑ k, (b k : ℝ) * (w k : ℝ)) * q j)
    (hqε : 1 ≤ ∑ j, q j * ε j) :
    v ≤ ∑ k, (b k : ℝ) * (w k : ℝ) + ∑ j, (γ j : ℝ) * ε j := by
  have hsum : ∑ j, (γ j : ℝ) * ε j = (v - ∑ k, (b k : ℝ) * (w k : ℝ)) * ∑ j, q j * ε j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hγq j]; ring
  have hnn : 0 ≤ ∑ j, (γ j : ℝ) * ε j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hε j)
  rcases le_or_gt 0 (v - ∑ k, (b k : ℝ) * (w k : ℝ)) with hd | hd
  · nlinarith [mul_le_mul_of_nonneg_left hqε hd]
  · linarith

private theorem logOptimalNopt_x_mem (ε : Fin s → ℝ) (i : Fin m) :
    x i ∈ logFiltration (e := e) x Y w ε 1 := by
  refine Ideal.subset_span ⟨Pi.single i 1, 0, 0, ?_, ?_⟩
  · simp [Pi.single_apply]
  · simp [Pi.single_apply, pow_ite]

private theorem logOptimalNopt_Y_mem (ε : Fin s → ℝ) (j : Fin a) :
    Y j ∈ logFiltration (e := e) x Y w ε (w j) := by
  refine Ideal.subset_span ⟨0, Pi.single j 1, 0, ?_, ?_⟩
  · simp [Pi.single_apply]
  · simp [Pi.single_apply, pow_ite]

private theorem logOptimalNopt_span_le {v : ℝ} {q ε : Fin s → ℝ} (hε : ∀ j, 0 ≤ ε j)
    (hqε : 1 ≤ ∑ j, q j * ε j) :
    Ideal.span {z | ∃ (b : Fin a → ℕ) (γ : Fin s → ℕ), γ ≠ 0 ∧
        (∀ j, (γ j : ℝ) = (v - ∑ k, (b k : ℝ) * (w k : ℝ)) * q j) ∧
          z = (∏ k, Y k ^ b k) * ∏ k, e k ^ γ k} ≤ logFiltration (e := e) x Y w ε v := by
  refine Ideal.span_le.2 fun z hz' => ?_
  obtain ⟨b, γ, -, hγq, hz⟩ := hz'
  refine Ideal.subset_span ⟨0, b, γ, ?_, ?_⟩
  · simpa using logOptimalNopt_weight_ge b γ hε hγq hqε
  · simp [hz]

private theorem logOptimalNopt_step (hD : IsLogGerm D e p₀ N₀)
    (hL : IsLogGermLift (e := e) g x Y u w) [NeZero Ng] (hNg : Ng = N₀)
    (hg : g.Good (ringChar (ResidueField D))) {Nw : ℕ} (hNw : 0 < Nw) (kY : Fin a → ℕ)
    (hkY : ∀ j, (w j : ℝ) = kY j / Nw) (ε : Fin s → ℚ) (hε : ∀ j, 0 < ε j)
    (h1 : logTau D e x Y w (fun j => (ε j : ℝ)) = 1) {q : Fin s → ℝ}
    (hq : LogExposes (e := e) x Y w (fun j => (ε j : ℝ)) q)
    (hsolv : IsLogSolvableAt (e := e) g x Y w (fun j => (ε j : ℝ))) :
    ∃ (c : Fin m → D) (h : Fin a → D), IsLogGermLift (e := e) g (x - c) (Y + h) u w ∧
      logOmega (e := e) x Y w ⊆ logOmega (e := e) (x - c) (Y + h) w ∧
      1 < logTau D e (x - c) (Y + h) w (fun j => (ε j : ℝ)) ∧
      ∀ k : ℕ, (k : ℝ) * Nw ≤ ∑ j, q j →
        (∀ i, c i ∈ Ideal.span (Set.range e) ^ k) ∧ ∀ j, h j ∈ Ideal.span (Set.range e) ^ k := by
  obtain ⟨c, h, hLift, ⟨t, ht, htmem⟩, hvert⟩ :=
    logOptimalNopt_solve_at g hD hL hNg hg ε hε h1 hsolv
  obtain ⟨hc, hh⟩ := hvert q hq
  have hqnn : ∀ j, 0 ≤ q j := logOptimalNopt_gamma_nonneg hq.1
  have hNw' : (0 : ℝ) < Nw := by exact_mod_cast hNw
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with hs | hs
    · subst hs
      have := hq.2.1
      simp at this
    · exact hs
  refine ⟨c, h, hLift, ?_, logOptimalNopt_one_lt_tau ht htmem, fun k hk => ⟨fun i => ?_, fun j' => ?_⟩⟩
  · apply logOptimalNopt_subset_of_rat g hD hLift
    intro ε₂ hε₂ hmem₂
    obtain ⟨N₂, nY₂, nE₂, -, -, hεN₂, -, hS₂⟩ :=
      logOptimalNopt_setting_of_rat g hD hL hs ε₂ hε₂ hmem₂
    have hqε : 1 ≤ ∑ j, q j * (ε₂ j : ℝ) := by
      have hh2 := hmem₂
      rw [(logOmega_eq_halfspaces g hD hL).1] at hh2
      exact hh2.2 q hq.1
    have hε₂eq : (fun j => (nE₂ j : ℝ) / N₂) = fun j => (ε₂ j : ℝ) :=
      funext fun j => (hεN₂ j).symm
    have hε₂nn : ∀ j, 0 ≤ (ε₂ j : ℝ) := fun j => by exact_mod_cast (hε₂ j).le
    have hx' : ∀ i, (x - c) i ∈ logFiltration (e := e) x Y w (fun j => (nE₂ j : ℝ) / N₂) 1 := by
      intro i
      rw [hε₂eq, Pi.sub_apply]
      refine Ideal.sub_mem _ (logOptimalNopt_x_mem _ i) ?_
      refine logOptimalNopt_span_le hε₂nn hqε ?_
      simpa using hc i
    have hY' : ∀ j, (Y + h) j ∈
        logFiltration (e := e) x Y w (fun j => (nE₂ j : ℝ) / N₂) (w j) := by
      intro j
      rw [hε₂eq, Pi.add_apply]
      exact Ideal.add_mem _ (logOptimalNopt_Y_mem _ j) (logOptimalNopt_span_le hε₂nn hqε (hh j))
    have hfin := (logCompare_change g hS₂ hNg hg hLift hx' hY').1
    rwa [hε₂eq] at hfin
  · refine (Ideal.span_le.2 fun z hz' => ?_) (hc i)
    obtain ⟨b, γ, hγ, hγq, hz⟩ := hz'
    rw [hz]
    refine logOptimalNopt_monomial_mem_pow b γ
      (logOptimalNopt_sum_ge hNw kY hkY Nw hqnn b γ hγ (fun j => ?_) hk)
    rw [hγq j, div_self hNw'.ne']
  · refine (Ideal.span_le.2 fun z hz' => ?_) (hh j')
    obtain ⟨b, γ, hγ, hγq, hz⟩ := hz'
    rw [hz]
    refine logOptimalNopt_monomial_mem_pow b γ
      (logOptimalNopt_sum_ge hNw kY hkY (kY j') hqnn b γ hγ (fun j => ?_) hk)
    rw [hγq j, hkY j']

theorem logSolvable_of_tau_lt (hD : IsLogGerm D e p₀ N₀) (hL : IsLogGermLift (e := e) g x Y u w)
    [NeZero Ng] (hNg : Ng = N₀) (hg : g.Good (ringChar (ResidueField D)))
    {m' a' f' : ℕ} {x' : Fin m' → D} {Y' : Fin a' → D} {u' : Fin f' → D} {w' : Fin a' → ℚ}
    (hL' : IsLogGermLift (e := e) g x' Y' u' w') (ε : Fin s → ℚ) (hε : ∀ j, 0 < ε j)
    (h1 : logTau D e x Y w (fun j => (ε j : ℝ)) = 1)
    (hlt : 1 < logTau D e x' Y' w' (fun j => (ε j : ℝ))) :
    IsLogSolvableAt (e := e) g x Y w (fun j => (ε j : ℝ)) := by
  have hεpos : ∀ j, 0 < (ε j : ℝ) := fun j => by exact_mod_cast hε j
  have hmem : (fun j => (ε j : ℝ)) ∈ logOmega (e := e) x Y w :=
    (logTau_one_le_iff g hD hL hεpos).2 h1.ge
  obtain ⟨t₀, ht₀, ht₀mem⟩ := logOptimalNopt_exists_of_one_lt_tau hlt
  rcases Nat.eq_zero_or_pos s with hs | hs
  · subst hs
    have h2 : (2 : ℝ)⁻¹ • (fun j => (ε j : ℝ)) ∈ logOmega (e := e) x Y w := by
      convert hmem using 1
    exact absurd h1 (ne_of_gt (logOptimalNopt_one_lt_tau (by norm_num) h2))
  obtain ⟨M, nY, nE, hM, hwN, hεN', hpos, hS⟩ := logOptimalNopt_setting_of_rat g hD hL hs ε hε hmem
  obtain ⟨-, κ, hκ, ⟨Φ⟩⟩ := logConeBase_equiv hS.toIsLogConeData
  let _ := hκ
  have : IsDomain (MvPowerSeries (Fin (f + (Finset.univ.filter fun j => nE j = 0).card)) κ) :=
    NoZeroDivisors.to_isDomain _
  have : IsDomain (logConeBase x Y e M nY nE) :=
    Function.Injective.isDomain Φ.toRingHom Φ.injective
  obtain ⟨F, hF, -⟩ := logCone_exists_system hS.toIsLogConeData
  have hmem' : (fun j => (nE j : ℝ) / M / t₀) ∈ logOmega (e := e) x' Y' w' := by
    convert ht₀mem using 1
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, hεN' j]
    rw [div_eq_inv_mul]
  exact ⟨M, nY, nE, hM, hwN, hεN', inferInstance, F, hF,
    logParts_inv_le_of_split g hS hNg hg hpos hL' ht₀ hmem' F hF⟩

private theorem logOptimalNopt_exists_shift {S : Set (Fin s → ℝ)} (hS : IsOpen S)
    {ε : Fin s → ℝ} (hε : ε ∈ S) : ∃ δ : ℝ, 0 < δ ∧ (fun j => ε j + δ) ∈ S := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hS ε hε
  refine ⟨r / 2, half_pos hr, hball ?_⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hr]
  intro j
  rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]
  linarith

private theorem logOptimalNopt_tau_pos (hD : IsLogGerm D e p₀ N₀)
    (hL : IsLogGermLift (e := e) g x Y u w) {ε : Fin s → ℝ} (hε : ∀ j, 0 < ε j) :
    0 < logTau D e x Y w ε := by
  obtain ⟨M, hM⟩ := logOmega_const_mem g hD hL
  rcases Nat.eq_zero_or_pos s with hs | hs
  · subst hs
    have h := hM (|M| + 1) (by linarith [le_abs_self M])
    have hmem : (1 : ℝ)⁻¹ • ε ∈ logOmega (e := e) x Y w := by
      convert h using 1
    refine lt_of_lt_of_le ?_ (le_iSup_of_le 1 (le_iSup_of_le one_pos (le_iSup_of_le hmem le_rfl)))
    simp
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  obtain ⟨j₀, hj₀⟩ := Finite.exists_min ε
  set t := ε j₀ / (|M| + 1) with ht
  have hM1 : 0 < |M| + 1 := by positivity
  have htpos : 0 < t := div_pos (hε j₀) hM1
  have hmem : t⁻¹ • ε ∈ logOmega (e := e) x Y w := by
    have h := hM (|M| + 1) (by linarith [le_abs_self M])
    have hδ : ∀ j, 0 ≤ (t⁻¹ • ε) j - (|M| + 1) := fun j => by
      have hj0 : ε j₀ ≠ 0 := (hε j₀).ne'
      rw [Pi.smul_apply, smul_eq_mul, ht, inv_div, sub_nonneg]
      calc |M| + 1 = (|M| + 1) / ε j₀ * ε j₀ := by field_simp
        _ ≤ (|M| + 1) / ε j₀ * ε j :=
          mul_le_mul_of_nonneg_left (hj₀ j) (div_nonneg hM1.le (hε j₀).le)
    have := logOmega_add_nonneg (e := e) (x := x) (Y := Y) (w := w) h hδ
    convert this using 1
    funext j
    simp
  refine lt_of_lt_of_le ?_ (le_iSup_of_le t (le_iSup_of_le htpos (le_iSup_of_le hmem le_rfl)))
  exact ENNReal.ofReal_pos.2 htpos

theorem logOptimal_optimal_of_no_solvable (hD : IsLogGerm D e p₀ N₀)
    (hL : IsLogGermLift (e := e) g x Y u w) [NeZero Ng] (hNg : Ng = N₀)
    (hg : g.Good (ringChar (ResidueField D)))
    (hno : ∀ ε : Fin s → ℚ, (∀ j, 0 < ε j) → logTau D e x Y w (fun j => (ε j : ℝ)) = 1 →
      (∃ q, LogExposes (e := e) x Y w (fun j => (ε j : ℝ)) q) →
        ¬ IsLogSolvableAt (e := e) g x Y w (fun j => (ε j : ℝ)))
    (m' a' f' : ℕ) (x' : Fin m' → D) (Y' : Fin a' → D) (u' : Fin f' → D) (w' : Fin a' → ℚ)
    (hL' : IsLogGermLift (e := e) g x' Y' u' w') :
    logOmega (e := e) x' Y' w' ⊆ logOmega (e := e) x Y w := by
  intro ε₀ hε₀
  by_contra hnot
  obtain ⟨M, hM⟩ := logOmega_const_mem g hD hL
  rcases Nat.eq_zero_or_pos s with hs | hs
  · subst hs
    exact hnot (by convert hM M le_rfl using 1)

  obtain ⟨δ, hδ, hδmem⟩ := logOptimalNopt_exists_shift (logOmega_isClosed g hD hL).isOpen_compl hnot
  set ε₁ : Fin s → ℝ := fun j => ε₀ j + δ with hε₁
  have hε₁pos : ∀ j, 0 < ε₁ j := fun j => by
    have := hε₀.1 j
    simp only [hε₁]
    linarith
  have hε₁L' : ε₁ ∈ logOmega (e := e) x' Y' w' :=
    logOmega_add_nonneg (e := e) hε₀ (δ := fun _ => δ) (fun _ => hδ.le)
  have hτ₁ : logTau D e x Y w ε₁ < 1 :=
    lt_of_not_ge fun h => hδmem ((logTau_one_le_iff g hD hL hε₁pos).2 h)
  have hfin : logTau D e x Y w ε₁ ≠ ⊤ := ne_top_of_lt hτ₁
  obtain ⟨-, hcont⟩ := logTau_continuousOn g hD hL hε₁pos hfin
  have hfinall := (logTau_continuousOn g hD hL hε₁pos hfin).1
  set O : Set (Fin s → ℝ) := {ε | ∀ j, 0 < ε j} with hO
  have hOopen : IsOpen O := by
    rw [hO, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)
  have hV : IsOpen (O ∩ (fun ε => (logTau D e x Y w ε).toReal) ⁻¹' Set.Iio 1) :=
    hcont.isOpen_inter_preimage hOopen isOpen_Iio
  have hε₁V : ε₁ ∈ O ∩ (fun ε => (logTau D e x Y w ε).toReal) ⁻¹' Set.Iio 1 := by
    refine ⟨hε₁pos, ?_⟩
    show (logTau D e x Y w ε₁).toReal < 1
    have := (ENNReal.toReal_lt_toReal hfin ENNReal.one_ne_top).2 hτ₁
    simpa using this
  obtain ⟨η, hη, hηmem⟩ := logOptimalNopt_exists_shift hV hε₁V
  set U : Set (Fin s → ℝ) := {ε | ∀ j, ε₁ j < ε j} ∩
    (O ∩ (fun ε => (logTau D e x Y w ε).toReal) ⁻¹' Set.Iio 1) with hU
  have hUopen : IsOpen U := by
    refine IsOpen.inter ?_ hV
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)
  have hUpos : ∀ ε ∈ U, ∀ j, 0 < ε j := fun ε hε => hε.2.1
  have hUne : U.Nonempty := ⟨_, fun j => show ε₁ j < ε₁ j + η by linarith, hηmem⟩
  have hΓ : (logGamma (e := e) x Y w).Nonempty := by
    by_contra hΓ
    rw [Set.not_nonempty_iff_eq_empty] at hΓ
    apply hδmem
    rw [(logOmega_eq_halfspaces g hD hL).1]
    exact ⟨fun j => (hε₁pos j).le, fun q hq => by rw [hΓ] at hq; exact hq.elim⟩
  obtain ⟨ε, hεU, hεfin, q, -, hexp⟩ := logExposing_dense g hD hL hΓ hUopen hUpos hUne
  have hεpos : ∀ j, 0 < (ε j : ℝ) := hUpos _ hεU
  have hεposQ : ∀ j, 0 < ε j := fun j => by exact_mod_cast hεpos j
  set t := (logTau D e x Y w (fun j => (ε j : ℝ))).toReal with ht
  have ht1 : t < 1 := hεU.2.2
  have htpos : 0 < t := ENNReal.toReal_pos (logOptimalNopt_tau_pos g hD hL hεpos).ne' hεfin
  have hτε : logTau D e x Y w (fun j => (ε j : ℝ)) = ENNReal.ofReal t := by
    rw [ht, ENNReal.ofReal_toReal hεfin]
  obtain ⟨γ, l, b, -, -, -, -, hform⟩ := logTau_eq_point g hD hL ε hεposQ hεfin
  set ρ : ℚ := (∑ j, (γ j : ℚ) * ε j) / ((l : ℚ) - ∑ j, (b j : ℚ) * w j) with hρ
  have hρt : (ρ : ℝ) = t := by
    rw [ht, hform, hρ]
    push_cast
    rfl
  set ε₂ : Fin s → ℚ := fun j => ε j / ρ with hε₂
  have hε₂cast : (fun j => (ε₂ j : ℝ)) = t⁻¹ • (fun j => (ε j : ℝ)) := by
    funext j
    simp only [hε₂, Rat.cast_div, hρt, Pi.smul_apply, smul_eq_mul]
    rw [div_eq_inv_mul]
  have hε₂pos : ∀ j, 0 < ε₂ j := fun j => by
    have : (0 : ℝ) < ε₂ j := by
      have h := congrFun hε₂cast j
      simp only [Pi.smul_apply, smul_eq_mul] at h
      rw [h]
      exact mul_pos (inv_pos.2 htpos) (hεpos j)
    exact_mod_cast this
  have hτ₂ : logTau D e x Y w (fun j => (ε₂ j : ℝ)) = 1 := by
    rw [hε₂cast, logTau_smul _ (inv_pos.2 htpos), hτε, ← ENNReal.ofReal_mul (inv_pos.2 htpos).le,
      inv_mul_cancel₀ htpos.ne', ENNReal.ofReal_one]
  have hεL' : (fun j => (ε j : ℝ)) ∈ logOmega (e := e) x' Y' w' := by
    have h := logOmega_add_nonneg (e := e) hε₁L'
      (δ := fun j => (ε j : ℝ) - ε₁ j) (fun j => (sub_pos.2 (hεU.1 j)).le)
    convert h using 1
    funext j
    simp
  have hτ'₂ : 1 < logTau D e x' Y' w' (fun j => (ε₂ j : ℝ)) := by
    rw [hε₂cast, logTau_smul _ (inv_pos.2 htpos)]
    have h1 : 1 ≤ logTau D e x' Y' w' (fun j => (ε j : ℝ)) :=
      (logTau_one_le_iff g hD hL' hεpos).1 hεL'
    have h2 : 1 < ENNReal.ofReal t⁻¹ := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (inv_pos.2 htpos)).2 (one_lt_inv₀ htpos |>.2 ht1)
    calc (1 : ℝ≥0∞) < ENNReal.ofReal t⁻¹ := h2
      _ = ENNReal.ofReal t⁻¹ * 1 := (mul_one _).symm
      _ ≤ ENNReal.ofReal t⁻¹ * logTau D e x' Y' w' (fun j => (ε j : ℝ)) := by gcongr
  have hexp₂ : ∃ q, LogExposes (e := e) x Y w (fun j => (ε₂ j : ℝ)) q := by
    refine ⟨q, ?_⟩
    convert hexp using 1
    rw [hε₂cast]
    funext j
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_eq_inv_mul]
  exact hno ε₂ hε₂pos hτ₂ hexp₂
    (logSolvable_of_tau_lt g hD hL hNg hg hL' ε₂ hε₂pos hτ₂ hτ'₂)

theorem logOptimal_of_not_solvable (hD : IsLogGerm D e p₀ N₀)
    (hL : IsLogGermLift (e := e) g x Y u w) [NeZero Ng] (hNg : Ng = N₀)
    (hg : g.Good (ringChar (ResidueField D)))
    (hns : ∀ ε : Fin s → ℚ, (∀ j, 0 < ε j) → logTau D e x Y w (fun j => (ε j : ℝ)) = 1 →
      ¬ IsLogSolvableAt (e := e) g x Y w (fun j => (ε j : ℝ))) :
    ∀ (m' a' f' : ℕ) (x' : Fin m' → D) (Y' : Fin a' → D) (u' : Fin f' → D) (w' : Fin a' → ℚ),
      IsLogGermLift (e := e) g x' Y' u' w' → logOmega (e := e) x' Y' w' ⊆ logOmega (e := e) x Y w :=
  logOptimal_optimal_of_no_solvable g hD hL hNg hg fun ε hε h1 _ => hns ε hε h1

private theorem logOptimalNopt_filtration_anti (ε : Fin s → ℝ) {r r' : ℝ} (h : r ≤ r') :
    logFiltration (e := e) x Y w ε r' ≤ logFiltration (e := e) x Y w ε r := by
  refine Ideal.span_mono fun z hz => ?_
  obtain ⟨α, β, γ, hw, hg⟩ := hz
  exact ⟨α, β, γ, h.trans hw, hg⟩

private theorem logOptimalNopt_filtration_mul (ε : Fin s → ℝ) (r r' : ℝ) :
    logFiltration (e := e) x Y w ε r * logFiltration (e := e) x Y w ε r' ≤
      logFiltration (e := e) x Y w ε (r + r') := by
  unfold logFiltration
  rw [Ideal.span_mul_span']
  apply Ideal.span_mono
  rintro _ ⟨_, ⟨α, β, γ, hw, rfl⟩, _, ⟨α', β', γ', hw', rfl⟩, rfl⟩
  refine ⟨α + α', β + β', γ + γ', ?_, ?_⟩
  · simp only [Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    linarith
  · simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
    ring

private theorem logOptimalNopt_pow_le_filtration {ε : Fin s → ℝ} {δ : ℝ} (_hδ : 0 ≤ δ)
    (hεδ : ∀ j, δ ≤ ε j) (k : ℕ) :
    Ideal.span (Set.range e) ^ k ≤ logFiltration (e := e) x Y w ε (k * δ) := by
  induction k with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
    exact Ideal.subset_span ⟨0, 0, 0, by simp, by simp⟩
  | succ k ih =>
    have he : Ideal.span (Set.range e) ≤ logFiltration (e := e) x Y w ε δ := by
      refine Ideal.span_le.2 fun z hz => ?_
      obtain ⟨j, rfl⟩ := hz
      refine Ideal.subset_span ⟨0, 0, Pi.single j 1, ?_, ?_⟩
      · simpa [Pi.single_apply] using hεδ j
      · simp [Pi.single_apply, pow_ite]
    calc Ideal.span (Set.range e) ^ (k + 1) = Ideal.span (Set.range e) ^ k * Ideal.span (Set.range e) :=
          pow_succ _ _
      _ ≤ logFiltration (e := e) x Y w ε (k * δ) * logFiltration (e := e) x Y w ε δ :=
          Ideal.mul_mono ih he
      _ ≤ logFiltration (e := e) x Y w ε (k * δ + δ) := logOptimalNopt_filtration_mul ε _ _
      _ = logFiltration (e := e) x Y w ε (((k + 1 : ℕ) : ℝ) * δ) := by push_cast; ring_nf

private theorem logOptimalNopt_pow_mem {ε : Fin s → ℝ} {r : ℝ} {k : ℕ} (hk0 : 0 < k)
    (hr : 0 ≤ r) (hk : ∀ j, r ≤ k * ε j) {z : D} (hz : z ∈ Ideal.span (Set.range e) ^ k) :
    z ∈ logFiltration (e := e) x Y w ε r := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have h := logOptimalNopt_pow_le_filtration (x := x) (Y := Y) (w := w) (ε := ε) (δ := r / k)
    (div_nonneg hr hkR.le) (fun j => by rw [div_le_iff₀ hkR]; linarith [hk j]) k hz
  have hrk : (k : ℝ) * (r / k) = r := by field_simp
  rwa [hrk] at h

private theorem logOptimalNopt_gamma_den (hD : IsLogGerm D e p₀ N₀)
    (hL : IsLogGermLift (e := e) g x Y u w) {Nw : ℕ} (hNw : 0 < Nw) (kY : Fin a → ℕ)
    (hkY : ∀ j, (w j : ℝ) = kY j / Nw) {q : Fin s → ℝ} (hq : q ∈ logGamma (e := e) x Y w)
    (j : Fin s) : ∃ z : ℕ, q j = z / (logMu D e * Nw).factorial := by
  obtain ⟨N, nY, nE, hN, hwN, hpos, hτ, hDom, F, hF, i, l, b, hl1, hlμ, -, hex, hlt, hqj⟩ := hq
  have := hDom
  have hs : 0 < s := by
    obtain ⟨j', -⟩ := hex
    exact j'.1.pos
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hNw' : (0 : ℝ) < Nw := by exact_mod_cast hNw
  have hmem : (fun j => (nE j : ℝ) / N) ∈ logOmega (e := e) x Y w :=
    (logTau_one_le_iff g hD hL fun j => div_pos (by exact_mod_cast hpos j) hN').2 hτ.ge
  have hS := logOptimalNopt_setting g hD hL hmem hs hN hwN (fun j => rfl) hpos
  have hdeg : F.deg = logMu D e := hF.deg_eq.trans (logCone_rank hS.toIsLogConeData)
  rw [hqj j]
  split_ifs with hj
  · set K : ℤ := (l : ℤ) * Nw - ∑ k, (b (Sum.inl k) : ℤ) * kY k with hK
    have hKeq : (l : ℝ) - ∑ k, (b (Sum.inl k) : ℝ) * (w k : ℝ) = (K : ℝ) / Nw := by
      rw [hK]
      push_cast
      rw [sub_div, Finset.sum_div, mul_div_assoc, div_self hNw'.ne', mul_one]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by rw [hkY k]; ring
    have hK0 : 0 < K := by
      have h0 : (0 : ℝ) < K / Nw := by rw [← hKeq]; linarith
      exact_mod_cast (div_pos_iff_of_pos_right hNw').1 h0
    have hsum0 : 0 ≤ ∑ k, (b (Sum.inl k) : ℤ) * kY k :=
      Finset.sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hlμ' : (l : ℤ) ≤ logMu D e := by exact_mod_cast hdeg ▸ hlμ
    have hKle : K ≤ (logMu D e : ℤ) * Nw := by
      rw [hK]
      nlinarith [Nat.cast_nonneg (α := ℤ) Nw]
    have hKn : 0 < K.toNat := by omega
    have hKn2 : K.toNat ≤ logMu D e * Nw := by
      have : (K.toNat : ℤ) ≤ (logMu D e * Nw : ℕ) := by push_cast; omega
      exact_mod_cast this
    obtain ⟨c, hc⟩ := Nat.dvd_factorial hKn hKn2
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hc
      exact Nat.factorial_ne_zero _ hc
    have hKR : ((K.toNat : ℕ) : ℝ) = (K : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hK0.le
    refine ⟨b (Sum.inr ⟨j, hj⟩) * Nw * c, ?_⟩
    rw [hKeq, hc]
    push_cast
    rw [hKR]
    have hK0R : (K : ℝ) ≠ 0 := by exact_mod_cast hK0.ne'
    have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc0
    field_simp
  · exact ⟨0, by simp⟩

private theorem logOptimalNopt_finite_den (D0 : ℕ) (hD0 : 0 < D0) (B : ℝ) :
    {q : Fin s → ℝ | (∀ j, ∃ z : ℕ, q j = z / D0) ∧ ∑ j, q j ≤ B}.Finite := by
  have hD0' : (0 : ℝ) < D0 := by exact_mod_cast hD0
  refine (Set.finite_range fun z : Fin s → Fin (⌊(D0 : ℝ) * B⌋₊ + 1) =>
    fun j => ((z j : ℕ) : ℝ) / D0).subset ?_
  rintro q ⟨hz, hB⟩
  choose z hz using hz
  have hq0 : ∀ j, 0 ≤ q j := fun j => by rw [hz j]; positivity
  refine ⟨fun j => ⟨z j, ?_⟩, funext fun j => (hz j).symm⟩
  have h1 : q j ≤ ∑ j, q j := Finset.single_le_sum (fun k _ => hq0 k) (Finset.mem_univ j)
  have h2 : (z j : ℝ) = D0 * q j := by rw [hz j]; field_simp
  have h3 : (z j : ℝ) ≤ D0 * B := by
    rw [h2]
    exact mul_le_mul_of_nonneg_left (h1.trans hB) hD0'.le
  exact Nat.lt_succ_of_le (Nat.le_floor h3)

theorem logOptimal_exists [NeZero N₀] (g : Gauge N₀) (hg : g.Good (ringChar (ResidueField D)))
    (hD : IsLogGerm D e p₀ N₀) :
    ∃ (m a f : ℕ) (x : Fin m → D) (Y : Fin a → D) (u : Fin f → D) (w : Fin a → ℚ),
      IsLogGermLift (e := e) g x Y u w ∧
      ∀ (m' a' f' : ℕ) (x' : Fin m' → D) (Y' : Fin a' → D) (u' : Fin f' → D) (w' : Fin a' → ℚ),
        IsLogGermLift (e := e) g x' Y' u' w' →
          logOmega (e := e) x' Y' w' ⊆ logOmega (e := e) x Y w := by
  classical
  obtain ⟨-, m, a, f, x₀, Y₀, u, w, hL₀⟩ := logGerm_exists_lift g hg hD
  obtain ⟨Nw, hNwdef⟩ : ∃ Nw, Nw = ∏ j, (w j).den := ⟨_, rfl⟩
  have hNw : 0 < Nw := hNwdef ▸ Finset.prod_pos fun j _ => (w j).den_pos
  have hNw' : (0 : ℝ) < Nw := by exact_mod_cast hNw
  obtain ⟨kY, hkYq⟩ := logOptimalNopt_common_denom w (fun j => (hL₀.2.2.1 j).1.le) Nw hNw
    (fun j => hNwdef ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
  have hkY : ∀ j, (w j : ℝ) = kY j / Nw := fun j => by rw [hkYq j]; push_cast; rfl
  have hD0 : 0 < (logMu D e * Nw).factorial := Nat.factorial_pos _

  let Cand : (Fin m → D) → (Fin a → D) → (Fin s → ℝ) → (Fin s → ℚ) → Prop := fun x Y q ε =>
    (∀ j, 0 < ε j) ∧ logTau D e x Y w (fun j => (ε j : ℝ)) = 1 ∧
      LogExposes (e := e) x Y w (fun j => (ε j : ℝ)) q ∧
      IsLogSolvableAt (e := e) g x Y w (fun j => (ε j : ℝ))
  have hstep : ∀ (x : Fin m → D) (Y : Fin a → D), IsLogGermLift (e := e) g x Y u w →
      (∃ q ε, Cand x Y q ε) →
      ∃ (x' : Fin m → D) (Y' : Fin a → D) (q : Fin s → ℝ) (ε : Fin s → ℚ),
        Cand x Y q ε ∧ (∀ q' ε', Cand x Y q' ε' → ∑ j, q j ≤ ∑ j, q' j) ∧
        IsLogGermLift (e := e) g x' Y' u w ∧
        logOmega (e := e) x Y w ⊆ logOmega (e := e) x' Y' w ∧
        1 < logTau D e x' Y' w (fun j => (ε j : ℝ)) ∧
        ∀ k : ℕ, (k : ℝ) * Nw ≤ ∑ j, q j →
          (∀ i, x' i - x i ∈ Ideal.span (Set.range e) ^ k) ∧
          ∀ j, Y' j - Y j ∈ Ideal.span (Set.range e) ^ k := by
    intro x Y hL hex
    have hfin : {q | ∃ ε, Cand x Y q ε}.Finite := by
      refine (logOmega_eq_halfspaces g hD hL).2.2.2.subset fun q hq => ?_
      obtain ⟨ε, hε, -, hexp, -⟩ := hq
      exact ⟨ε, hε, hexp⟩
    obtain ⟨q₁, ε₁, hc₁⟩ := hex
    obtain ⟨q, ⟨ε, hc⟩, hmin⟩ := Set.exists_min_image _ (fun q => ∑ j, q j) hfin ⟨q₁, ε₁, hc₁⟩
    obtain ⟨c, h, hLift, hsub, hτ, hbd⟩ :=
      logOptimalNopt_step g hD hL rfl hg hNw kY hkY ε hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
    refine ⟨x - c, Y + h, q, ε, hc, fun q' ε' hc' => hmin q' ⟨ε', hc'⟩, hLift, hsub, hτ,
      fun k hk => ⟨fun i => ?_, fun j => ?_⟩⟩
    · have e1 : (x - c) i - x i = -c i := by simp
      rw [e1]
      exact Submodule.neg_mem _ ((hbd k hk).1 i)
    · have e1 : (Y + h) j - Y j = h j := by simp
      rw [e1]
      exact (hbd k hk).2 j
  choose X Yn Q E hc hmin hlift hsub hτ hbd using hstep
  let St := {p : (Fin m → D) × (Fin a → D) // IsLogGermLift (e := e) g p.1 p.2 u w}
  let nxt : St → St := fun p => if h : ∃ q ε, Cand p.1.1 p.1.2 q ε then
    ⟨(X p.1.1 p.1.2 p.2 h, Yn p.1.1 p.1.2 p.2 h), hlift p.1.1 p.1.2 p.2 h⟩ else p
  let sq : ℕ → St := fun n => nxt^[n] ⟨(x₀, Y₀), hL₀⟩
  by_cases hstop : ∃ n, ¬ ∃ q ε, Cand (sq n).1.1 (sq n).1.2 q ε
  · obtain ⟨n, hn⟩ := hstop
    refine ⟨m, a, f, (sq n).1.1, (sq n).1.2, u, w, (sq n).2, ?_⟩
    exact logOptimal_optimal_of_no_solvable g hD (sq n).2 rfl hg
      (fun ε hε h1 hq hs => hn (let ⟨q, hq⟩ := hq; ⟨q, ε, hε, h1, hq, hs⟩))
  push Not at hstop

  have hs : 0 < s := by
    obtain ⟨q, ε, -, -, hq, -⟩ := hstop 0
    rcases Nat.eq_zero_or_pos s with hs | hs
    · subst hs
      have := hq.2.1
      simp at this
    · exact hs
  have hnext : ∀ n, sq (n + 1) = ⟨(X (sq n).1.1 (sq n).1.2 (sq n).2 (hstop n),
      Yn (sq n).1.1 (sq n).1.2 (sq n).2 (hstop n)), hlift _ _ (sq n).2 (hstop n)⟩ := by
    intro n
    show nxt^[n + 1] _ = _
    rw [Function.iterate_succ_apply']
    exact dif_pos (hstop n)
  have hx1 : ∀ n, (sq (n + 1)).1.1 = X (sq n).1.1 (sq n).1.2 (sq n).2 (hstop n) :=
    fun n => by rw [hnext n]
  have hY1 : ∀ n, (sq (n + 1)).1.2 = Yn (sq n).1.1 (sq n).1.2 (sq n).2 (hstop n) :=
    fun n => by rw [hnext n]
  set qs : ℕ → Fin s → ℝ := fun n => Q (sq n).1.1 (sq n).1.2 (sq n).2 (hstop n) with hqs
  set εs : ℕ → Fin s → ℚ := fun n => E (sq n).1.1 (sq n).1.2 (sq n).2 (hstop n) with hεs
  have hΩ1 : ∀ n, logOmega (e := e) (sq n).1.1 (sq n).1.2 w ⊆
      logOmega (e := e) (sq (n + 1)).1.1 (sq (n + 1)).1.2 w := fun n => by
    rw [hx1 n, hY1 n]
    exact hsub _ _ _ _
  have hΩmono : ∀ n n', n ≤ n' → logOmega (e := e) (sq n).1.1 (sq n).1.2 w ⊆
      logOmega (e := e) (sq n').1.1 (sq n').1.2 w := by
    intro n n' hnn'
    induction n', hnn' using Nat.le_induction with
    | base => exact subset_rfl
    | succ n' _ ih => exact ih.trans (hΩ1 n')
  have hqΓ : ∀ n, qs n ∈ logGamma (e := e) (sq n).1.1 (sq n).1.2 w :=
    fun n => (hc _ _ _ _).2.2.1.1
  have hqnot : ∀ n n', n < n' → qs n ∉ logGamma (e := e) (sq n').1.1 (sq n').1.2 w := by
    intro n n' hnn' hq'
    have hτn := hτ _ _ (sq n).2 (hstop n)
    rw [← hx1 n, ← hY1 n] at hτn
    obtain ⟨t, ht, htm⟩ := logOptimalNopt_exists_of_one_lt_tau hτn
    have htm' := hΩmono (n + 1) n' hnn' htm
    rw [(logOmega_eq_halfspaces g hD (sq n').2).1] at htm'
    have h1 := htm'.2 _ hq'
    have hexp := (hc _ _ (sq n).2 (hstop n)).2.2.1.2.1
    have hcalc : ∑ j, qs n j * (t⁻¹ • fun j => (εs n j : ℝ)) j = t⁻¹ := by
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [show (∑ j, qs n j * (t⁻¹ * (εs n j : ℝ))) = t⁻¹ * ∑ j, qs n j * (εs n j : ℝ) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring]
      rw [hexp, mul_one]
    rw [hcalc] at h1
    have : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht
    linarith
  have hinj : Function.Injective qs := by
    intro n n' h
    by_contra hne
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact hqnot n n' h' (h ▸ hqΓ n')
    · exact hqnot n' n h' (h.symm ▸ hqΓ n)
  have hden : ∀ n j, ∃ z : ℕ, qs n j = z / (logMu D e * Nw).factorial :=
    fun n j => logOptimalNopt_gamma_den g hD (sq n).2 hNw kY hkY (hqΓ n) j
  have hqnn : ∀ n j, 0 ≤ qs n j := fun n j => logOptimalNopt_gamma_nonneg (hqΓ n) j
  have htend : Filter.Tendsto (fun n => ∑ j, qs n j) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.2 fun B => ?_
    have hfin := (logOptimalNopt_finite_den (s := s) _ hD0 B).preimage hinj.injOn
    have h := hfin.eventually_cofinite_notMem
    rw [Nat.cofinite_eq_atTop] at h
    exact h.mono fun n hn => le_of_lt (not_le.1 fun hle => hn ⟨hden n, hle⟩)

  set kk : ℕ → ℕ := fun n => ⌊(∑ j, qs n j) / Nw⌋₊ with hkk
  have hkkle : ∀ n, (kk n : ℝ) * Nw ≤ ∑ j, qs n j := fun n => by
    have h0 : 0 ≤ (∑ j, qs n j) / Nw :=
      div_nonneg (Finset.sum_nonneg fun j _ => hqnn n j) hNw'.le
    have := Nat.floor_le h0
    rwa [le_div_iff₀ hNw'] at this
  have hkkt : Filter.Tendsto kk Filter.atTop Filter.atTop :=
    tendsto_nat_floor_atTop.comp (htend.atTop_div_const hNw')
  set jj : ℕ → ℕ := fun n => sInf (kk '' Set.Ici n) with hjj
  have hjjle : ∀ n, jj n ≤ kk n := fun n => Nat.sInf_le ⟨n, Set.mem_Ici.2 le_rfl, rfl⟩
  have hjjmono : Monotone jj := by
    intro n n' hnn'
    refine le_csInf ⟨kk n', n', Set.mem_Ici.2 le_rfl, rfl⟩ fun b hb => ?_
    obtain ⟨n'', hn'', rfl⟩ := hb
    exact Nat.sInf_le ⟨n'', Set.mem_Ici.2 (hnn'.trans hn''), rfl⟩
  have hjjt : Filter.Tendsto jj Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.2 fun B => ?_
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 (Filter.tendsto_atTop.1 hkkt B)
    refine Filter.eventually_atTop.2 ⟨N₁, fun n hn => ?_⟩
    refine le_csInf ⟨kk n, n, Set.mem_Ici.2 le_rfl, rfl⟩ fun b hb => ?_
    obtain ⟨n'', hn'', rfl⟩ := hb
    exact hN₁ n'' (hn.trans hn'')
  have hstepx : ∀ n i, (sq (n + 1)).1.1 i - (sq n).1.1 i ∈ Ideal.span (Set.range e) ^ jj n := by
    intro n i
    rw [hx1 n]
    refine ((hbd _ _ (sq n).2 (hstop n) (jj n) ?_).1 i)
    exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hjjle n) hNw'.le) (hkkle n)
  have hstepY : ∀ n j, (sq (n + 1)).1.2 j - (sq n).1.2 j ∈ Ideal.span (Set.range e) ^ jj n := by
    intro n j
    rw [hY1 n]
    refine ((hbd _ _ (sq n).2 (hstop n) (jj n) ?_).2 j)
    exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hjjle n) hNw'.le) (hkkle n)

  obtain ⟨xS, hxS⟩ := logParts_limit hD (fun n => (sq n).1.1) jj hjjmono hjjt hstepx
  obtain ⟨YS, hYS⟩ := logParts_limit hD (fun n => (sq n).1.2) jj hjjmono hjjt hstepY
  obtain ⟨n₁, hn₁⟩ := (hjjt.eventually_ge_atTop 1).exists
  have hLS : IsLogGermLift (e := e) g xS YS u w :=
    logLift_of_sub_mem g hD (sq n₁).2 (fun i => Ideal.pow_le_self (by omega) (hxS n₁ i))
      (fun j => Ideal.pow_le_self (by omega) (hYS n₁ j))
  have hw1 : ∀ j, (w j : ℝ) ≤ 1 := fun j => by exact_mod_cast (hL₀.2.2.1 j).2

  have hno : ∀ ε : Fin s → ℚ, (∀ j, 0 < ε j) → logTau D e xS YS w (fun j => (ε j : ℝ)) = 1 →
      (∃ q, LogExposes (e := e) xS YS w (fun j => (ε j : ℝ)) q) →
        ¬ IsLogSolvableAt (e := e) g xS YS w (fun j => (ε j : ℝ)) := by
    rintro ε hε h1 ⟨q, hq⟩ hsolv
    have hεpos : ∀ j, 0 < (ε j : ℝ) := fun j => by exact_mod_cast hε j
    have hev : ∀ᶠ n in Filter.atTop, ∀ j, (2 : ℝ) ≤ jj n * ε j := by
      refine Filter.eventually_all.2 fun j => ?_
      have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hjjt
      refine (ht.eventually_ge_atTop (2 / ε j)).mono fun n hn => ?_
      have := (div_le_iff₀ (hεpos j)).1 hn
      simpa using this
    obtain ⟨n, hn2, hnq⟩ := (hev.and (htend.eventually_gt_atTop (∑ j, q j))).exists
    have hjpos : 0 < jj n := by
      by_contra h0
      push Not at h0
      have := hn2 ⟨0, hs⟩
      rw [Nat.le_zero.1 h0] at this
      norm_num at this
    obtain ⟨h1n, hqn⟩ := logParts_exposes_congr g hD (sq n).2 rfl hg hLS (jj n) (hxS n) (hYS n)
      ε hε hn2 h1 hq
    have hsn : IsLogSolvableAt (e := e) g (sq n).1.1 (sq n).1.2 w (fun j => (ε j : ℝ)) := by
      obtain ⟨N, nY, nE, hN, hwN, hεN, hDom, F, hF, hsol⟩ := hsolv
      have := hDom
      have hεN' : ∀ j, (ε j : ℝ) = (nE j : ℝ) / N := fun j => hεN j
      have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      have hpos : ∀ j, 0 < nE j := fun j => by
        have h := hεpos j
        rw [hεN' j] at h
        exact_mod_cast (div_pos_iff_of_pos_right hN').1 h
      have hmS : (fun j => (ε j : ℝ)) ∈ logOmega (e := e) xS YS w :=
        (logTau_one_le_iff g hD hLS hεpos).2 h1.ge
      have hmn : (fun j => (ε j : ℝ)) ∈ logOmega (e := e) (sq n).1.1 (sq n).1.2 w :=
        (logTau_one_le_iff g hD (sq n).2 hεpos).2 h1n.ge
      have hSS := logOptimalNopt_setting g hD hLS hmS hs hN hwN hεN' hpos
      have hSn := logOptimalNopt_setting g hD (sq n).2 hmn hs hN hwN hεN' hpos
      have heq : (fun j => (nE j : ℝ) / N) = fun j => (ε j : ℝ) := funext fun j => (hεN' j).symm
      have hN1 : (1 : ℝ) / N ≤ 1 := by
        rw [div_le_one hN']
        exact_mod_cast hN
      have hx : ∀ i, (sq n).1.1 i - xS i ∈
          logFiltration (e := e) xS YS w (fun j => (nE j : ℝ) / N) (1 + 1 / N) := by
        intro i
        rw [heq]
        have hmem := Submodule.neg_mem _ (hxS n i)
        rw [neg_sub] at hmem
        exact logOptimalNopt_pow_mem hjpos (by positivity)
          (fun j => le_trans (by linarith) (hn2 j)) hmem
      have hY : ∀ j, (sq n).1.2 j - YS j ∈
          logFiltration (e := e) xS YS w (fun j => (nE j : ℝ) / N) ((w j : ℝ) + 1 / N) := by
        intro j
        rw [heq]
        have hmem := Submodule.neg_mem _ (hYS n j)
        rw [neg_sub] at hmem
        have hw0 : (0 : ℝ) ≤ w j := by exact_mod_cast (hL₀.2.2.1 j).1.le
        exact logOptimalNopt_pow_mem hjpos (by positivity)
          (fun j' => le_trans (by linarith [hw1 j]) (hn2 j')) hmem
      obtain ⟨hDom', F', hF', -, hinv⟩ := logParts_cone_congr g hSS hSn hx hY F hF
      exact ⟨N, nY, nE, hN, hwN, hεN, hDom', F', hF', hinv ▸ hsol⟩
    have := hmin _ _ (sq n).2 (hstop n) q ε ⟨hε, h1n, hqn, hsn⟩
    have hqsn : qs n = Q (sq n).1.1 (sq n).1.2 (sq n).2 (hstop n) := rfl
    rw [← hqsn] at this
    linarith
  exact ⟨m, a, f, xS, YS, u, w, hLS, logOptimal_optimal_of_no_solvable g hD hLS rfl hg hno⟩

theorem logOptimal_not_solvable (hD : IsLogGerm D e p₀ N₀) (hL : IsLogGermLift (e := e) g x Y u w)
    [NeZero Ng] (hNg : Ng = N₀) (hg : g.Good (ringChar (ResidueField D)))
    (hopt : ∀ (m' a' f' : ℕ) (x' : Fin m' → D) (Y' : Fin a' → D) (u' : Fin f' → D)
      (w' : Fin a' → ℚ), IsLogGermLift (e := e) g x' Y' u' w' →
        logOmega (e := e) x' Y' w' ⊆ logOmega (e := e) x Y w)
    (ε : Fin s → ℚ) (hε : ∀ j, 0 < ε j) (h1 : logTau D e x Y w (fun j => (ε j : ℝ)) = 1) :
    ¬ IsLogSolvableAt (e := e) g x Y w (fun j => (ε j : ℝ)) := by
  intro hsolv
  obtain ⟨c, h, hLift, ⟨t, ht, htmem⟩, -⟩ := logOptimalNopt_solve_at g hD hL hNg hg ε hε h1 hsolv
  exact absurd h1
    (ne_of_gt (logOptimalNopt_one_lt_tau ht (hopt m a f (x - c) (Y + h) u w hLift htmem)))

private theorem logOptimalNopt2_common_denom {k : ℕ} (q : Fin k → ℚ) (hq : ∀ j, 0 ≤ q j) (M : ℕ)
    (hM : 0 < M) (hdvd : ∀ j, (q j).den ∣ M) : ∃ n : Fin k → ℕ, ∀ j, q j = (n j : ℚ) / M := by
  refine ⟨fun j => (q j).num.toNat * (M / (q j).den), fun j => ?_⟩
  have hnum : 0 ≤ (q j).num := Rat.num_nonneg.2 (hq j)
  obtain ⟨c, hc⟩ := hdvd j
  have hden : 0 < (q j).den := (q j).den_pos
  have hc' : M / (q j).den = c := by rw [hc, Nat.mul_div_cancel_left _ hden]
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hc
    omega
  have hcq : (c : ℚ) ≠ 0 := by exact_mod_cast hc0
  have hnumq : (((q j).num.toNat : ℕ) : ℚ) = ((q j).num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg hnum
  have hMq : (M : ℚ) = (q j).den * c := by rw [hc]; push_cast; ring
  simp only [hc']
  rw [Nat.cast_mul, hnumq, hMq, mul_div_mul_right _ _ hcq, Rat.num_div_den]

private theorem logOptimalNopt2_card_le (hD : IsLogGerm D e p₀ N₀) : s + 1 ≤ N₀ := by
  obtain ⟨n, hn, hdim, -⟩ := hD.equidimensional
  have hq := hD.dim_quotient
  have hI : Ideal.span (Set.range e) ≠ ⊤ := by
    intro h
    have hle : Ideal.span (Set.range e) ≤ maximalIdeal D := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact hD.mem_maximalIdeal j
    rw [h] at hle
    exact (maximalIdeal.isMaximal D).ne_top (top_le_iff.1 hle)
  have : Nontrivial (D ⧸ Ideal.span (Set.range e)) := Ideal.Quotient.nontrivial_iff.2 hI
  have h0 : (0 : WithBot ℕ∞) ≤ ringKrullDim (D ⧸ Ideal.span (Set.range e)) :=
    ringKrullDim_nonneg_of_nontrivial
  have hs : ((s : ℕ) : WithBot ℕ∞) ≤ ((n : ℕ) : WithBot ℕ∞) := by
    rw [← hdim, ← hq]
    calc ((s : ℕ) : WithBot ℕ∞) = 0 + (s : WithBot ℕ∞) := (zero_add _).symm
      _ ≤ _ := add_le_add h0 le_rfl
  have : s ≤ n := by exact_mod_cast hs
  omega

private theorem logOptimalNopt2_psi_smul (g : Gauge N₀) {t : ℝ} (ht : 0 ≤ t) (w : Fin s → ℝ) :
    g.psi (t • w) = t * g.psi w := by
  unfold Gauge.psi
  rw [Real.mul_iSup_of_nonneg ht]
  congr 1
  funext ι
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem logOptimalNopt2_le_psi [NeZero N₀] (g : Gauge N₀) (hs : s + 1 ≤ N₀) {ε : Fin s → ℝ}
    (hε : ∀ j, 0 ≤ ε j) (j : Fin s) : g.last * ε j ≤ g.psi ε := by
  let ι : Fin s ↪ Fin N₀ := Fin.castLEEmb (by omega)
  have h1 := g.sum_le_psi ε ι
  have h2 : g.c (ι j) * ε j ≤ ∑ i, g.c (ι i) * ε i :=
    Finset.single_le_sum (f := fun i => g.c (ι i) * ε i)
      (fun i _ => mul_nonneg (g.pos _).le (hε i)) (Finset.mem_univ j)
  have h3 : g.last ≤ g.c (ι j) := by
    unfold Gauge.last
    apply g.strictAnti.antitone
    rw [Fin.le_def]
    simp only [ι, Fin.castLEEmb_apply, Fin.val_castLE]
    omega
  nlinarith [mul_le_mul_of_nonneg_right h3 (hε j)]

private theorem logOptimalNopt2_min [NeZero N₀] (g : Gauge N₀) (hg : g.Good (ringChar (ResidueField D)))
    (hD : IsLogGerm D e p₀ N₀) :
    ∃ εq : Fin s → ℚ, (fun j => (εq j : ℝ)) ∈ logOmegaStar D e g ∧
      (∀ ε ∈ logOmegaStar D e g, g.psi (fun j => (εq j : ℝ)) ≤ g.psi ε) ∧
      ∀ ε ∈ logOmegaStar D e g, g.psi ε = g.psi (fun j => (εq j : ℝ)) →
        ε = fun j => (εq j : ℝ) := by
  have hsN := logOptimalNopt2_card_le hD
  obtain ⟨m, a, f, x, Y, u, w, hL, hopt⟩ := logOptimal_exists g hg hD
  have hstar : logOmegaStar D e g = logOmega (e := e) x Y w := by
    ext ε
    constructor
    · rintro ⟨m', a', f', x', Y', u', w', hL', hε⟩
      exact hopt m' a' f' x' Y' u' w' hL' hε
    · intro hε
      exact ⟨m, a, f, x, Y, u, w, hL, hε⟩
  rw [hstar]
  obtain ⟨hΩ, -, hden, -⟩ := logOmega_eq_halfspaces g hD hL
  obtain ⟨nW, hnW⟩ := logOptimalNopt2_common_denom (fun j => w j) (fun j => (hL.2.2.1 j).1.le)
    (∏ j, (w j).den) (Finset.prod_pos fun j _ => (w j).den_pos)
    (fun j => Finset.dvd_prod_of_mem (fun j => (w j).den) (Finset.mem_univ j))
  set D₀ : ℕ := ((∏ j, (w j).den) * logMu D e).factorial with hD₀def
  have hD₀ : 0 < D₀ := Nat.factorial_pos _
  have hq := hden (∏ j, (w j).den) (Finset.prod_pos fun j _ => (w j).den_pos)
    (fun j => ⟨nW j, hnW j⟩)
  obtain ⟨M₀, hM₀⟩ := logOmega_const_mem g hD hL
  have hlast : 0 < g.last := g.pos _
  have hε₀ : (fun _ => max M₀ 0) ∈ logOmega (e := e) x Y w := hM₀ _ (le_max_left _ _)
  set ε₀ : Fin s → ℝ := fun _ => max M₀ 0 with hε₀def
  set M : ℕ := ⌈g.psi ε₀ / g.last⌉₊ + 1 with hMdef
  have hMpos : (0 : ℝ) < M := by positivity
  have hbound : ∀ ε ∈ logOmega (e := e) x Y w, g.psi ε ≤ g.psi ε₀ → ∀ j, ε j < M := by
    intro ε hε hψ j
    have h1 := logOptimalNopt2_le_psi g hsN hε.1 j
    have h2 : g.psi ε₀ / g.last ≤ ⌈g.psi ε₀ / g.last⌉₊ := Nat.le_ceil _
    have h3 : ε j ≤ g.psi ε₀ / g.last := by
      rw [le_div_iff₀ hlast]
      linarith
    rw [hMdef]
    push_cast
    linarith
  choose! K hK using hq
  simp only [← hD₀def] at hK
  set Γ := logGamma (e := e) x Y w with hΓ
  let EE : Set ((Fin s →₀ ℕ) × ℕ) :=
    {z | ∃ q ∈ Γ, z = (Finsupp.equivFunOnFinite.symm (fun j => M * K q j), D₀)}
  have hsum : ∀ q ∈ Γ, ∀ v : Fin s → ℝ, ∑ j, q j * ((M : ℝ) • v) j =
      (∑ j, ((M * K q j : ℕ) : ℝ) * v j) / D₀ := by
    intro q hq' v
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hK q hq' j]
    have : (D₀ : ℝ) ≠ 0 := by exact_mod_cast hD₀.ne'
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast
    field_simp
  have hD₀r : (0 : ℝ) < D₀ := by exact_mod_cast hD₀
  have hiff : ∀ v : Fin s → ℝ, v ∈ gaugePolytope EE ↔
      (M : ℝ) • v ∈ logOmega (e := e) x Y w ∧ ∀ j, v j ≤ 1 := by
    intro v
    rw [hΩ]
    constructor
    · rintro ⟨hbox, hcon⟩
      refine ⟨⟨fun j => ?_, fun q hq' => ?_⟩, fun j => (hbox j).2⟩
      · simp only [Pi.smul_apply, smul_eq_mul]
        exact mul_nonneg hMpos.le (hbox j).1
      · have h := hcon _ ⟨q, hq', rfl⟩
        simp only [exponentWeight, Finsupp.coe_equivFunOnFinite_symm] at h
        rw [hsum q hq' v, le_div_iff₀ hD₀r, one_mul]
        push_cast at h ⊢
        exact h
    · rintro ⟨⟨hnn, hcon⟩, hle⟩
      refine ⟨fun j => ⟨?_, hle j⟩, ?_⟩
      · have h := hnn j
        simp only [Pi.smul_apply, smul_eq_mul] at h
        exact nonneg_of_mul_nonneg_right (by linarith) hMpos
      · rintro _ ⟨q, hq', rfl⟩
        have h := hcon q hq'
        rw [hsum q hq' v, le_div_iff₀ hD₀r, one_mul] at h
        simp only [exponentWeight, Finsupp.coe_equivFunOnFinite_symm]
        push_cast at h ⊢
        exact h
  have hMM : ∀ v : Fin s → ℝ, (M : ℝ) • ((M : ℝ)⁻¹ • v) = v := by
    intro v
    rw [smul_smul, mul_inv_cancel₀ hMpos.ne', one_smul]
  have hdown : ∀ ε ∈ logOmega (e := e) x Y w, g.psi ε ≤ g.psi ε₀ →
      (M : ℝ)⁻¹ • ε ∈ gaugePolytope EE := by
    intro ε hε hψ
    rw [hiff, hMM]
    refine ⟨hε, fun j => ?_⟩
    have := hbound ε hε hψ j
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [inv_mul_le_iff₀ hMpos, mul_one]
    exact this.le
  have hcard : Fintype.card (Fin s) ≤ N₀ := by simp only [Fintype.card_fin]; omega
  have hEE : ∃ μ : ℕ, ∀ z ∈ EE, z.2 ≤ μ := ⟨D₀, by rintro z ⟨q, -, rfl⟩; exact le_rfl⟩
  obtain ⟨wm, ⟨hwm, hmin⟩, huniq⟩ :=
    g.existsUnique_isMinOn_gaugePolytope hcard hEE ⟨_, hdown ε₀ hε₀ le_rfl⟩
  have hrat := g.rational_of_isMinOn_gaugePolytope hcard hEE hwm hmin
  choose qm hqm using hrat
  have hεm : (M : ℝ) • wm ∈ logOmega (e := e) x Y w := ((hiff wm).1 hwm).1
  have hψm : g.psi ((M : ℝ) • wm) ≤ g.psi ε₀ := by
    have h := hmin _ (hdown ε₀ hε₀ le_rfl)
    rw [logOptimalNopt2_psi_smul g (inv_nonneg.2 hMpos.le)] at h
    rw [logOptimalNopt2_psi_smul g hMpos.le]
    calc (M : ℝ) * g.psi wm ≤ (M : ℝ) * ((M : ℝ)⁻¹ * g.psi ε₀) :=
          mul_le_mul_of_nonneg_left h hMpos.le
      _ = g.psi ε₀ := by rw [← mul_assoc, mul_inv_cancel₀ hMpos.ne', one_mul]
  have hminΩ : ∀ ε ∈ logOmega (e := e) x Y w, g.psi ((M : ℝ) • wm) ≤ g.psi ε := by
    intro ε hε
    by_cases hψ : g.psi ε ≤ g.psi ε₀
    · have h := hmin _ (hdown ε hε hψ)
      rw [logOptimalNopt2_psi_smul g (inv_nonneg.2 hMpos.le)] at h
      rw [logOptimalNopt2_psi_smul g hMpos.le]
      calc (M : ℝ) * g.psi wm ≤ (M : ℝ) * ((M : ℝ)⁻¹ * g.psi ε) :=
            mul_le_mul_of_nonneg_left h hMpos.le
        _ = g.psi ε := by rw [← mul_assoc, mul_inv_cancel₀ hMpos.ne', one_mul]
    · push Not at hψ
      linarith
  have hvec : (M : ℝ) • wm = fun j => (((M : ℚ) * qm j : ℚ) : ℝ) := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, hqm j]
    push_cast
    ring
  refine ⟨fun j => (M : ℚ) * qm j, ?_, ?_, ?_⟩
  · rw [← hvec]
    exact hεm
  · rw [← hvec]
    exact hminΩ
  · intro ε hε hψ
    rw [← hvec] at hψ ⊢
    have hle : g.psi ε ≤ g.psi ε₀ := hψ ▸ hψm
    have hw := hdown ε hε hle
    have hmin' : ∀ w' ∈ gaugePolytope EE, g.psi ((M : ℝ)⁻¹ • ε) ≤ g.psi w' := by
      intro w' hw'
      rw [logOptimalNopt2_psi_smul g (inv_nonneg.2 hMpos.le), hψ, logOptimalNopt2_psi_smul g hMpos.le,
        ← mul_assoc, inv_mul_cancel₀ hMpos.ne', one_mul]
      exact hmin w' hw'
    have := huniq _ ⟨hw, hmin'⟩
    rw [← this, hMM]

theorem logEpStar_spec [NeZero N₀] (g : Gauge N₀) (hg : g.Good (ringChar (ResidueField D)))
    (hD : IsLogGerm D e p₀ N₀) :
    (fun j => (logEpStar D e g g j : ℝ)) ∈ logOmegaStar D e g ∧
      ENNReal.ofReal (g.psi fun j => (logEpStar D e g g j : ℝ)) = logInv2 D e g g ∧
      ∀ ε ∈ logOmegaStar D e g, ENNReal.ofReal (g.psi ε) = logInv2 D e g g →
        ε = fun j => (logEpStar D e g g j : ℝ) := by
  obtain ⟨εq, hmem, hmin, huniq⟩ := logOptimalNopt2_min g hg hD
  have hinv : logInv2 D e g g = ENNReal.ofReal (g.psi fun j => (εq j : ℝ)) := by
    refine le_antisymm (iInf₂_le _ hmem) (le_iInf₂ fun ε hε => ?_)
    exact ENNReal.ofReal_le_ofReal (hmin ε hε)
  have hnn : ∀ ε ∈ logOmegaStar D e g, 0 ≤ g.psi ε := by
    rintro ε ⟨m', a', f', x', Y', u', w', -, hε⟩
    exact g.psi_nonneg hε.1
  have hex : ∃ ε : Fin s → ℚ, (fun j => (ε j : ℝ)) ∈ logOmegaStar D e g ∧
      ENNReal.ofReal (g.psi fun j => (ε j : ℝ)) = logInv2 D e g g := ⟨εq, hmem, hinv.symm⟩
  have hdef : logEpStar D e g g = hex.choose := by
    unfold logEpStar
    rw [dif_pos hex]
  have hch := hex.choose_spec
  rw [hdef]
  refine ⟨hch.1, hch.2, fun ε hε hψ => ?_⟩
  have key : ∀ ε ∈ logOmegaStar D e g, ENNReal.ofReal (g.psi ε) = logInv2 D e g g →
      ε = fun j => (εq j : ℝ) := by
    intro ε hε hψ
    apply huniq ε hε
    rw [hinv] at hψ
    exact (ENNReal.ofReal_eq_ofReal_iff (hnn ε hε) (hnn _ hmem)).1 hψ
  rw [key ε hε hψ, key _ hch.1 hch.2]

theorem logDIdeal_eq [NeZero N₀] (g : Gauge N₀) (hg : g.Good (ringChar (ResidueField D)))
    (hD : IsLogGerm D e p₀ N₀) (hL : IsLogGermLift (e := e) g x Y u w)
    (hε : (fun j => (logEpStar D e g g j : ℝ)) ∈ logOmega (e := e) x Y w) :
    (∀ r : ℝ, 0 < r → r ≤ 1 → logDIdeal D e g g r =
      logFiltration (e := e) x Y w (fun j => (logEpStar D e g g j : ℝ)) r) ∧
    logPStar D e g g =
      Ideal.span (Set.range x ∪ Set.range Y ∪ {z | ∃ j, 0 < logEpStar D e g g j ∧ z = e j}) := by
  obtain ⟨-, hval, huniq⟩ := logEpStar_spec g hg hD
  have hFF : ∀ r : ℝ, 0 < r → r ≤ 1 → logDIdeal D e g g r =
      logFiltration (e := e) x Y w (fun j => (logEpStar D e g g j : ℝ)) r := by
    intro r hr hr1
    apply le_antisymm
    · exact iInf_le_of_le m (iInf_le_of_le a (iInf_le_of_le f (iInf_le_of_le x (iInf_le_of_le Y
        (iInf_le_of_le u (iInf_le_of_le w (iInf_le_of_le _ (iInf_le_of_le hL (iInf_le_of_le hε
          (iInf_le_of_le hval le_rfl))))))))))
    · refine le_iInf fun m' => le_iInf fun a' => le_iInf fun f' => le_iInf fun x' =>
        le_iInf fun Y' => le_iInf fun u' => le_iInf fun w' => le_iInf fun ε' =>
          le_iInf fun hL' => le_iInf fun hε' => le_iInf fun hψ' => ?_
      have hεeq := huniq ε' ⟨m', a', f', x', Y', u', w', hL', hε'⟩ hψ'
      subst hεeq
      rw [← logLevel_eq_logFiltration g hD hL' hε' hr hr1,
        ← logLevel_eq_logFiltration g hD hL hε hr hr1, logCompare_levels g hD hL rfl hg hL' hε hε' r]
  refine ⟨hFF, ?_⟩
  have hset : {z | ∃ j, 0 < logEpStar D e g g j ∧ z = e j} =
      {z | ∃ j, 0 < (fun j => (logEpStar D e g g j : ℝ)) j ∧ z = e j} := by
    ext z
    simp only [Set.mem_ofPred_eq, Rat.cast_pos]
  obtain ⟨-, hprime, -⟩ := logOmega_centre_isPrime g hD hL hε
  rw [← hset] at hprime
  set P := Ideal.span (Set.range x ∪ Set.range Y ∪ {z | ∃ j, 0 < logEpStar D e g g j ∧ z = e j})
    with hP
  unfold logPStar
  rw [hFF 1 one_pos le_rfl]
  apply le_antisymm
  · rw [← hprime.radical]
    apply Ideal.radical_mono
    refine sup_le ?_ ?_
    · rw [logFiltration, Ideal.span_le]
      rintro _ ⟨α, β, γ, hw1, rfl⟩
      by_cases hα : ∃ i, α i ≠ 0
      · obtain ⟨i, hi⟩ := hα
        have hxi : x i ∈ P := Ideal.subset_span (Or.inl (Or.inl ⟨i, rfl⟩))
        have hd : x i ∣ (∏ i, x i ^ α i) * (∏ j, Y j ^ β j) * ∏ j, e j ^ γ j :=
          Dvd.dvd.mul_right (Dvd.dvd.mul_right ((dvd_pow_self (x i) hi).trans
            (Finset.dvd_prod_of_mem (fun i => x i ^ α i) (Finset.mem_univ i))) _) _
        obtain ⟨c, hc⟩ := hd
        rw [hc]
        exact Ideal.mul_mem_right _ _ hxi
      by_cases hβ : ∃ j, β j ≠ 0
      · obtain ⟨j, hj⟩ := hβ
        have hYj : Y j ∈ P := Ideal.subset_span (Or.inl (Or.inr ⟨j, rfl⟩))
        have hd : Y j ∣ (∏ i, x i ^ α i) * (∏ j, Y j ^ β j) * ∏ j, e j ^ γ j :=
          Dvd.dvd.mul_right (Dvd.dvd.mul_left ((dvd_pow_self (Y j) hj).trans
            (Finset.dvd_prod_of_mem (fun j => Y j ^ β j) (Finset.mem_univ j))) _) _
        obtain ⟨c, hc⟩ := hd
        rw [hc]
        exact Ideal.mul_mem_right _ _ hYj
      push Not at hα hβ
      have hγ : ∃ j, γ j ≠ 0 ∧ 0 < logEpStar D e g g j := by
        by_contra hc
        push Not at hc
        have h0 : ∑ j, (γ j : ℝ) * (logEpStar D e g g j : ℝ) ≤ 0 := by
          refine Finset.sum_nonpos fun j _ => ?_
          by_cases hj : γ j = 0
          · simp [hj]
          · have := hc j hj
            have h2 : ((logEpStar D e g g j : ℚ) : ℝ) ≤ 0 := by exact_mod_cast this
            exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h2
        simp only [hα, hβ, Nat.cast_zero, Finset.sum_const_zero, zero_mul, zero_add] at hw1
        linarith
      obtain ⟨j, hj, hpos⟩ := hγ
      have hej : e j ∈ P := Ideal.subset_span (Or.inr ⟨j, hpos, rfl⟩)
      have hd : e j ∣ (∏ i, x i ^ α i) * (∏ j, Y j ^ β j) * ∏ j, e j ^ γ j :=
        Dvd.dvd.mul_left ((dvd_pow_self (e j) hj).trans
          (Finset.dvd_prod_of_mem (fun j => e j ^ γ j) (Finset.mem_univ j))) _
      obtain ⟨c, hc⟩ := hd
      rw [hc]
      exact Ideal.mul_mem_right _ _ hej
    · rw [Ideal.span_le]
      rintro _ ⟨j, hj, rfl⟩
      exact Ideal.subset_span (Or.inr ⟨j, hj, rfl⟩)
  · rw [hP, Ideal.span_le]
    rintro z ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨j, hj, rfl⟩)
    · apply Ideal.le_radical
      apply Ideal.mem_sup_left
      refine Ideal.subset_span ⟨Pi.single i 1, 0, 0, ?_, ?_⟩
      · simp [Pi.single_apply]
      · simp [Pi.single_apply, Finset.prod_ite_eq']
    · obtain ⟨hwpos, -⟩ := hL.2.2.1 j
      set k := ⌈(1 : ℝ) / (w j : ℝ)⌉₊ with hk
      refine ⟨k, Ideal.mem_sup_left (Ideal.subset_span ⟨0, Pi.single j k, 0, ?_, ?_⟩)⟩
      · have hwr : (0 : ℝ) < w j := by exact_mod_cast hwpos
        have h1 : (1 : ℝ) / w j ≤ k := Nat.le_ceil _
        simp only [Pi.single_apply, Pi.zero_apply, Nat.cast_zero, Finset.sum_const_zero,
          zero_add, zero_mul, add_zero]
        rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
        rw [if_pos rfl]
        rw [div_le_iff₀ hwr] at h1
        linarith
      · simp [Pi.single_apply, Finset.prod_ite_eq']
    · apply Ideal.le_radical
      exact Ideal.mem_sup_right (Ideal.subset_span ⟨j, hj, rfl⟩)

private theorem logOptimalNopt2_level_mono {R : Type*} [CommRing R] {n : ℕ} (z : Fin n → R)
    {ω ω' : Fin n → ℝ} (h : ∀ i, ω i ≤ ω' i) (r : ℝ) :
    valuativeLevel z ω r ≤ valuativeLevel z ω' r := by
  intro g hg v hv h0 t ht hz
  exact hg v hv h0 t ht fun i =>
    le_trans (WithTop.coe_le_coe.2 (mul_le_mul_of_nonneg_right (h i) ht)) (hz i)

private theorem logOptimalNopt2_map_monomialIdeal {a : ℕ} (Y : Fin a → D) (nY : Fin a → ℕ)
    (nE : Fin s → ℕ) (k : ℕ) :
    (valuativeMonomialIdeal (Fin.append Y e) (Fin.append nY nE) k).map (logStratumMk D e) ≤
      valuativeMonomialIdeal (fun j => logStratumMk D e (Y j)) nY k := by
  rw [valuativeMonomialIdeal, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨β, hβ, rfl⟩, rfl⟩
  have he0 : ∀ j, logStratumMk D e (e j) = 0 := fun j =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.le_radical (Ideal.subset_span ⟨j, rfl⟩))
  rw [map_prod, Fin.prod_univ_add]
  simp only [map_pow, Fin.append_left, Fin.append_right, he0]
  by_cases hβe : ∃ j, β (Fin.natAdd a j) ≠ 0
  · obtain ⟨j, hj⟩ := hβe
    have : ∏ i : Fin s, (0 : logStratum D e) ^ β (Fin.natAdd a i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (zero_pow hj)
    rw [this, mul_zero]
    exact Submodule.zero_mem _
  · push Not at hβe
    simp only [hβe, pow_zero, Finset.prod_const_one, mul_one]
    refine Ideal.subset_span ⟨fun j => β (Fin.castAdd s j), ?_, rfl⟩
    rw [Fin.sum_univ_add] at hβ
    simp only [Fin.append_left, Fin.append_right, hβe, mul_zero, Finset.sum_const_zero,
      add_zero] at hβ
    exact hβ

private theorem logOptimalNopt2_stratum_level (hD : IsLogGerm D e p₀ N₀) {a : ℕ} {Y : Fin a → D}
    {w : Fin a → ℚ} (hw : ∀ j, 0 < w j) {ε : Fin s → ℝ} {h : D}
    (hx : h ∈ valuativeLevel (Fin.append Y e) (Fin.append (fun j => (w j : ℝ)) ε) 1) :
    logStratumMk D e h ∈
      valuativeLevel (fun j => logStratumMk D e (Y j)) (fun j => (w j : ℝ)) 1 := by
  have := hD.isNoetherianRing
  have := hD.isReduced
  have : IsReduced (logStratum D e) :=
    (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)
  set N : ℕ := ∏ j, (w j).den with hNdef
  have hN : 0 < N := Finset.prod_pos fun j _ => (w j).den_pos
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨nY, hnY⟩ := logOptimalNopt2_common_denom (fun j => w j) (fun j => (hw j).le) N hN
    (fun j => Finset.dvd_prod_of_mem (fun j => (w j).den) (Finset.mem_univ j))
  set nE : Fin s → ℕ := fun j => ⌈(N : ℝ) * ε j⌉₊ with hnE
  have hwr : ∀ j, (w j : ℝ) = (1 / (N : ℝ)) * (nY j : ℝ) := by
    intro j
    rw [hnY j]
    push_cast
    ring
  have hstep : h ∈ valuativeLevel (Fin.append Y e)
      ((1 / (N : ℝ)) • fun i => ((Fin.append nY nE i : ℕ) : ℝ)) 1 := by
    refine logOptimalNopt2_level_mono _ (fun i => ?_) 1 hx
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left, Pi.smul_apply, smul_eq_mul]
      rw [hwr j]
    · simp only [Fin.append_right, Pi.smul_apply, smul_eq_mul]
      have hc : (N : ℝ) * ε j ≤ (nE j : ℝ) := Nat.le_ceil _
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hNr]
      linarith
  rw [valuativeLevel_smul_weights _ _ _ (by positivity : (0 : ℝ) < 1 / (N : ℝ))] at hstep
  have hNN : (1 : ℝ) / (1 / (N : ℝ)) = ((N : ℕ) : ℝ) := by field_simp
  rw [hNN, valuativeLevel_iff_equation] at hstep
  obtain ⟨k, c, hk, hc, heq⟩ := hstep
  have hgoal : logStratumMk D e h ∈ valuativeLevel (fun j => logStratumMk D e (Y j))
      (fun j => (nY j : ℝ)) ((N : ℕ) : ℝ) := by
    rw [valuativeLevel_iff_equation]
    refine ⟨k, fun l => logStratumMk D e (c l), hk, fun l => ?_, ?_⟩
    · exact logOptimalNopt2_map_monomialIdeal Y nY nE _ (Ideal.mem_map_of_mem _ (hc l))
    · have := congrArg (logStratumMk D e) heq
      simpa only [map_add, map_sum, map_mul, map_pow, map_zero] using this
  have hw' : (fun j => (w j : ℝ)) = (1 / (N : ℝ)) • fun j => (nY j : ℝ) := by
    funext j
    rw [hwr j]
    rfl
  rw [hw', valuativeLevel_smul_weights _ _ _ (by positivity : (0 : ℝ) < 1 / (N : ℝ)), hNN]
  exact hgoal

theorem logRecognise [NeZero N₀] (g : Gauge N₀) (hg : g.Good (ringChar (ResidueField D)))
    (hD : IsLogGerm D e p₀ N₀) (hgen : Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u ∪
      Set.range e) = maximalIdeal D)
    (hdim : ringKrullDim D = ((a + f + s : ℕ) : WithBot ℕ∞)) (hw : ∀ j, 0 < w j ∧ w j ≤ 1)
    (hψ : ENNReal.ofReal (g.psi fun j => (w j : ℝ)) ≤ logInv1 D e g) {ε : Fin s → ℝ}
    (hε0 : ∀ j, 0 ≤ ε j) (hψ₂ : ENNReal.ofReal (g.psi ε) ≤ logInv2 D e g g)
    (hx : ∀ i, x i ∈ valuativeLevel (Fin.append Y e) (Fin.append (fun j => (w j : ℝ)) ε) 1) :
    IsLogGermLift (e := e) g x Y u w ∧ ε = (fun j => (logEpStar D e g g j : ℝ)) ∧
      ∀ r : ℝ, 0 < r → r ≤ 1 → logDIdeal D e g g r = logFiltration (e := e) x Y w ε r := by
  obtain ⟨hnt, -⟩ := logStratum_isClassDD hD
  have hxS : ∀ i, logStratumMk D e (x i) ∈
      valuativeLevel (fun j => logStratumMk D e (Y j)) (fun j => (w j : ℝ)) 1 :=
    fun i => logOptimalNopt2_stratum_level hD (fun j => (hw j).1) (hx i)
  have hle := logStratum_inv_le_psi g hg hD hgen hdim hw hxS
  have hL : IsLogGermLift (e := e) g x Y u w := ⟨hgen, hdim, hw, le_antisymm hψ hle, hxS⟩
  have hεΩ : ε ∈ logOmega (e := e) x Y w := ⟨hε0, hx⟩
  obtain ⟨-, -, huniq⟩ := logEpStar_spec g hg hD
  have hεeq : ε = fun j => (logEpStar D e g g j : ℝ) := by
    apply huniq ε ⟨m, a, f, x, Y, u, w, hL, hεΩ⟩
    exact le_antisymm hψ₂ (iInf₂_le ε ⟨m, a, f, x, Y, u, w, hL, hεΩ⟩)
  refine ⟨hL, hεeq, ?_⟩
  have hε' : (fun j => (logEpStar D e g g j : ℝ)) ∈ logOmega (e := e) x Y w := by
    rw [← hεeq]
    exact hεΩ
  intro r hr hr1
  rw [(logDIdeal_eq g hg hD hL hε').1 r hr hr1, ← hεeq]

private theorem logOptimalNopt2_lift_card {m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D}
    {w : Fin a → ℚ} {Ng : ℕ} {g : Gauge Ng} (hD : IsLogGerm D e p₀ N₀)
    (hL : IsLogGermLift (e := e) g x Y u w) : a + 1 ≤ N₀ := by
  obtain ⟨n, hn, hdim, -⟩ := hD.equidimensional
  have h := hL.2.1
  rw [hdim] at h
  have : n = a + f + s := by exact_mod_cast h
  omega

private theorem logOptimalNopt2_evconst {α : Type*} [PartialOrder α] (b : ℕ → α) (hb : Monotone b)
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ¬ StrictMono (b ∘ φ)) :
    ∃ n₀, ∀ n, n₀ ≤ n → b n = b n₀ := by
  by_contra hc
  push Not at hc
  have hnext : ∀ n, ∃ k, n < k ∧ b n < b k := by
    intro n
    obtain ⟨k, hk, hne⟩ := hc n
    refine ⟨k, lt_of_le_of_ne hk ?_, lt_of_le_of_ne (hb hk) (Ne.symm hne)⟩
    rintro rfl
    exact hne rfl
  choose F hF using hnext
  let φ : ℕ → ℕ := fun k => Nat.rec 0 (fun _ i => F i) k
  have hφ : ∀ k, φ (k + 1) = F (φ k) := fun k => rfl
  exact h φ (strictMono_nat_of_lt_succ fun k => by rw [hφ]; exact (hF _).1)
    (strictMono_nat_of_lt_succ fun k => by
      simp only [Function.comp_apply, hφ]
      exact (hF _).2)

private theorem logOptimalNopt2_inv1_mem [NeZero N₀] (g : Gauge N₀)
    (hg : g.Good (ringChar (ResidueField D))) (hD : IsLogGerm D e p₀ N₀) :
    logInv1 D e g ≠ ⊤ ∧ (logInv1 D e g).toReal ∈ g.costSet (logMu D e) := by
  obtain ⟨hnt, hDD⟩ := logStratum_isClassDD hD
  set p := ringChar (ResidueField D) with hp
  have hpp : Fact p.Prime := ⟨hD.prime_residueChar⟩
  have hpS : ((p : ℕ) : logStratum D e) = 0 := by
    rw [← map_natCast (logStratumMk D e)]
    apply Ideal.Quotient.eq_zero_iff_mem.2
    rcases hD.vertical with h0 | ⟨hs, hj⟩
    · rw [h0]
      exact Submodule.zero_mem _
    · exact Ideal.le_radical (Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_range_self (⟨0, hs⟩ : Fin s)))
        (hj ⟨0, hs⟩))
  have hchar : CharP (ResidueField (logStratum D e)) p := by
    apply (CharP.charP_iff_prime_eq_zero hpp.out).2
    rw [← map_natCast (residue (logStratum D e)), hpS, map_zero]
  have hdim : ringKrullDim (logStratum D e) < N₀ := by
    obtain ⟨n, hn, hdimD, -⟩ := hD.equidimensional
    calc ringKrullDim (logStratum D e) ≤ ringKrullDim D := ringKrullDim_quotient_le _
      _ = n := hdimD
      _ < N₀ := by exact_mod_cast (by omega : n < N₀)
  have hinvS : logInv1 D e g = ClassDD.inv (logStratum D e) g := by
    unfold logInv1
    rw [dif_pos hnt]
  obtain ⟨n, φ, m, x, f, c, C, hφ, hx, hf, hJ⟩ := ClassDD.exists_optimal hDD g hg hdim
  have hinv : ClassDD.inv (logStratum D e) g = ENNReal.ofReal (g.psi C.w) := by
    rw [ClassDD.inv_eq_inv hDD g hg hdim hφ hx hf, hJ.2]
  have hn : n ≤ N₀ := by
    have := LocalInvariant.card_lt_of_isProjection hDD hφ.isProjection hdim
    simp only [Fintype.card_fin] at this
    omega
  have hdeg : f.deg = ClassDD.mu (logStratum D e) := by
    rw [hf.deg_eq, ClassDD.projectionRank_eq_mu hDD hφ]
  refine ⟨by rw [hinvS, hinv]; exact ENNReal.ofReal_ne_top, ?_⟩
  rw [hinvS, hinv, ENNReal.toReal_ofReal (g.psi_nonneg C.nonneg)]
  apply g.costSet_mono (logStratum_mu_le hD)
  rw [← hdeg]
  obtain ⟨ψ, hψ⟩ := FormalInverseFunction.isStraightenable_of_isParameters C.isParameters
  let EE : Set ((Fin n →₀ ℕ) × ℕ) := {z | 1 ≤ z.2 ∧ z.2 ≤ f.deg ∧ ∃ i,
    MvPowerSeries.coeff z.1 (ψ ((Polynomial.taylor (c i) (f.f i)).coeff (f.deg - z.2))) ≠ 0}
  refine ⟨n, hn, EE, fun z hz => ⟨hz.1, hz.2.1⟩, ⟨⟨C.w, ?_, rfl⟩, ?_⟩⟩
  · refine ⟨fun t => ⟨C.nonneg t, hJ.1.1 t⟩, ?_⟩
    rintro ⟨b, l⟩ ⟨hl, hlμ, i, hb⟩
    exact (C.mem_ideal_iff hψ l _).1 (hJ.1.2 i l hl hlμ) b hb
  · rintro _ ⟨w', hw', rfl⟩
    let C' : Centre (Fin n) (ResidueField (logStratum D e)) :=
      ⟨C.Y, w', C.isParameters, fun t => (hw'.1 t).1⟩
    have hC' : f.Admissible c C' := by
      refine ⟨fun t => (hw'.1 t).2, fun i l hl hlμ => ?_⟩
      exact (C'.mem_ideal_iff hψ l _).2 fun b hb => hw'.2 (b, l) ⟨hl, hlμ, i, hb⟩
    have h1 := f.inv_le g hC'
    rw [← hJ.2] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (g.psi_nonneg fun t => (hw'.1 t).1)).1 h1

private theorem logOptimalNopt2_upper_subseq {σ : Type*} [Finite σ] (n : ℕ)
    (U : ℕ → Fin n → Set (σ →₀ ℕ)) (hU : ∀ i l, IsUpperSet (U i l)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ l i j, i ≤ j → U (φ j) l ⊆ U (φ i) l := by
  induction n with
  | zero => exact ⟨id, strictMono_id, fun l => l.elim0⟩
  | succ n ih =>
    obtain ⟨φ, hφ, h⟩ := ih (fun i l => U i l.castSucc) (fun i l => hU i _)
    obtain ⟨φ₂, hφ₂, h'⟩ :=
      upperSet_exists_antitone_subseq (fun i => U (φ i) (Fin.last n)) (fun i => hU _ _)
    refine ⟨φ ∘ φ₂, hφ.comp hφ₂, fun l i j hij => ?_⟩
    rcases Fin.eq_castSucc_or_eq_last l with ⟨l', rfl⟩ | rfl
    · exact h l' (φ₂ i) (φ₂ j) (hφ₂.monotone hij)
    · exact h' i j hij

private def logOptimalNopt2_poly {k : ℕ} (E : Set ((Fin k →₀ ℕ) × ℝ)) : Set (Fin k → ℝ) :=
  {ε | (∀ j, 0 ≤ ε j) ∧ ∀ z ∈ E, z.2 ≤ ∑ j, (z.1 j : ℝ) * ε j}

private theorem logOptimalNopt2_core {k : ℕ} {Ng : ℕ} (g : Gauge Ng) (R : Finset ℝ)
    (E : ℕ → Set ((Fin k →₀ ℕ) × ℝ)) (hE : ∀ n, ∀ z ∈ E n, z.2 ∈ R) (i2 : ℕ → ℝ≥0∞)
    (hi2 : ∀ n, i2 n = ⨅ ε ∈ logOptimalNopt2_poly (E n), ENNReal.ofReal (g.psi ε)) :
    ¬ StrictMono i2 := by
  intro hmono
  let U : ℕ → Fin R.card → Set (Fin k →₀ ℕ) := fun n l =>
    {γ' | ∃ γ, (γ, ((R.equivFin.symm l : R) : ℝ)) ∈ E n ∧ γ ≤ γ'}
  have hU : ∀ n l, IsUpperSet (U n l) := by
    rintro n l a b hab ⟨γ, hγ, hle⟩
    exact ⟨γ, hγ, hle.trans hab⟩
  obtain ⟨φ, hφ, hsub⟩ := logOptimalNopt2_upper_subseq _ U hU
  have hincl : logOptimalNopt2_poly (E (φ 0)) ⊆ logOptimalNopt2_poly (E (φ 1)) := by
    rintro ε ⟨hnn, hcon⟩
    refine ⟨hnn, ?_⟩
    rintro ⟨γ, ρ⟩ hz
    have hρ : ρ ∈ R := hE _ _ hz
    have hl : ((R.equivFin.symm (R.equivFin ⟨ρ, hρ⟩) : R) : ℝ) = ρ := by simp
    have hmem : γ ∈ U (φ 1) (R.equivFin ⟨ρ, hρ⟩) := ⟨γ, by rw [hl]; exact hz, le_rfl⟩
    obtain ⟨γ₀, hγ₀, hle⟩ := hsub _ 0 1 zero_le_one hmem
    rw [hl] at hγ₀
    refine (hcon _ hγ₀).trans (Finset.sum_le_sum fun j _ => ?_)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finsupp.le_def.1 hle j) (hnn j)
  have h01 := hmono (hφ zero_lt_one)
  rw [hi2, hi2] at h01
  exact absurd (biInf_mono hincl) (not_le.2 h01)

private def logOptimalNopt2_rset {a₀ : ℕ} (w₀ : Fin a₀ → ℚ) (μ₀ : ℕ) : Finset ℝ :=
  ((Finset.range (μ₀ + 1)) ×ˢ (Fintype.piFinset fun t : Fin a₀ =>
      Finset.range (⌈(μ₀ : ℝ) / (w₀ t : ℝ)⌉₊ + 1))).image
    (fun z => (z.1 : ℝ) - ∑ t, (z.2 t : ℝ) * (w₀ t : ℝ))

private theorem logOptimalNopt2_mem_rset {a₀ : ℕ} {w₀ : Fin a₀ → ℚ} (hw₀ : ∀ t, 0 < w₀ t)
    {μ₀ l : ℕ} (hl : l ≤ μ₀) (β : Fin a₀ → ℕ) (hβ : ∑ t, (β t : ℝ) * (w₀ t : ℝ) < l) :
    (l : ℝ) - ∑ t, (β t : ℝ) * (w₀ t : ℝ) ∈ logOptimalNopt2_rset w₀ μ₀ := by
  refine Finset.mem_image.2 ⟨(l, β), Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega),
    Fintype.mem_piFinset.2 fun t => Finset.mem_range.2 ?_⟩, rfl⟩
  have hwt : (0 : ℝ) < w₀ t := by exact_mod_cast hw₀ t
  have h1 : (β t : ℝ) * w₀ t ≤ ∑ t, (β t : ℝ) * (w₀ t : ℝ) :=
    Finset.single_le_sum (f := fun t => (β t : ℝ) * (w₀ t : ℝ))
      (fun t _ => mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast (hw₀ t).le)) (Finset.mem_univ t)
  have hlμ : (l : ℝ) ≤ μ₀ := by exact_mod_cast hl
  have h2 : (β t : ℝ) < (μ₀ : ℝ) / w₀ t := by
    rw [lt_div_iff₀ hwt]
    linarith
  have h3 : (μ₀ : ℝ) / w₀ t ≤ ⌈(μ₀ : ℝ) / (w₀ t : ℝ)⌉₊ := Nat.le_ceil _
  have h4 : (β t : ℝ) < ((⌈(μ₀ : ℝ) / (w₀ t : ℝ)⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
  exact_mod_cast h4

private theorem logOptimalNopt2_germ_poly [NeZero N₀] (g : Gauge N₀)
    (hg : g.Good (ringChar (ResidueField D))) (hD : IsLogGerm D e p₀ N₀) {μ₀ : ℕ}
    (hμ : logMu D e ≤ μ₀) {a₀ : ℕ} (w₀ : Fin a₀ → ℚ) (hw₀ : ∀ t, 0 < w₀ t) (ha₀ : a₀ + 1 ≤ N₀)
    (hc : logInv1 D e g = ENNReal.ofReal (g.psi fun t => (w₀ t : ℝ))) (s' : ℕ) (hs : s = s') :
    ∃ E : Set ((Fin s' →₀ ℕ) × ℝ), (∀ z ∈ E, z.2 ∈ logOptimalNopt2_rset w₀ μ₀) ∧
      logInv2 D e g g = ⨅ ε ∈ logOptimalNopt2_poly E, ENNReal.ofReal (g.psi ε) := by
  subst hs
  obtain ⟨m, a, f, x, Y, u, w, hL, hopt⟩ := logOptimal_exists g hg hD
  have hstar : logOmegaStar D e g = logOmega (e := e) x Y w := by
    ext ε
    constructor
    · rintro ⟨m', a', f', x', Y', u', w', hL', hε⟩
      exact hopt m' a' f' x' Y' u' w' hL' hε
    · intro hε
      exact ⟨m, a, f, x, Y, u, w, hL, hε⟩
  obtain ⟨hΩ, hrep, -, -⟩ := logOmega_eq_halfspaces g hD hL
  have hwpos : ∀ j, 0 < (w j : ℝ) := fun j => by exact_mod_cast (hL.2.2.1 j).1
  have hw₀pos : ∀ t, 0 < (w₀ t : ℝ) := fun t => by exact_mod_cast hw₀ t
  have hψ : g.psi (fun j => (w j : ℝ)) = g.psi (fun t => (w₀ t : ℝ)) := by
    have := hL.2.2.2.1.trans hc
    exact (ENNReal.ofReal_eq_ofReal_iff (g.psi_nonneg fun j => (hwpos j).le)
      (g.psi_nonneg fun t => (hw₀pos t).le)).1 this
  obtain ⟨σ, hσ⟩ := g.psi_eq_psi_of_rational (fun j => (hwpos j).le) (fun t => (hw₀pos t).le)
    (fun j => ⟨_, rfl⟩) (fun t => ⟨_, rfl⟩)
    (by simp only [Fintype.card_fin]; have := logOptimalNopt2_lift_card hD hL; omega)
    (by simp only [Fintype.card_fin]; omega) hψ
  let e' : Fin a ≃ Fin a₀ :=
    ((Equiv.subtypeUnivEquiv hwpos).symm.trans σ).trans (Equiv.subtypeUnivEquiv hw₀pos)
  have he' : ∀ j, (w₀ (e' j) : ℝ) = (w j : ℝ) := fun j => hσ ⟨j, hwpos j⟩
  have hsum : ∀ b : Fin a → ℕ, ∑ j, (b j : ℝ) * (w j : ℝ) =
      ∑ t, (b (e'.symm t) : ℝ) * (w₀ t : ℝ) := by
    intro b
    rw [← Equiv.sum_comp e' (fun t => (b (e'.symm t) : ℝ) * (w₀ t : ℝ))]
    simp only [Equiv.symm_apply_apply, he']
  let E : Set ((Fin s →₀ ℕ) × ℝ) := {z | ∃ (γ : Fin s → ℕ) (ρ : ℝ), 0 < ρ ∧
    ρ ∈ logOptimalNopt2_rset w₀ μ₀ ∧ (∃ q ∈ logGamma (e := e) x Y w, ∀ j, q j = γ j / ρ) ∧
      z = (Finsupp.equivFunOnFinite.symm γ, ρ)}
  refine ⟨E, ?_, ?_⟩
  · rintro _ ⟨γ, ρ, -, hρ, -, rfl⟩
    exact hρ
  have hset : logOmega (e := e) x Y w = logOptimalNopt2_poly E := by
    rw [hΩ]
    ext ε
    constructor
    · rintro ⟨hnn, hcon⟩
      refine ⟨hnn, ?_⟩
      rintro _ ⟨γ, ρ, hρ0, -, ⟨q, hq, hqγ⟩, rfl⟩
      have h1 := hcon q hq
      have hq' : ∑ j, q j * ε j = (∑ j, (γ j : ℝ) * ε j) / ρ := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hqγ j]
        ring
      rw [hq', le_div_iff₀ hρ0, one_mul] at h1
      simpa only [Finsupp.coe_equivFunOnFinite_symm] using h1
    · rintro ⟨hnn, hcon⟩
      refine ⟨hnn, fun q hq => ?_⟩
      obtain ⟨γ, l, b, -, -, hlμ, hbl, hqj⟩ := hrep q hq
      have hρ0 : 0 < (l : ℝ) - ∑ k, (b k : ℝ) * (w k : ℝ) := by linarith
      have hρR : (l : ℝ) - ∑ k, (b k : ℝ) * (w k : ℝ) ∈ logOptimalNopt2_rset w₀ μ₀ := by
        rw [hsum b]
        exact logOptimalNopt2_mem_rset hw₀ (hlμ.trans hμ) _ (by rw [← hsum b]; exact hbl)
      have h1 := hcon _ ⟨γ, _, hρ0, hρR, ⟨q, hq, hqj⟩, rfl⟩
      simp only [Finsupp.coe_equivFunOnFinite_symm] at h1
      have hq' : ∑ j, q j * ε j =
          (∑ j, (γ j : ℝ) * ε j) / ((l : ℝ) - ∑ k, (b k : ℝ) * (w k : ℝ)) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hqj j]
        ring
      rw [hq', le_div_iff₀ hρ0, one_mul]
      exact h1
  show (⨅ ε ∈ logOmegaStar D e g, ENNReal.ofReal (g.psi ε)) = _
  rw [hstar, hset]

theorem logVal_acc [NeZero N₀] (g : Gauge N₀) (hg : ∀ p, p₀ ≤ p → g.Good p) (μ₀ : ℕ)
    (v : ℕ → LogValue)
    (hv : ∀ n, ∃ (D : Type u) (_ : CommRing D) (_ : IsLocalRing D) (s : ℕ) (e : Fin s → D),
      IsLogGerm D e p₀ N₀ ∧ logMu D e ≤ μ₀ ∧ logVal D e g g = v n)
    (hmono : Monotone v) : ∃ n₀, ∀ n, n₀ ≤ n → v n = v n₀ := by
  have hfst : ∀ n n', n ≤ n' → (ofLex (v n)).1 ≤ (ofLex (v n')).1 :=
    fun n n' h => (Prod.Lex.le_iff'.1 (hmono h)).1
  have hmem : ∀ n, (ofLex (v n)).1 ≠ ⊤ ∧ (ofLex (v n)).1.toReal ∈ g.costSet μ₀ := by
    intro n
    obtain ⟨D, _, _, s, e, hD, hμ, hvn⟩ := hv n
    have h := logOptimalNopt2_inv1_mem g (hg _ hD.le_residueChar) hD
    rw [← hvn]
    exact ⟨h.1, g.costSet_mono hμ h.2⟩
  obtain ⟨n₁, hn₁⟩ := logOptimalNopt2_evconst (fun n => (ofLex (v n)).1)
    (fun n n' h => hfst n n' h) (by
      intro φ hφ hstr
      apply g.costSet_not_strictMono μ₀
      refine ⟨fun k => (ofLex (v (φ k))).1.toReal, fun i j hij => ?_, fun k => (hmem _).2⟩
      exact ENNReal.toReal_strict_mono (hmem _).1 (hstr hij))
  have hn₁' : ∀ n, n₁ ≤ n → (ofLex (v n)).1 = (ofLex (v n₁)).1 := hn₁
  obtain ⟨D₁, _, _, s₁, e₁, hD₁, hμ₁, hv₁⟩ := hv n₁
  obtain ⟨-, m₀, a₀, f₀, x₀, Y₀, u₀, w₀, hL₀⟩ :=
    logGerm_exists_lift g (hg _ hD₁.le_residueChar) hD₁
  have hc₁ : (ofLex (v n₁)).1 = ENNReal.ofReal (g.psi fun t => (w₀ t : ℝ)) := by
    rw [← hv₁]
    exact hL₀.2.2.2.1.symm
  have hw₀ : ∀ t, 0 < w₀ t := fun t => (hL₀.2.2.1 t).1
  have ha₀ := logOptimalNopt2_lift_card hD₁ hL₀
  let b : ℕ → ℝ≥0∞ := fun k => (ofLex (v (n₁ + k))).2
  have hbmono : Monotone b := by
    intro k k' hk
    have h := Prod.Lex.le_iff'.1 (hmono (by omega : n₁ + k ≤ n₁ + k'))
    exact h.2 ((hn₁' _ (by omega)).trans (hn₁' _ (by omega)).symm)
  obtain ⟨k₀, hk₀⟩ := logOptimalNopt2_evconst b hbmono (by
    intro φ hφ hstr
    have hdata : ∀ k, ∃ s', s' + 1 ≤ N₀ ∧ ∀ s'', s' = s'' → ∃ E : Set ((Fin s'' →₀ ℕ) × ℝ),
        (∀ z ∈ E, z.2 ∈ logOptimalNopt2_rset w₀ μ₀) ∧
          b (φ k) = ⨅ ε ∈ logOptimalNopt2_poly E, ENNReal.ofReal (g.psi ε) := by
      intro k
      obtain ⟨D, _, _, s, e, hD, hμ, hvn⟩ := hv (n₁ + φ k)
      refine ⟨s, logOptimalNopt2_card_le hD, fun s'' hs'' => ?_⟩
      have hc : logInv1 D e g = ENNReal.ofReal (g.psi fun t => (w₀ t : ℝ)) := by
        rw [← hc₁, ← hn₁' (n₁ + φ k) (by omega), ← hvn]
        rfl
      obtain ⟨E, hE, hinv⟩ :=
        logOptimalNopt2_germ_poly g (hg _ hD.le_residueChar) hD hμ w₀ hw₀ ha₀ hc s'' hs''
      refine ⟨E, hE, ?_⟩
      show (ofLex (v (n₁ + φ k))).2 = _
      rw [← hvn]
      exact hinv
    choose sf hsfN hE using hdata
    obtain ⟨s₀, hs₀⟩ := Finite.exists_infinite_fiber
      (fun k => (⟨sf k, by have := hsfN k; omega⟩ : Fin (N₀ + 1)))
    have hfreq : ∃ᶠ k in Filter.atTop,
        (⟨sf k, by have := hsfN k; omega⟩ : Fin (N₀ + 1)) = s₀ :=
      Nat.frequently_atTop_iff_infinite.2 (Set.infinite_coe_iff.1 hs₀)
    obtain ⟨ψ₂, hψ₂, hψ₂s⟩ := Filter.extraction_of_frequently_atTop hfreq
    have hdata2 : ∀ k, ∃ E : Set ((Fin s₀.val →₀ ℕ) × ℝ),
        (∀ z ∈ E, z.2 ∈ logOptimalNopt2_rset w₀ μ₀) ∧
          b (φ (ψ₂ k)) = ⨅ ε ∈ logOptimalNopt2_poly E, ENNReal.ofReal (g.psi ε) :=
      fun k => hE (ψ₂ k) s₀.val (congrArg Fin.val (hψ₂s k))
    choose E hER hEb using hdata2
    exact logOptimalNopt2_core g (logOptimalNopt2_rset w₀ μ₀) E hER (fun k => b (φ (ψ₂ k))) hEb
      (hstr.comp hψ₂))
  refine ⟨n₁ + k₀, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = n₁ + k := ⟨n - n₁, by omega⟩
  have h1 := hn₁' (n₁ + k) (by omega)
  have h1' := hn₁' (n₁ + k₀) (by omega)
  have h2 : b k = b k₀ := hk₀ k (by omega)
  apply ofLex.injective
  exact Prod.ext (h1.trans h1'.symm) h2

private theorem logOptimalNopt2_int_of_den_dvd {q : ℚ} {n : ℕ} (h : q.den ∣ n) :
    ∃ z : ℤ, (n : ℚ) * q = z := by
  obtain ⟨k, rfl⟩ := h
  refine ⟨k * q.num, ?_⟩
  push_cast
  rw [mul_comm (q.den : ℚ) k, mul_assoc, mul_comm (q.den : ℚ) q, Rat.mul_den_eq_num]

theorem logVal_den_bound [NeZero N₀] (g : Gauge N₀) (hg : ∀ p, p₀ ≤ p → g.Good p)
    (v : LogValue) :
    ∃ n B : ℕ, 0 < n ∧ ∀ (D : Type u) [CommRing D] [IsLocalRing D] (s : ℕ) (e : Fin s → D),
      IsLogGerm D e p₀ N₀ → logVal D e g g = v →
        (∀ j, logEpStar D e g g j ≤ B ∧ ∃ z : ℤ, (n : ℚ) * logEpStar D e g g j = z) ∧
        ∀ (m a f : ℕ) (x : Fin m → D) (Y : Fin a → D) (u : Fin f → D) (w : Fin a → ℚ),
          IsLogGermLift (e := e) g x Y u w → ∀ j, ∃ z : ℤ, (n : ℚ) * w j = z := by
  by_cases hex : ∃ (D : Type u) (_ : CommRing D) (_ : IsLocalRing D) (s : ℕ) (e : Fin s → D),
      IsLogGerm D e p₀ N₀ ∧ logVal D e g g = v
  swap
  · exact ⟨1, 0, one_pos, fun D _ _ s e hD hv => (hex ⟨D, _, _, s, e, hD, hv⟩).elim⟩
  obtain ⟨D₀, _, _, s₀, e₀, hD₀, hv₀⟩ := hex
  have hg₀ := hg _ hD₀.le_residueChar
  obtain ⟨-, m₀, a₀, f₀, x₀, Y₀, u₀, w₀, hL₀⟩ := logGerm_exists_lift g hg₀ hD₀
  obtain ⟨hmem₀, hval₀, -⟩ := logEpStar_spec g hg₀ hD₀
  set ε₀ := logEpStar D₀ e₀ g g with hε₀
  have hε₀nn : ∀ j, 0 ≤ ε₀ j := by
    obtain ⟨_, _, _, _, _, _, _, _, hε⟩ := hmem₀
    intro j
    have h := hε.1 j
    simp only at h
    exact_mod_cast h
  refine ⟨(∏ j, (w₀ j).den) * ∏ j, (ε₀ j).den, ∑ j, ⌈ε₀ j⌉₊,
    Nat.mul_pos (Finset.prod_pos fun j _ => (w₀ j).den_pos)
      (Finset.prod_pos fun j _ => (ε₀ j).den_pos), fun D _ _ s e hD hv => ?_⟩
  have hgD := hg _ hD.le_residueChar
  have hv' : logVal D e g g = logVal D₀ e₀ g g := hv.trans hv₀.symm
  unfold logVal at hv'
  have hpair := toLex.injective hv'
  simp only [Prod.mk.injEq] at hpair
  obtain ⟨h1, h2⟩ := hpair
  constructor
  · obtain ⟨hmem, hval, -⟩ := logEpStar_spec g hgD hD
    have hnn : ∀ j, (0 : ℝ) ≤ (logEpStar D e g g j : ℝ) := by
      obtain ⟨_, _, _, _, _, _, _, _, hε⟩ := hmem
      exact hε.1
    have hψ : g.psi (fun j => (logEpStar D e g g j : ℝ)) = g.psi (fun j => (ε₀ j : ℝ)) := by
      have := hval.trans (h2.trans hval₀.symm)
      exact (ENNReal.ofReal_eq_ofReal_iff (g.psi_nonneg hnn)
        (g.psi_nonneg fun j => by exact_mod_cast hε₀nn j)).1 this
    obtain ⟨σ, hσ⟩ := g.psi_eq_psi_of_rational hnn (fun j => by exact_mod_cast hε₀nn j)
      (fun j => ⟨_, rfl⟩) (fun j => ⟨_, rfl⟩)
      (by simp only [Fintype.card_fin]; have := logOptimalNopt2_card_le hD; omega)
      (by simp only [Fintype.card_fin]; have := logOptimalNopt2_card_le hD₀; omega) hψ
    intro j
    by_cases hj : 0 < (logEpStar D e g g j : ℝ)
    · have hq : logEpStar D e g g j = ε₀ (σ ⟨j, hj⟩) := by
        have := hσ ⟨j, hj⟩
        exact_mod_cast this.symm
      rw [hq]
      set t := (σ ⟨j, hj⟩ : Fin s₀)
      refine ⟨?_, logOptimalNopt2_int_of_den_dvd (Dvd.dvd.mul_left
        (Finset.dvd_prod_of_mem (fun j => (ε₀ j).den) (Finset.mem_univ t)) _)⟩
      have hc : (ε₀ t : ℚ) ≤ (⌈ε₀ t⌉₊ : ℚ) := Nat.le_ceil _
      have hs : (⌈ε₀ t⌉₊ : ℕ) ≤ ∑ j, ⌈ε₀ j⌉₊ :=
        Finset.single_le_sum (f := fun j => ⌈ε₀ j⌉₊) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ t)
      have hs' : ((⌈ε₀ t⌉₊ : ℕ) : ℚ) ≤ ((∑ j, ⌈ε₀ j⌉₊ : ℕ) : ℚ) := by exact_mod_cast hs
      linarith
    · have h0 : logEpStar D e g g j = 0 := by
        have := hnn j
        have h3 : (logEpStar D e g g j : ℝ) = 0 := by linarith [not_lt.1 hj]
        exact_mod_cast h3
      rw [h0]
      exact ⟨Nat.cast_nonneg _, 0, by simp⟩
  · intro m a f x Y u w hL j
    have hψ : g.psi (fun j => (w j : ℝ)) = g.psi (fun j => (w₀ j : ℝ)) := by
      have := hL.2.2.2.1.trans (h1.trans hL₀.2.2.2.1.symm)
      exact (ENNReal.ofReal_eq_ofReal_iff
        (g.psi_nonneg fun j => by exact_mod_cast (hL.2.2.1 j).1.le)
        (g.psi_nonneg fun j => by exact_mod_cast (hL₀.2.2.1 j).1.le)).1 this
    have hwpos : 0 < (w j : ℝ) := by exact_mod_cast (hL.2.2.1 j).1
    obtain ⟨σ, hσ⟩ := g.psi_eq_psi_of_rational (fun j => by exact_mod_cast (hL.2.2.1 j).1.le)
      (fun j => by exact_mod_cast (hL₀.2.2.1 j).1.le)
      (fun j => ⟨_, rfl⟩) (fun j => ⟨_, rfl⟩)
      (by simp only [Fintype.card_fin]; have := logOptimalNopt2_lift_card hD hL; omega)
      (by simp only [Fintype.card_fin]; have := logOptimalNopt2_lift_card hD₀ hL₀; omega) hψ
    have hq : w j = w₀ (σ ⟨j, hwpos⟩) := by
      have := hσ ⟨j, hwpos⟩
      exact_mod_cast this.symm
    rw [hq]
    exact logOptimalNopt2_int_of_den_dvd (Dvd.dvd.mul_right
      (Finset.dvd_prod_of_mem (fun j => (w₀ j).den) (Finset.mem_univ _)) _)

end Optimal

end LargeCharacteristic.Mixed

end
