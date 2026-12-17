import Foliation.AllRanks.Global.Stages.ReesIdealBaseChange
import Foliation.AllRanks.Global.Stages.StageDatumRestriction
import Foliation.AllRanks.Resolution.KummerChartChangeOfEquation

noncomputable section

universe u

namespace Foliation.AllRanks.Global.Stages

open Resolution Stages Polynomial

theorem intDerivation_map_mul {A : Type u} [CommRing A] (D : IntDerivation A) (a b : A) : D (a * b) = a * D b + b * D a := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

theorem intDerivation_map_pow {A : Type u} [CommRing A] (D : IntDerivation A) (a : A) (n : ℕ) :
    D (a ^ n) = (n : A) * a ^ (n - 1) * D a := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, mul_assoc]

theorem unitRootAlgebra_derivation_eq_zero {L : Type u} [CommRing L] {r : ℕ} (ci : BlowupChartData L r) (u : ci.chartRing)
    (E : IntDerivation (ci.UnitRootAlgebra u)) (hE : ∀ m, E (ci.unitRootAlgebraMap u m) = 0)
    (hn : IsUnit ((ci.denominator * ci.exponent : ℕ) : ci.UnitRootAlgebra u)) (ht : IsUnit (ci.unitRoot u)) :
    ∀ b, E b = 0 := by
  have hloc : ∀ a : ci.ChartAway u, E (AdjoinRoot.of (ci.unitRootPolynomial u) a) = 0 := by
    intro a
    rw [← AdjoinRoot.algebraMap_eq]
    exact Foliation.AllRanks.Global.Stages.RootAdjoinedRingAway.leibniz_eq_zero_of_isLocalization (Submonoid.powers u) (algebraMap (ci.ChartAway u) (ci.UnitRootAlgebra u))
      (fun a => E (algebraMap (ci.ChartAway u) (ci.UnitRootAlgebra u) a))
      (fun a b => by rw [_root_.map_mul, intDerivation_map_mul])
      (fun m => hE m) a
  have hroot : E (AdjoinRoot.root (ci.unitRootPolynomial u)) = 0 := by
    have h0 : (ci.unitRootPolynomial u).eval₂ (AdjoinRoot.of (ci.unitRootPolynomial u)) (AdjoinRoot.root (ci.unitRootPolynomial u)) = 0 :=
      AdjoinRoot.eval₂_root _
    rw [RootExtension.eval₂_unitRootPolynomial] at h0
    have h1 := congrArg E (sub_eq_zero.mp h0)
    rw [intDerivation_map_pow, hloc] at h1
    have hu2 : IsUnit (((ci.denominator * ci.exponent : ℕ) : ci.UnitRootAlgebra u) * AdjoinRoot.root (ci.unitRootPolynomial u) ^ (ci.denominator * ci.exponent - 1)) :=
      hn.mul (ht.pow _)
    exact hu2.mul_right_eq_zero.mp h1
  intro b
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective b
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [RingHom.map_add, _root_.map_add, hp, hq, add_zero]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, _root_.map_mul, _root_.map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
      intDerivation_map_mul, intDerivation_map_pow, hroot, hloc]
    simp

theorem moveZigzag_of_same_datum_two_radicands {L : Type u} [CommRing L] {T1 : Type u} [CommRing T1] [IsDomain T1] [IsLocalRing T1]
    (Δ : DerivationDatum L) (vc : List ℚ) (ch : BlowupChartData L Δ.rank) (F' : L)
    (hch : ch.ChartHypotheses Δ rfl vc) (hch' : ({ch with radicand := F'} : BlowupChartData L Δ.rank).ChartHypotheses Δ rfl vc)
    (Dt1 : Fin Δ.rank → IntDerivation ch.AdjoinRadicalAway) (hDt1 : ch.IsActionExtension Δ rfl Dt1) (C1 : DerivationDatum ch.chartRing)
    (hC1 : ch.IsChartDatum Δ rfl Dt1 C1)
    (Dt2 : Fin Δ.rank → IntDerivation ({ch with radicand := F'} : BlowupChartData L Δ.rank).AdjoinRadicalAway)
    (hDt2 : ({ch with radicand := F'} : BlowupChartData L Δ.rank).IsActionExtension Δ rfl Dt2)
    (C2 : DerivationDatum ({ch with radicand := F'} : BlowupChartData L Δ.rank).chartRing)
    (hC2 : ({ch with radicand := F'} : BlowupChartData L Δ.rank).IsChartDatum Δ rfl Dt2 C2)
    (πL : L →+* T1) (y z : T1) (hy : y ≠ 0) (hz : IsUnit z) (n : ℕ)
    (p1 : ch.chartRing →+* T1) (p2 : ({ch with radicand := F'} : BlowupChartData L Δ.rank).chartRing →+* T1)
    (hp1 : ∀ f, p1 (algebraMap L ch.chartRing f) = πL f)
    (hp2 : ∀ f, p2 (algebraMap L ({ch with radicand := F'} : BlowupChartData L Δ.rank).chartRing f) = πL f)
    (hs1 : p1 ch.radicalInChart = y) (hs2 : p2 ({ch with radicand := F'} : BlowupChartData L Δ.rank).radicalInChart = z * y)
    (hok1 : (⟨ch.chartRing, C1, n, p1⟩ : PointedDatum.{u, u} T1).IsDatumWithIdealInKer)
    (hok2 : (⟨_, C2, n, p2⟩ : PointedDatum.{u, u} T1).IsDatumWithIdealInKer) :
    MoveZigzag (⟨ch.chartRing, C1, n, p1⟩ : PointedDatum.{u, u} T1) ⟨_, C2, n, p2⟩ := by
  classical
  have hw : 1 ≤ ch.denominator := hch.2.1
  have hN : 1 ≤ ch.exponent := hch.2.2.1
  have hwN0 : ch.denominator * ch.exponent ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hok1' : C1.IsLieDatum ∧ C1.ideal ≤ RingHom.ker p1 := hok1

  have hF' : F' ∈ ch.reesIdeal (((ch.denominator * ch.exponent : ℕ) : ℚ) / ch.denominator) := by
    have h0 : F' ∈ ch.reesIdeal (ch.exponent : ℚ) := hch'.2.2.2.2.2.2.2.2.2.2.1
    have hw0 : (ch.denominator : ℚ) ≠ 0 := by exact_mod_cast (show ch.denominator ≠ 0 by omega)
    have e : (((ch.denominator * ch.exponent : ℕ) : ℚ) / ch.denominator) = (ch.exponent : ℚ) := by
      push_cast
      field_simp
    rw [e]
    exact h0
  have humem : ch.toAdjoinRadicalAway F' * ch.radicalZpow (-((ch.denominator * ch.exponent : ℕ) : ℤ)) ∈ ch.chartRing := by
    rw [BlowupChartGenerators.radicalZpow_neg_natCast]
    exact BlowupChartGenerators.ι_mul_radicalInv_pow_mem_of_mem_Jr ch hw _ F' hF'
  let u : ch.chartRing := ⟨_, humem⟩
  have hu : (u : ch.AdjoinRadicalAway) = ch.toAdjoinRadicalAway F' * ch.radicalZpow (-((ch.denominator * ch.exponent : ℕ) : ℤ)) := rfl

  have hus : u * ch.radicalInChart ^ (ch.denominator * ch.exponent) = algebraMap L ch.chartRing F' := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_algebraMap]
    show ch.toAdjoinRadicalAway F' * ch.radicalZpow (-((ch.denominator * ch.exponent : ℕ) : ℤ)) * ch.radical ^ (ch.denominator * ch.exponent) = ch.toAdjoinRadicalAway F'
    rw [BlowupChartGenerators.radicalZpow_neg_natCast, mul_assoc, ← mul_pow, mul_comm ch.radicalInv, BlowupChartGenerators.radical_mul_radicalInv, one_pow,
      mul_one]
  have hs2pow : ({ch with radicand := F'} : BlowupChartData L Δ.rank).radicalInChart ^ (ch.denominator * ch.exponent) =
      algebraMap L ({ch with radicand := F'} : BlowupChartData L Δ.rank).chartRing F' :=
    RootExtension.radicalInChart_pow_eq ({ch with radicand := F'} : BlowupChartData L Δ.rank)
  have hpu : p1 u = z ^ (ch.denominator * ch.exponent) := by
    have e1 := congrArg p1 hus
    rw [_root_.map_mul, _root_.map_pow, hs1, hp1] at e1
    have e2 := congrArg p2 hs2pow
    rw [_root_.map_pow, hs2, hp2] at e2
    have e3 : p1 u * y ^ (ch.denominator * ch.exponent) = z ^ (ch.denominator * ch.exponent) * y ^ (ch.denominator * ch.exponent) := by
      rw [e1, ← e2, mul_pow]
    exact mul_right_cancel₀ (pow_ne_zero _ hy) e3
  have hpuU : IsUnit (p1 u) := by
    rw [hpu]
    exact hz.pow _
  have hnot : u ∉ RingHom.ker p1 := fun h => hpuU.ne_zero (RingHom.mem_ker.mp h)

  obtain ⟨φ1', tinv, -, ht, -, hφM, hφs, -, -, hR, hDB⟩ :=
    kummerChart_independent_of_equation Δ rfl ch vc F' hch hch' u hu (RingHom.ker p1) (RingHom.ker_isPrime p1) hnot
  have hC1c := hC1
  have hC2c := hC2
  obtain ⟨h1, -, -, hR1⟩ := hC1c
  obtain ⟨h2, -, -, hR2⟩ := hC2c
  obtain ⟨DB, hDBi⟩ := hDB Dt1 Dt2 hDt1 hDt2 C1 C2 hC1 hC2 h1 h2
  have hcc1 : ∀ i, Fin.cast h1.symm (Fin.cast h1 i) = i := fun i => Fin.ext rfl
  have hcc2 : ∀ i, Fin.cast h2.symm (Fin.cast h2 i) = i := fun i => Fin.ext rfl
  have key1 : ∀ i f, DB (Fin.cast h1 i) (ch.unitRootAlgebraMap u f) = ch.unitRootAlgebraMap u (C1.derivation i f) := by
    intro i f
    have e := (hDBi (Fin.cast h1 i)).1 f
    rwa [hcc1] at e

  have hnM : IsUnit ((ch.denominator * ch.exponent : ℕ) : ch.UnitRootAlgebra u) := by
    have e := (hok1'.1.2.1 (ch.denominator * ch.exponent) hwN0).map (ch.unitRootAlgebraMap u)
    rwa [_root_.map_natCast] at e
  have htU : IsUnit (ch.unitRoot u) := ⟨⟨_, tinv, ht, by rw [mul_comm]; exact ht⟩, rfl⟩
  let finv : Fin (ch.numContacts + ch.complementRank) → ch.UnitRootAlgebra u :=
    Fin.addCases (motive := fun _ => ch.UnitRootAlgebra u) (fun l => tinv ^ ch.scaledWeight l) (fun _ => 1)
  have hfinv : ∀ j, Fin.addCases (motive := fun _ => ch.UnitRootAlgebra u) (fun l => ch.unitRoot u ^ ch.scaledWeight l) (fun _ => 1) j *
      finv j = 1 := by
    intro j
    induction j using Fin.addCases with
    | left l =>
      simp only [finv, Fin.addCases_left]
      rw [← mul_pow, ht, one_pow]
    | right t =>
      simp only [finv, Fin.addCases_right, mul_one]
  have hfinvU : ∀ j, IsUnit (finv j) := fun j =>
    ⟨⟨finv j, _, by rw [mul_comm]; exact hfinv j, hfinv j⟩, rfl⟩

  let DB' : Fin C1.rank → IntDerivation (ch.UnitRootAlgebra u) := fun i => DB (Fin.cast h1 i)
  have hcompat : C1.CompatibleDerivations (ch.unitRootAlgebraMap u) DB' := fun i f => key1 i f
  have hNoeth : IsNoetherianRing (ch.UnitRootAlgebra u) := by
    have : IsNoetherianRing ch.chartRing := hok1'.1.1
    have : IsNoetherianRing (ch.ChartAway u) :=
      IsLocalization.isNoetherianRing (Submonoid.powers u) _ inferInstance
    infer_instance
  have hext : ∀ E : IntDerivation (ch.UnitRootAlgebra u), (∀ m, E (ch.unitRootAlgebraMap u m) = 0) → ∀ b, E b = 0 :=
    fun E hE => unitRootAlgebra_derivation_eq_zero ch u E hE hnM htU
  let πu : ch.ChartAway u →+* T1 := IsLocalization.Away.lift u hpuU
  have hroot3 : (ch.unitRootPolynomial u).eval₂ πu z = 0 := by
    rw [RootExtension.eval₂_unitRootPolynomial, IsLocalization.Away.lift_eq, hpu, sub_self]
  let π3 : ch.UnitRootAlgebra u →+* T1 := AdjoinRoot.lift πu z hroot3
  have hπ3 : ∀ m, π3 (ch.unitRootAlgebraMap u m) = p1 m := by
    intro m
    show AdjoinRoot.lift πu z hroot3 (AdjoinRoot.of _ (algebraMap ch.chartRing (ch.ChartAway u) m)) = p1 m
    rw [AdjoinRoot.lift_of, IsLocalization.Away.lift_eq]
  have hπ3t : π3 (ch.unitRoot u) = z := by
    show AdjoinRoot.lift πu z hroot3 (AdjoinRoot.root _) = z
    rw [AdjoinRoot.lift_root]
  let Z3 : PointedDatum.{u, u} T1 := ⟨ch.UnitRootAlgebra u, C1.baseChange (ch.unitRootAlgebraMap u) DB', n, π3⟩
  have hZ3 : Z3.IsDatumWithIdealInKer := by
    refine ⟨StageRestriction.isLieDatum_baseChange (ch.unitRootAlgebraMap u) hext hNoeth C1 hok1'.1 DB' hcompat, ?_⟩
    show Ideal.map (ch.unitRootAlgebraMap u) C1.ideal ≤ RingHom.ker π3
    rw [Ideal.map_le_iff_le_comap]
    intro m hm
    rw [Ideal.mem_comap, RingHom.mem_ker, hπ3]
    exact RingHom.mem_ker.mp (hok1'.2 hm)

  have moveC : IsBaseChangeMove (⟨ch.chartRing, C1, n, p1⟩ : PointedDatum.{u, u} T1) Z3 := by
    refine ⟨ch.unitRootAlgebraMap u, rfl, 1, by simp, fun i f => ?_, rfl, RingHom.ext hπ3, rfl⟩
    refine (key1 i f).trans ?_
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

  have h12 : C1.rank = C2.rank := h1.trans h2.symm
  have hsv : (π3.comp φ1') ({ch with radicand := F'} : BlowupChartData L Δ.rank).radicalInChart =
      p2 ({ch with radicand := F'} : BlowupChartData L Δ.rank).radicalInChart := by
    rw [RingHom.comp_apply, hφs, _root_.map_mul, hπ3, hπ3t, hs1, hs2, mul_comm]
  have hπd : π3.comp φ1' = p2 := by
    refine chartRing_ringHom_ext_of_domain ({ch with radicand := F'} : BlowupChartData L Δ.rank) (π3.comp φ1') p2 (fun f => ?_) hsv ?_
    · rw [RingHom.comp_apply, ← hφM f, hπ3, hp1, hp2]
    · rw [hsv, hs2]
      exact mul_ne_zero hz.ne_zero hy
  have moveD : IsBaseChangeMove (⟨_, C2, n, p2⟩ : PointedDatum.{u, u} T1) Z3 := by
    refine ⟨φ1', h12, Matrix.diagonal (fun i => finv (Fin.cast h2 i)), ?_, fun i f => ?_, ?_, hπd, rfl⟩
    · rw [Matrix.det_diagonal]
      exact Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one (fun i _ => hfinvU _)
    · have e1 : Fin.cast h1 (Fin.cast h12.symm i) = Fin.cast h2 i := Fin.ext rfl
      have e2 := (hDBi (Fin.cast h2 i)).2 f
      rw [hcc2] at e2
      show DB (Fin.cast h1 (Fin.cast h12.symm i)) (φ1' f) = _
      rw [e1]
      simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [e2, ← mul_assoc, mul_comm (finv _), hfinv, one_mul]
    · show Ideal.map (ch.unitRootAlgebraMap u) C1.ideal = Ideal.map φ1' C2.ideal
      rw [hR1, hR2]
      exact hR
  exact MoveZigzag.head hok1 (Or.inl moveC) (MoveZigzag.head hZ3 (Or.inr (Or.inl moveD)) (MoveZigzag.refl _ hok2))

end Foliation.AllRanks.Global.Stages

end
