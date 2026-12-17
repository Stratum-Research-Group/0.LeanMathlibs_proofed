import Foliation.AllRanks.Global.Stages.DerivationLiftAlongStep
import Foliation.AllRanks.Global.Stages.ZigzagAtNextStage

noncomputable section

namespace Foliation.AllRanks.Global.Stages.DerivationLift

open Resolution Polynomial

universe u

section K1

variable {E : Type u} [Field E]

theorem hasTangentLift_ringEquiv {M1 M' : Type u} [CommRing M1] [CommRing M'] (ε : M1 ≃+* M') (Δ1 : DerivationDatum M1) (Δ' : DerivationDatum M')
    (hr : Δ'.rank = Δ1.rank) (hD : ∀ i f, Δ'.derivation (Fin.cast hr.symm i) (ε f) = ε (Δ1.derivation i f))
    (hR : Δ'.ideal = Δ1.ideal.map (ε : M1 →+* M')) (π1 : M1 →+* E) (π' : M' →+* E) (hπ : ∀ f, π' (ε f) = π1 f)
    {R : Type*} [CommRing R] [Algebra R E] (θ : Derivation R E E) (h : HasTangentLift Δ1 π1 θ) : HasTangentLift Δ' π' θ := by
  obtain ⟨Th, hTh, hTR⟩ := h
  have hε : ∀ f, Δ'.action (fun i => ε (Th (Fin.cast hr i))) (ε f) = ε (Δ1.action Th f) := by
    intro f
    unfold DerivationDatum.action
    rw [_root_.map_sum]
    refine Fintype.sum_equiv (finCongr hr) _ _ (fun i => ?_)
    have hi : i = Fin.cast hr.symm (Fin.cast hr i) := by simp
    conv_lhs => rw [hi]
    rw [hD, Fin.cast_cast, Fin.cast_eq_self, _root_.map_mul]
    rfl
  refine ⟨fun i => ε (Th (Fin.cast hr i)), fun m => ?_, fun f hf => ?_⟩
  · obtain ⟨x, rfl⟩ := ε.surjective m
    rw [hε, hπ, hπ, hTh]
  · rw [hR] at hf ⊢
    obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_of_equiv ε f).1 hf
    rw [hε]
    exact Ideal.mem_map_of_mem _ (hTR x hx)

variable {M : Type u} [CommRing M] {r : ℕ} (ci : BlowupChartData M r)

theorem radicalInv_mul_radical : ci.radicalInv * ci.radical = 1 := by
  unfold BlowupChartData.radicalInv BlowupChartData.radical
  rw [IsLocalization.mk'_spec, _root_.map_one]

theorem radicalZpow_neg_mul (n : ℕ) : ci.radicalZpow (-(n : ℤ)) * ci.radical ^ n = 1 := by
  unfold BlowupChartData.radicalZpow
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [if_neg (by omega)]
    simp only [neg_neg, Int.toNat_natCast]
    rw [← mul_pow, radicalInv_mul_radical, one_pow]

theorem radical_pow : ci.radical ^ (ci.denominator * ci.exponent) = ci.toAdjoinRadicalAway ci.radicand := by
  have h := AdjoinRoot.eval₂_root ci.radicalPolynomial
  unfold BlowupChartData.radicalPolynomial at h
  simp only [eval₂_sub, eval₂_X_pow, eval₂_C] at h
  rw [sub_eq_zero] at h
  have h' : AdjoinRoot.root ci.radicalPolynomial ^ (ci.denominator * ci.exponent) = AdjoinRoot.of ci.radicalPolynomial ci.radicand := h
  unfold BlowupChartData.radical BlowupChartData.toAdjoinRadicalAway
  rw [← _root_.map_pow, h', IsScalarTower.algebraMap_apply M ci.AdjoinRadical ci.AdjoinRadicalAway ci.radicand, AdjoinRoot.algebraMap_eq]

theorem radicalInChart_pow : ci.radicalInChart ^ (ci.denominator * ci.exponent) = algebraMap M ci.chartRing ci.radicand := by
  apply Subtype.ext
  rw [SubmonoidClass.coe_pow]
  exact radical_pow ci

theorem derivationAlongUnique_chartRing (π1 : ci.chartRing →+* E) (hs : π1 ci.radicalInChart ≠ 0) (hwN : 1 ≤ ci.denominator * ci.exponent)
    (hE : ((ci.denominator * ci.exponent : ℕ) : E) ≠ 0) : DerivationAlongUnique (algebraMap M ci.chartRing) π1 := by
  intro d hd h0
  have hdS : d ci.radicalInChart = 0 := by
    obtain ⟨m, hm⟩ : ∃ m, ci.denominator * ci.exponent = m + 1 := ⟨ci.denominator * ci.exponent - 1, by omega⟩
    have h1 := isDerivationAlong_pow hd ci.radicalInChart m
    rw [← hm, radicalInChart_pow, h0] at h1
    have h2 : ((ci.denominator * ci.exponent : ℕ) : E) * π1 ci.radicalInChart ^ m ≠ 0 := mul_ne_zero hE (pow_ne_zero _ hs)
    exact (mul_eq_zero.1 h1.symm).resolve_left h2
  have hdSn : ∀ n : ℕ, d (ci.radicalInChart ^ n) = 0 := by
    intro n
    rcases n with _ | m
    · rw [pow_zero]; exact isDerivationAlong_one hd
    · rw [isDerivationAlong_pow hd, hdS, mul_zero]
  intro x
  have hx : (x : ci.AdjoinRadicalAway) ∈ Algebra.adjoin M ({ci.radical} ∪ {y | ∃ q ∈ ci.idealGens, y = ci.toAdjoinRadicalAway q.1 * ci.radicalZpow (-(q.2 : ℤ))}) := x.2
  have key : ∀ (y : ci.AdjoinRadicalAway) (hy : y ∈ Algebra.adjoin M ({ci.radical} ∪
      {y | ∃ q ∈ ci.idealGens, y = ci.toAdjoinRadicalAway q.1 * ci.radicalZpow (-(q.2 : ℤ))})), d ⟨y, hy⟩ = 0 := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with hy | ⟨q, hq, rfl⟩
      · obtain rfl : y = ci.radical := hy
        exact hdS
      · have hmem : ci.toAdjoinRadicalAway q.1 * ci.radicalZpow (-(q.2 : ℤ)) ∈ Algebra.adjoin M ({ci.radical} ∪
            {y | ∃ q ∈ ci.idealGens, y = ci.toAdjoinRadicalAway q.1 * ci.radicalZpow (-(q.2 : ℤ))}) :=
          Algebra.subset_adjoin (Set.mem_union_right _ ⟨q, hq, rfl⟩)
        have heq : (⟨_, hmem⟩ : ci.chartRing) * ci.radicalInChart ^ q.2 = algebraMap M ci.chartRing q.1 := by
          apply Subtype.ext
          show ci.toAdjoinRadicalAway q.1 * ci.radicalZpow (-(q.2 : ℤ)) * ci.radical ^ q.2 = ci.toAdjoinRadicalAway q.1
          rw [mul_assoc, radicalZpow_neg_mul, mul_one]
        have e1 := congrArg d heq
        rw [hd.2, hdSn, mul_zero, zero_add, h0, _root_.map_pow] at e1
        exact (mul_eq_zero.1 e1).resolve_left (pow_ne_zero _ hs)
    | algebraMap m => exact h0 m
    | add x y hx' hy' hx hy =>
      have : (⟨x + y, Subalgebra.add_mem _ hx' hy'⟩ : ci.chartRing) = ⟨x, hx'⟩ + ⟨y, hy'⟩ := rfl
      rw [this, hd.1, hx, hy, add_zero]
    | mul x y hx' hy' hx hy =>
      have : (⟨x * y, Subalgebra.mul_mem _ hx' hy'⟩ : ci.chartRing) = ⟨x, hx'⟩ * ⟨y, hy'⟩ := rfl
      rw [this, hd.2, hx, hy, mul_zero, mul_zero, add_zero]
  exact key x hx

theorem hasTangentLift_kummerChart (Δ : DerivationDatum M) (hr : Δ.rank = r) (v : List ℚ) (hH : ci.ChartHypotheses Δ hr v) (Dt : Fin r → IntDerivation ci.AdjoinRadicalAway)
    (hExt : ci.IsActionExtension Δ hr Dt) (D1 : DerivationDatum ci.chartRing) (hCD : ci.IsChartDatum Δ hr Dt D1) (π : M →+* E)
    (π1 : ci.chartRing →+* E) (hπ : ∀ f, π1 (algebraMap M ci.chartRing f) = π f) (hs : π1 ci.radicalInChart ≠ 0)
    {R : Type*} [CommRing R] [Algebra R E] (θ : Derivation R E E) (h : HasTangentLift Δ π θ) : HasTangentLift D1 π1 θ := by
  classical
  obtain ⟨Θ, hΘπ, hΘR⟩ := h
  obtain ⟨hH1, hR1⟩ := AnyUniverse.symmetryLiftsToBlowupChart Δ hr ci v hH Dt hExt Θ hΘR
  obtain ⟨hh, hD1, -, hRR⟩ := hCD
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ci.chartRing).1 hH1
  let Th1 : Fin D1.rank → ci.chartRing := fun i => c (Fin.cast hh i)
  have hcj : ∀ j, ci.toAdjoinRadicalAway (Θ (Fin.cast hr.symm j)) = ∑ l, (c l : ci.AdjoinRadicalAway) * ci.chartBasis l j := by
    intro j
    have := congrFun hc j
    rw [← this, Finset.sum_apply]
    rfl
  have hkey : ∀ m : ci.chartRing, ((D1.action Th1 m : ci.chartRing) : ci.AdjoinRadicalAway) =
      ci.actionLocal Dt (fun i => ci.toAdjoinRadicalAway (Θ (Fin.cast hr.symm i))) (m : ci.AdjoinRadicalAway) := by
    intro m
    unfold DerivationDatum.action BlowupChartData.actionLocal
    rw [AddSubmonoidClass.coe_finsetSum]
    simp only [Subalgebra.coe_mul, hD1, hcj]
    unfold BlowupChartData.actionLocal
    have hre : ∑ i : Fin D1.rank, (c (Fin.cast hh i) : ci.AdjoinRadicalAway) * ∑ j, ci.chartBasis (Fin.cast hh i) j * Dt j (m : ci.AdjoinRadicalAway) =
        ∑ l : Fin (ci.numContacts + ci.complementRank), (c l : ci.AdjoinRadicalAway) * ∑ j, ci.chartBasis l j * Dt j (m : ci.AdjoinRadicalAway) :=
      Fintype.sum_equiv (finCongr hh) _ _ (fun i => rfl)
    rw [hre]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  have hwN : 1 ≤ ci.denominator * ci.exponent := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by have := hH.2.1; omega)
    (by have := hH.2.2.1; omega))
  have hE : ((ci.denominator * ci.exponent : ℕ) : E) ≠ 0 := by
    have hu := hH.1.2.1 (ci.denominator * ci.exponent) (by omega)
    have hu' := hu.map π
    rw [_root_.map_natCast] at hu'
    exact hu'.ne_zero
  have hU := derivationAlongUnique_chartRing ci π1 hs hwN hE
  have halg : ∀ f, D1.action Th1 (algebraMap M ci.chartRing f) = algebraMap M ci.chartRing (Δ.action Θ f) := by
    intro f
    apply Subtype.ext
    rw [hkey]
    show ci.actionLocal Dt (fun i => ci.toAdjoinRadicalAway (Θ (Fin.cast hr.symm i))) (ci.toAdjoinRadicalAway f) = ci.toAdjoinRadicalAway (Δ.action Θ f)
    unfold BlowupChartData.actionLocal DerivationDatum.action
    rw [_root_.map_sum]
    refine Fintype.sum_equiv (finCongr hr.symm) _ _ (fun i => ?_)
    have hi : i = Fin.cast hr (Fin.cast hr.symm i) := by simp
    conv_lhs => rw [hi]
    rw [hExt, Fin.cast_cast, Fin.cast_eq_self, _root_.map_mul]
    rfl
  refine ⟨Th1, fun m => ?_, fun f hf => ?_⟩
  · have h0 : ∀ f, π1 (D1.action Th1 (algebraMap M ci.chartRing f)) - θ (π1 (algebraMap M ci.chartRing f)) = 0 := by
      intro f; rw [halg, hπ, hπ, hΘπ, sub_self]
    exact sub_eq_zero.1 (hU _ (isDerivationAlong_sub (isDerivationAlong_act π1 D1 Th1) (isDerivationAlong_comp π1 θ)) h0 m)
  · rw [hRR] at hf ⊢
    obtain ⟨z, hz, hzeq⟩ := hR1 f hf
    have : D1.action Th1 f = z := Subtype.ext (by rw [hkey, hzeq])
    rw [this]; exact hz

end K1

end Foliation.AllRanks.Global.Stages.DerivationLift

end
