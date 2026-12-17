import Foliation.AllRanks.Resolution.WeightScalingChart
import Foliation.AllRanks.Resolution.ChartBasisBaseChange

universe u

noncomputable section

namespace Foliation.AllRanks.Resolution.WeightScaling

open Polynomial Resolution BlowupChartGenerators

variable {M : Type u} [CommRing M] {r : ℕ} (ci : BlowupChartData M r) (c : ℕ)

theorem isUnit_natCast_of_isLieDatum (Δ : DerivationDatum M) (hD : Δ.IsLieDatum) {B : Type*} [CommRing B] (κ : M →+* B) (n : ℕ)
    (hn : n ≠ 0) : IsUnit ((n : ℕ) : B) := by
  have := (hD.2.1 n hn).map κ
  rwa [_root_.map_natCast] at this

theorem derivation_weightScaleAlgHom_apply (Δ : DerivationDatum M) (hr : Δ.rank = r) (hD : Δ.IsLieDatum) (hw : 1 ≤ ci.denominator) (hN : 1 ≤ ci.exponent)
    (hc : 1 ≤ c) (Dt : Fin r → IntDerivation ci.AdjoinRadicalAway) (Dt' : Fin r → IntDerivation (scaleWeight ci c).AdjoinRadicalAway)
    (hE : ci.IsActionExtension Δ hr Dt) (hE' : (scaleWeight ci c).IsActionExtension Δ hr Dt') :
    ∀ i x, Dt' i (weightScaleAlgHom ci c hc x) = weightScaleAlgHom ci c hc (Dt i x) := by
  intro i
  have hi : Fin.cast hr (Fin.cast hr.symm i) = i := Fin.ext rfl
  have hz := eq_zero_of_leibniz_of_ι ci (weightScaleAlgHom ci c hc).toRingHom (fun x => Dt' i (weightScaleAlgHom ci c hc x) - weightScaleAlgHom ci c hc (Dt i x))
    (fun x y => by simp only [_root_.map_add]; ring)
    (fun x y => by
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, _root_.map_mul, Derivation.leibniz, smul_eq_mul,
        _root_.map_add]
      ring)
    (fun m => by
      have h1 := hE (Fin.cast hr.symm i) m
      have h2 := hE' (Fin.cast hr.symm i) m
      rw [hi] at h1 h2
      show Dt' i (weightScaleAlgHom ci c hc (ci.toAdjoinRadicalAway m)) - weightScaleAlgHom ci c hc (Dt i (ci.toAdjoinRadicalAway m)) = 0
      rw [weightScaleAlgHom_ι, h1, h2, weightScaleAlgHom_ι, sub_self])
    (isUnit_natCast_of_isLieDatum Δ hD (scaleWeight ci c).toAdjoinRadicalAway _ (Nat.mul_ne_zero (by omega) (by omega)))
    (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)))
  intro x
  exact sub_eq_zero.mp (hz x)

theorem chartBasis_scaleWeight (hc : 1 ≤ c) (j : Fin (ci.numContacts + ci.complementRank)) :
    (scaleWeight ci c).chartBasis j = fun i => weightScaleAlgHom ci c hc (ci.chartBasis j i) := _root_.funext (chartBasis_scaleWeight_apply ci c hc j)

section data

variable (Δ : DerivationDatum M) (hr : Δ.rank = r) (hD : Δ.IsLieDatum) (hw : 1 ≤ ci.denominator) (hN : 1 ≤ ci.exponent)
    (hc : 1 ≤ c) (Dt : Fin r → IntDerivation ci.AdjoinRadicalAway) (Dt' : Fin r → IntDerivation (scaleWeight ci c).AdjoinRadicalAway)
    (hE : ci.IsActionExtension Δ hr Dt) (hE' : (scaleWeight ci c).IsActionExtension Δ hr Dt')

include hD hw hN hE hE'

theorem actionLocal_weightScaleAlgHom (η : Fin r → ci.AdjoinRadicalAway) (g : ci.AdjoinRadicalAway) :
    (scaleWeight ci c).actionLocal Dt' (fun i => weightScaleAlgHom ci c hc (η i)) (weightScaleAlgHom ci c hc g) = weightScaleAlgHom ci c hc (ci.actionLocal Dt η g) := by
  unfold BlowupChartData.actionLocal
  rw [_root_.map_sum]
  exact Finset.sum_congr rfl (fun i _ => by rw [_root_.map_mul, derivation_weightScaleAlgHom_apply ci c Δ hr hD hw hN hc Dt Dt' hE hE'])

theorem bracketLocal_weightScaleAlgHom (η ζ : Fin r → ci.AdjoinRadicalAway) :
    (scaleWeight ci c).bracketLocal Δ hr Dt' (fun i => weightScaleAlgHom ci c hc (η i)) (fun i => weightScaleAlgHom ci c hc (ζ i)) =
      fun k => weightScaleAlgHom ci c hc (ci.bracketLocal Δ hr Dt η ζ k) := by
  funext k
  unfold BlowupChartData.bracketLocal
  simp only [_root_.map_add, _root_.map_sub, _root_.map_sum, _root_.map_mul, weightScaleAlgHom_ι]
  rw [actionLocal_weightScaleAlgHom ci c Δ hr hD hw hN hc Dt Dt' hE hE', actionLocal_weightScaleAlgHom ci c Δ hr hD hw hN hc Dt Dt' hE hE']

end data

theorem chartDatum_scaleWeight_eq_baseChange (Δ : DerivationDatum M) (hr : Δ.rank = r) (v : List ℚ) (hc : 1 ≤ c) (h : ci.ChartHypotheses Δ hr v)
    (Dt : Fin r → IntDerivation ci.AdjoinRadicalAway) (Dt' : Fin r → IntDerivation (scaleWeight ci c).AdjoinRadicalAway)
    (hE : ci.IsActionExtension Δ hr Dt) (hE' : (scaleWeight ci c).IsActionExtension Δ hr Dt')
    (D1 : DerivationDatum ci.chartRing) (D1' : DerivationDatum (scaleWeight ci c).chartRing) (hD1 : ci.IsChartDatum Δ hr Dt D1)
    (hD1' : (scaleWeight ci c).IsChartDatum Δ hr Dt' D1') :
    ∃ τ' : ci.chartRing →+* (scaleWeight ci c).chartRing, (∀ m, (τ' m : (scaleWeight ci c).AdjoinRadicalAway) = weightScaleAlgHom ci c hc m) ∧
      ∃ h1 : D1'.rank = D1.rank, (∀ i f, D1'.derivation (Fin.cast h1.symm i) (τ' f) = τ' (D1.derivation i f)) ∧
        (∀ i j l, D1'.structConst (Fin.cast h1.symm i) (Fin.cast h1.symm j) (Fin.cast h1.symm l)
          = τ' (D1.structConst i j l)) ∧ D1'.ideal = D1.ideal.map τ' := by
  have hH := h
  obtain ⟨hD, hw, hN, -, -, -, -, hU, -⟩ := hH
  obtain ⟨h0, hDD, hc1, hR⟩ := hD1
  obtain ⟨h0', hDD', hc1', hR'⟩ := hD1'
  have h1 : D1'.rank = D1.rank := h0'.trans h0.symm
  refine ⟨weightScaleRingHom ci c hc, coe_weightScaleRingHom ci c hc, h1, ?_, ?_, ?_⟩
  · intro i f
    apply Subtype.ext
    rw [hDD', coe_weightScaleRingHom, coe_weightScaleRingHom, hDD]
    have hcast : Fin.cast h0' (Fin.cast h1.symm i) = Fin.cast h0 i := Fin.ext rfl
    rw [hcast, chartBasis_scaleWeight ci c hc, actionLocal_weightScaleAlgHom ci c Δ hr hD hw hN hc Dt Dt' hE hE']
  · intro i j l
    apply Subtype.ext
    rw [coe_weightScaleRingHom]
    have e1 := hc1' (Fin.cast h1.symm i) (Fin.cast h1.symm j)
    have hci : Fin.cast h0' (Fin.cast h1.symm i) = Fin.cast h0 i := Fin.ext rfl
    have hcj : Fin.cast h0' (Fin.cast h1.symm j) = Fin.cast h0 j := Fin.ext rfl
    rw [hci, hcj, chartBasis_scaleWeight ci c hc (Fin.cast h0 i), chartBasis_scaleWeight ci c hc (Fin.cast h0 j),
      bracketLocal_weightScaleAlgHom ci c Δ hr hD hw hN hc Dt Dt' hE hE', hc1 i j] at e1

    set A : Fin (ci.numContacts + ci.complementRank) → (scaleWeight ci c).AdjoinRadicalAway := fun q =>
      ((D1'.structConst (Fin.cast h1.symm i) (Fin.cast h1.symm j) (Fin.cast h0'.symm q) : (scaleWeight ci c).chartRing) :
        (scaleWeight ci c).AdjoinRadicalAway) - weightScaleAlgHom ci c hc (D1.structConst i j (Fin.cast h0.symm q) : ci.AdjoinRadicalAway) with hA
    have hsum : ∀ k, ∑ q, A q * (scaleWeight ci c).chartBasis q k = 0 := by
      intro k
      have ek := congrFun e1 k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, _root_.map_sum, _root_.map_mul] at ek
      have s1 : ∑ l', ((D1'.structConst (Fin.cast h1.symm i) (Fin.cast h1.symm j) l' : (scaleWeight ci c).chartRing) :
          (scaleWeight ci c).AdjoinRadicalAway) * (scaleWeight ci c).chartBasis (Fin.cast h0' l') k =
          ∑ q : Fin (ci.numContacts + ci.complementRank), ((D1'.structConst (Fin.cast h1.symm i) (Fin.cast h1.symm j) (Fin.cast h0'.symm q) :
            (scaleWeight ci c).chartRing) : (scaleWeight ci c).AdjoinRadicalAway) * (scaleWeight ci c).chartBasis q k :=
        Fintype.sum_equiv (finCongr h0') _ _ (fun x => by simp [finCongr_apply])
      have s2 : ∑ l, weightScaleAlgHom ci c hc (D1.structConst i j l : ci.AdjoinRadicalAway) * weightScaleAlgHom ci c hc (ci.chartBasis (Fin.cast h0 l) k) =
          ∑ q : Fin (ci.numContacts + ci.complementRank), weightScaleAlgHom ci c hc (D1.structConst i j (Fin.cast h0.symm q) : ci.AdjoinRadicalAway) * (scaleWeight ci c).chartBasis q k :=
        Fintype.sum_equiv (finCongr h0) _ _ (fun x => by simp [finCongr_apply, chartBasis_scaleWeight_apply ci c hc])
      simp only [hA, sub_mul, Finset.sum_sub_distrib]
      rw [← s1, ← s2, sub_eq_zero]
      exact ek.symm
    have hco := ChartBasis.eq_zero_of_sum_scaled_baseChange_eq_zero ci hU (scaleWeight ci c).toAdjoinRadicalAway (fun m => (scaleWeight ci c).radical ^ (scaleWeight ci c).scaledWeight m)
      (fun m => (radical_isUnit _).pow _) (fun m => A (Fin.castAdd ci.complementRank m)) (fun t => A (Fin.natAdd ci.numContacts t))
      (fun k => by
        have := hsum k
        rw [Fin.sum_univ_add] at this
        refine Eq.trans ?_ this
        congr 1
        · refine Finset.sum_congr rfl (fun m _ => ?_)
          exact (congrArg (fun z => A (Fin.castAdd ci.complementRank m) * z) (chartBasis_castAdd (scaleWeight ci c) m k)).symm
        · refine Finset.sum_congr rfl (fun t _ => ?_)
          exact (congrArg (fun z => A (Fin.natAdd ci.numContacts t) * z) (chartBasis_natAdd (scaleWeight ci c) t k)).symm)
    have hq0 : ∀ q, A q = 0 := fun q =>
      Fin.addCases (motive := fun q => A q = 0) (fun m => hco.1 m) (fun t => hco.2 t) q
    have hq := hq0 (Fin.cast h0 l)
    simp only [hA] at hq
    exact sub_eq_zero.mp hq
  · rw [hR', hR, r1_scaleWeight_eq_span ci c Δ v hr hc h, Ideal.map]
    congr 1
    ext m'
    simp only [Set.mem_image, Set.mem_setOf_eq, SetLike.mem_coe]
    constructor
    · rintro ⟨m, hm, he⟩
      exact ⟨m, hm, Subtype.ext (by rw [coe_weightScaleRingHom, he])⟩
    · rintro ⟨m, hm, rfl⟩
      exact ⟨m, hm, coe_weightScaleRingHom ci c hc m⟩

end Foliation.AllRanks.Resolution.WeightScaling

open Foliation.AllRanks.Resolution WeightScaling in

theorem Foliation.AllRanks.Resolution.chart_scaleWeight_isBaseChange : AnyUniverse.BlowupChartScaleWeight.{u} := by
  intro M _ Δ r hr ci v c hc h
  refine ⟨WeightScaling.hyp_scaleWeight ci c Δ hr v hc h, (WeightScaling.weightScaleAlgHom ci c hc : ci.AdjoinRadicalAway →+* (WeightScaling.scaleWeight ci c).AdjoinRadicalAway), WeightScaling.weightScaleAlgHom_ι ci c hc, WeightScaling.weightScaleAlgHom_radical ci c hc,
    WeightScaling.weightScaleAlgHom_mem_chartRing ci c hc, WeightScaling.m1_scaleWeight_eq_adjoin ci c hc, WeightScaling.span_map_chartFields_eq_chartFields_scaleWeight ci c hc, WeightScaling.r1_scaleWeight_eq_span ci c Δ v hr hc h, ?_⟩
  intro Dt Dt' hE hE' D1 D1' hD1 hD1'
  exact WeightScaling.chartDatum_scaleWeight_eq_baseChange ci c Δ hr v hc h Dt Dt' hE hE' D1 D1' hD1 hD1'
