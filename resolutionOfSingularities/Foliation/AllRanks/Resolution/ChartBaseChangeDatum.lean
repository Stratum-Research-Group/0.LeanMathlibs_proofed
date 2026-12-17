import Foliation.AllRanks.Resolution.ChartBaseChangeHypotheses

universe u

noncomputable section

namespace Foliation.AllRanks.Resolution.ChartBaseChange

open Polynomial Resolution BlowupChartGenerators

variable {M M' : Type u} [CommRing M] [CommRing M'] (Δ : DerivationDatum M) (σ : M →+* M')
  (D' : Fin Δ.rank → IntDerivation M') (ci : BlowupChartData M Δ.rank)

theorem chartInputMap_w : (chartInputMap σ ci).denominator = ci.denominator := rfl

section data

variable (hD : Δ.IsLieDatum) (hw : 1 ≤ ci.denominator) (hN : 1 ≤ ci.exponent) (hC : Δ.CompatibleDerivations σ D')
    (Dt : Fin Δ.rank → IntDerivation ci.AdjoinRadicalAway) (Dt' : Fin Δ.rank → IntDerivation (chartInputMap σ ci).AdjoinRadicalAway)
    (hE : ci.IsActionExtension Δ rfl Dt) (hE' : (chartInputMap σ ci).IsActionExtension (Δ.baseChange σ D') rfl Dt')

include hD hw hN hC hE hE'

theorem derivation_localizedChartMap_apply : ∀ i x, Dt' i (localizedChartMap σ ci x) = localizedChartMap σ ci (Dt i x) := by
  intro i
  have hz := eq_zero_of_leibniz_of_ι ci (localizedChartMap σ ci) (fun x => Dt' i (localizedChartMap σ ci x) - localizedChartMap σ ci (Dt i x))
    (fun x y => by simp only [_root_.map_add]; ring)
    (fun x y => by
      simp only [_root_.map_mul, Derivation.leibniz, smul_eq_mul, _root_.map_add]
      ring)
    (fun m => by
      have h1 : Dt i (ci.toAdjoinRadicalAway m) = ci.toAdjoinRadicalAway (Δ.derivation i m) := hE i m
      have h2 : Dt' i ((chartInputMap σ ci).toAdjoinRadicalAway (σ m)) = (chartInputMap σ ci).toAdjoinRadicalAway (D' i (σ m)) := hE' i (σ m)
      show Dt' i (localizedChartMap σ ci (ci.toAdjoinRadicalAway m)) - localizedChartMap σ ci (Dt i (ci.toAdjoinRadicalAway m)) = 0
      rw [localizedChartMap_ι, h1, h2, localizedChartMap_ι, hC i m, sub_self])
    (isUnit_natCast_of_isLieDatum Δ hD ((chartInputMap σ ci).toAdjoinRadicalAway.comp σ) _ (Nat.mul_ne_zero (by omega) (by omega)))
    (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)))
  intro x
  exact sub_eq_zero.mp (hz x)

theorem actionLocal_localizedChartMap (η : Fin Δ.rank → ci.AdjoinRadicalAway) (g : ci.AdjoinRadicalAway) :
    (chartInputMap σ ci).actionLocal Dt' (fun i => localizedChartMap σ ci (η i)) (localizedChartMap σ ci g) = localizedChartMap σ ci (ci.actionLocal Dt η g) := by
  unfold BlowupChartData.actionLocal
  rw [_root_.map_sum]
  exact Finset.sum_congr rfl (fun i _ => by rw [_root_.map_mul, derivation_localizedChartMap_apply Δ σ D' ci hD hw hN hC Dt Dt' hE hE'])

theorem bracketLocal_localizedChartMap (η ζ : Fin Δ.rank → ci.AdjoinRadicalAway) :
    (chartInputMap σ ci).bracketLocal (Δ.baseChange σ D') rfl Dt' (fun i => localizedChartMap σ ci (η i)) (fun i => localizedChartMap σ ci (ζ i)) =
      fun k => localizedChartMap σ ci (ci.bracketLocal Δ rfl Dt η ζ k) := by
  funext k
  unfold BlowupChartData.bracketLocal
  simp only [_root_.map_add, _root_.map_sub, _root_.map_sum, _root_.map_mul, localizedChartMap_ι]
  rw [actionLocal_localizedChartMap Δ σ D' ci hD hw hN hC Dt Dt' hE hE', actionLocal_localizedChartMap Δ σ D' ci hD hw hN hC Dt Dt' hE hE']
  try rfl

end data

theorem r1_chartInputMap (v : List ℚ) (h : ci.ChartHypotheses Δ rfl v) (hD' : (Δ.baseChange σ D').IsLieDatum)
    (hC : Δ.CompatibleDerivations σ D') (h3 : AnyUniverse.InvariantBaseChange.{u}) :
    (chartInputMap σ ci).chartIdeal (Δ.baseChange σ D') = (ci.chartIdeal Δ).map (chartRingMap σ ci) := by
  have h' := hyp_chartInputMap Δ σ D' ci v h hD' hC h3
  obtain ⟨-, hw, -, -, -, -, -, -, -, -, -, -, h13, -⟩ := h
  obtain ⟨-, hw', -, -, -, -, -, -, -, -, -, -, h13', -⟩ := h'
  have hwq : ((ci.denominator : ℕ) : ℚ) / ci.denominator = 1 := by
    have : (ci.denominator : ℚ) ≠ 0 := by exact_mod_cast (show ci.denominator ≠ 0 by omega)
    exact div_self this
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro m' ⟨f', hf', hm'⟩
    rw [radicalZpow_neg_natCast, chartInputMap_w] at hm'

    have key : ∀ f' ∈ Δ.ideal.map σ, ∀ hm : (chartInputMap σ ci).toAdjoinRadicalAway f' * (chartInputMap σ ci).radicalInv ^ ci.denominator ∈ (chartInputMap σ ci).chartRing,
        (⟨_, hm⟩ : (chartInputMap σ ci).chartRing) ∈ (ci.chartIdeal Δ).map (chartRingMap σ ci) := by
      intro f' hf'
      rw [Ideal.map, Ideal.span] at hf'
      induction hf' using Submodule.span_induction with
      | mem x hx =>
        intro hm
        obtain ⟨g, hg, rfl⟩ := hx
        have hJ : g ∈ ci.reesIdeal ((ci.denominator : ℕ) / ci.denominator) := by rw [hwq]; exact h13 g hg
        have hmem := ι_mul_radicalInv_pow_mem_of_mem_Jr ci hw ci.denominator g hJ
        have e : (⟨_, hm⟩ : (chartInputMap σ ci).chartRing) = chartRingMap σ ci ⟨_, hmem⟩ := by
          apply Subtype.ext
          rw [coe_chartRingMap]
          simp only [_root_.map_mul, _root_.map_pow, localizedChartMap_ι, localizedChartMap_radicalInv]
        rw [e]
        exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨g, hg, by rw [radicalZpow_neg_natCast]⟩)
      | zero =>
        intro hm
        have : (⟨_, hm⟩ : (chartInputMap σ ci).chartRing) = 0 := Subtype.ext (by simp)
        rw [this]
        exact Ideal.zero_mem _
      | add x y hx hy ihx ihy =>
        intro hm
        have hxm : x ∈ (chartInputMap σ ci).reesIdeal ((ci.denominator : ℕ) / ci.denominator) := by
          rw [hwq]; exact h13' x hx
        have hym : y ∈ (chartInputMap σ ci).reesIdeal ((ci.denominator : ℕ) / ci.denominator) := by
          rw [hwq]; exact h13' y hy
        have e : (⟨_, hm⟩ : (chartInputMap σ ci).chartRing) =
            ⟨_, ι_mul_radicalInv_pow_mem_of_mem_Jr (chartInputMap σ ci) hw' ci.denominator x hxm⟩ + ⟨_, ι_mul_radicalInv_pow_mem_of_mem_Jr (chartInputMap σ ci) hw' ci.denominator y hym⟩ :=
          Subtype.ext (by simp only [Subalgebra.coe_add, _root_.map_add, add_mul])
        rw [e]
        exact Ideal.add_mem _ (ihx _) (ihy _)
      | smul a x hx ihx =>
        intro hm
        have hxm : x ∈ (chartInputMap σ ci).reesIdeal ((ci.denominator : ℕ) / ci.denominator) := by
          rw [hwq]; exact h13' x hx
        have e : (⟨_, hm⟩ : (chartInputMap σ ci).chartRing) =
            ⟨(chartInputMap σ ci).toAdjoinRadicalAway a, Subalgebra.algebraMap_mem _ a⟩ * ⟨_, ι_mul_radicalInv_pow_mem_of_mem_Jr (chartInputMap σ ci) hw' ci.denominator x hxm⟩ :=
          Subtype.ext (by simp only [Subalgebra.coe_mul, smul_eq_mul, _root_.map_mul, mul_assoc])
        rw [e]
        exact Ideal.mul_mem_left _ _ (ihx _)
    have hm'' : (m' : (chartInputMap σ ci).AdjoinRadicalAway) ∈ (chartInputMap σ ci).chartRing := m'.2
    rw [hm'] at hm''
    have := key f' hf' hm''
    have e : m' = ⟨_, hm''⟩ := Subtype.ext hm'
    rw [e]
    exact this
  · refine Ideal.map_le_iff_le_comap.mpr ?_
    unfold BlowupChartData.chartIdeal
    refine Ideal.span_le.mpr ?_
    rintro m ⟨f, hf, hm⟩
    refine Ideal.subset_span ⟨σ f, Ideal.mem_map_of_mem σ hf, ?_⟩
    rw [coe_chartRingMap, hm, radicalZpow_neg_natCast, _root_.map_mul, _root_.map_pow, localizedChartMap_ι, localizedChartMap_radicalInv, radicalZpow_neg_natCast, chartInputMap_w]

theorem chartDatum_chartInputMap_eq_baseChange (v : List ℚ) (h : ci.ChartHypotheses Δ rfl v) (hD' : (Δ.baseChange σ D').IsLieDatum)
    (hC : Δ.CompatibleDerivations σ D') (h3 : AnyUniverse.InvariantBaseChange.{u})
    (Dt : Fin Δ.rank → IntDerivation ci.AdjoinRadicalAway) (Dt' : Fin Δ.rank → IntDerivation (chartInputMap σ ci).AdjoinRadicalAway)
    (hE : ci.IsActionExtension Δ rfl Dt) (hE' : (chartInputMap σ ci).IsActionExtension (Δ.baseChange σ D') rfl Dt')
    (D1 : DerivationDatum ci.chartRing) (D1' : DerivationDatum (chartInputMap σ ci).chartRing) (hD1 : ci.IsChartDatum Δ rfl Dt D1)
    (hD1' : (chartInputMap σ ci).IsChartDatum (Δ.baseChange σ D') rfl Dt' D1') :
    ∃ τ' : ci.chartRing →+* (chartInputMap σ ci).chartRing, (∀ m, (τ' m : (chartInputMap σ ci).AdjoinRadicalAway) = localizedChartMap σ ci m) ∧
      ∃ h1 : D1'.rank = D1.rank, (∀ i f, D1'.derivation (Fin.cast h1.symm i) (τ' f) = τ' (D1.derivation i f)) ∧
        (∀ i j l, D1'.structConst (Fin.cast h1.symm i) (Fin.cast h1.symm j) (Fin.cast h1.symm l)
          = τ' (D1.structConst i j l)) ∧ D1'.ideal = D1.ideal.map τ' := by
  have hH := h
  obtain ⟨hD, hw, hN, -, -, -, -, hU, -⟩ := hH
  obtain ⟨h0, hDD, hc1, hR⟩ := hD1
  obtain ⟨h0', hDD', hc1', hR'⟩ := hD1'
  have h1 : D1'.rank = D1.rank := h0'.trans h0.symm
  refine ⟨chartRingMap σ ci, coe_chartRingMap σ ci, h1, ?_, ?_, ?_⟩
  · intro i f
    apply Subtype.ext
    rw [hDD', coe_chartRingMap, coe_chartRingMap, hDD]
    have hcast : Fin.cast h0' (Fin.cast h1.symm i) = Fin.cast h0 i := Fin.ext rfl
    rw [hcast, chartBasis_chartInputMap σ ci, actionLocal_localizedChartMap Δ σ D' ci hD hw hN hC Dt Dt' hE hE']
  · intro i j l
    apply Subtype.ext
    rw [coe_chartRingMap]
    have e1 := hc1' (Fin.cast h1.symm i) (Fin.cast h1.symm j)
    have hci : Fin.cast h0' (Fin.cast h1.symm i) = Fin.cast h0 i := Fin.ext rfl
    have hcj : Fin.cast h0' (Fin.cast h1.symm j) = Fin.cast h0 j := Fin.ext rfl
    rw [hci, hcj, chartBasis_chartInputMap σ ci (Fin.cast h0 i), chartBasis_chartInputMap σ ci (Fin.cast h0 j),
      bracketLocal_localizedChartMap Δ σ D' ci hD hw hN hC Dt Dt' hE hE', hc1 i j] at e1
    set A : Fin (ci.numContacts + ci.complementRank) → (chartInputMap σ ci).AdjoinRadicalAway := fun q =>
      ((D1'.structConst (Fin.cast h1.symm i) (Fin.cast h1.symm j) (Fin.cast h0'.symm q) : (chartInputMap σ ci).chartRing) :
        (chartInputMap σ ci).AdjoinRadicalAway) - localizedChartMap σ ci (D1.structConst i j (Fin.cast h0.symm q) : ci.AdjoinRadicalAway) with hA
    have hsum : ∀ k, ∑ q, A q * (chartInputMap σ ci).chartBasis q k = 0 := by
      intro k
      have ek := congrFun e1 k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, _root_.map_sum, _root_.map_mul] at ek
      have s1 : ∑ l', ((D1'.structConst (Fin.cast h1.symm i) (Fin.cast h1.symm j) l' : (chartInputMap σ ci).chartRing) :
          (chartInputMap σ ci).AdjoinRadicalAway) * (chartInputMap σ ci).chartBasis (Fin.cast h0' l') k =
          ∑ q : Fin (ci.numContacts + ci.complementRank), ((D1'.structConst (Fin.cast h1.symm i) (Fin.cast h1.symm j) (Fin.cast h0'.symm q) :
            (chartInputMap σ ci).chartRing) : (chartInputMap σ ci).AdjoinRadicalAway) * (chartInputMap σ ci).chartBasis q k :=
        Fintype.sum_equiv (finCongr h0') _ _ (fun x => by simp [finCongr_apply])
      have s2 : ∑ l, localizedChartMap σ ci (D1.structConst i j l : ci.AdjoinRadicalAway) * localizedChartMap σ ci (ci.chartBasis (Fin.cast h0 l) k) =
          ∑ q : Fin (ci.numContacts + ci.complementRank), localizedChartMap σ ci (D1.structConst i j (Fin.cast h0.symm q) : ci.AdjoinRadicalAway) * (chartInputMap σ ci).chartBasis q k :=
        Fintype.sum_equiv (finCongr h0) _ _ (fun x => by simp [finCongr_apply, chartBasis_chartInputMap_apply σ ci])
      simp only [hA, sub_mul, Finset.sum_sub_distrib]
      rw [← s1, ← s2, sub_eq_zero]
      exact ek.symm
    have hco := ChartBasis.eq_zero_of_sum_scaled_baseChange_eq_zero ci hU ((chartInputMap σ ci).toAdjoinRadicalAway.comp σ) (fun m => (chartInputMap σ ci).radical ^ (chartInputMap σ ci).scaledWeight m)
      (fun m => (radical_isUnit _).pow _) (fun m => A (Fin.castAdd ci.complementRank m)) (fun t => A (Fin.natAdd ci.numContacts t))
      (fun k => by
        have := hsum k
        rw [Fin.sum_univ_add] at this
        refine Eq.trans ?_ this
        congr 1
        · refine Finset.sum_congr rfl (fun m _ => ?_)
          exact (congrArg (fun z => A (Fin.castAdd ci.complementRank m) * z) (chartBasis_castAdd (chartInputMap σ ci) m k)).symm
        · refine Finset.sum_congr rfl (fun t _ => ?_)
          exact (congrArg (fun z => A (Fin.natAdd ci.numContacts t) * z) (chartBasis_natAdd (chartInputMap σ ci) t k)).symm)
    have hq0 : ∀ q, A q = 0 := fun q =>
      Fin.addCases (motive := fun q => A q = 0) (fun m => hco.1 m) (fun t => hco.2 t) q
    have hq := hq0 (Fin.cast h0 l)
    simp only [hA] at hq
    exact sub_eq_zero.mp hq
  · rw [hR', hR, r1_chartInputMap Δ σ D' ci v h hD' hC h3]

end Foliation.AllRanks.Resolution.ChartBaseChange

open Foliation.AllRanks.Resolution ChartBaseChange in

theorem Foliation.AllRanks.Resolution.chart_baseChange_of_baseChange_invariance (h3 : AnyUniverse.InvariantBaseChange.{u}) : AnyUniverse.BlowupChartBaseChange.{u} := by
  intro M M' _ _ Δ σ D' r hr ci v h hD' hC
  subst hr
  intro ci'
  refine ⟨ChartBaseChange.hyp_chartInputMap Δ σ D' ci v h hD' hC h3, ChartBaseChange.localizedChartMap σ ci, ChartBaseChange.localizedChartMap_ι σ ci, ChartBaseChange.localizedChartMap_radical σ ci, ChartBaseChange.localizedChartMap_mem_chartRing σ ci, ?_⟩
  intro Dt Dt' hE hE' D1 D1' hD1 hD1'
  exact ChartBaseChange.chartDatum_chartInputMap_eq_baseChange Δ σ D' ci v h hD' hC h3 Dt Dt' hE hE' D1 D1' hD1 hD1'
