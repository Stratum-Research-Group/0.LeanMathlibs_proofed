import Foliation.AllRanks.Global.Stages.ChartRingHomExt
import Foliation.AllRanks.Global.Stages.ChartRingPointExists

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Resolution Stages Polynomial

universe u

def GradedIdealsMapIntoPowers {M : Type*} [CommRing M] {T1 : Type*} [CommRing T1] {r : ℕ} (c : BlowupChartData M r)
    (φ : M →+* T1) (y0 : T1) : Prop :=
  ∀ n : ℕ, ∀ f ∈ c.reesIdeal ((n : ℚ) / c.denominator), φ f ∈ Ideal.span {y0 ^ n}

theorem gradedIdealsMapIntoPowers_of_chartMap {M : Type u} [CommRing M] {T1 : Type*} [CommRing T1] {r : ℕ} (c : BlowupChartData M r)
    (φ : M →+* T1) (y0 : T1) (hw : 1 ≤ c.denominator) (π1 : c.chartRing →+* T1)
    (h1 : ∀ f, π1 (algebraMap M c.chartRing f) = φ f) (h2 : π1 c.radicalInChart = y0) : GradedIdealsMapIntoPowers c φ y0 := by
  intro n f hf
  have hmem := Foliation.AllRanks.Resolution.BlowupChartGenerators.ι_mul_radicalInv_pow_mem_of_mem_Jr c hw n f hf
  have key := congrArg π1 (Foliation.AllRanks.Global.Stages.radicalInChart_pow_mul_eq_algebraMap c f n hmem)
  rw [_root_.map_mul, _root_.map_pow, h1, h2] at key
  exact Ideal.mem_span_singleton'.mpr ⟨π1 ⟨_, hmem⟩, by rw [mul_comm]; exact key⟩

theorem gradedIdealsMapIntoPowers_comp {M M2 : Type u} [CommRing M] [CommRing M2] {T1 : Type*} [CommRing T1] {r : ℕ}
    (c : BlowupChartData M r) (φ : M →+* T1) (y0 : T1) (σ : M →+* M2) (φ2 : M2 →+* T1)
    (hφ : φ2.comp σ = φ) (hd : GradedIdealsMapIntoPowers c φ y0) : GradedIdealsMapIntoPowers (blowupChartDataMap σ c) φ2 y0 := by
  intro n f hf
  have hf' : f ∈ (c.reesIdeal ((n : ℚ) / c.denominator)).map σ := by
    rw [← blowupChartDataMap_reesIdeal]; exact hf
  have hle : (c.reesIdeal ((n : ℚ) / c.denominator)).map σ ≤ (Ideal.span {y0 ^ n}).comap φ2 := by
    rw [Ideal.map_le_iff_le_comap]
    intro g hg
    rw [Ideal.mem_comap, Ideal.mem_comap, ← RingHom.comp_apply, hφ]
    exact hd n g hg
  exact hle hf'

theorem gradedIdealsMapIntoPowers_congr {M : Type*} [CommRing M] {T1 : Type*} [CommRing T1] {r r2 : ℕ}
    (c : BlowupChartData M r) (c2 : BlowupChartData M r2) (φ : M →+* T1) (y0 z : T1)
    (hw : c2.denominator = c.denominator) (hJ : ∀ e, c2.reesIdeal e = c.reesIdeal e) (hz : IsUnit z) (hd : GradedIdealsMapIntoPowers c φ y0) :
    GradedIdealsMapIntoPowers c2 φ (z * y0) := by
  intro n f hf
  rw [hJ, hw] at hf
  rw [mul_pow, Ideal.span_singleton_mul_left_unit (hz.pow n)]
  exact hd n f hf

theorem gradedIdealsMapIntoPowers_restriction {M M' : Type*} [CommRing M] [CommRing M'] {T1 : Type*} [CommRing T1] {r r' : ℕ}
    (c : BlowupChartData M r) (c' : BlowupChartData M' r') (φ : M →+* T1) (y0 : T1) (π : M →+* M')
    (φ' : M' →+* T1) (hφ : φ'.comp π = φ) (hw : c'.denominator = c.denominator) (hJ : ∀ e, c'.reesIdeal e = (c.reesIdeal e).map π)
    (hd : GradedIdealsMapIntoPowers c φ y0) : GradedIdealsMapIntoPowers c' φ' y0 := by
  intro n f hf
  rw [hJ, hw] at hf
  have hle : (c.reesIdeal ((n : ℚ) / c.denominator)).map π ≤ (Ideal.span {y0 ^ n}).comap φ' := by
    rw [Ideal.map_le_iff_le_comap]
    intro g hg
    rw [Ideal.mem_comap, Ideal.mem_comap, ← RingHom.comp_apply, hφ]
    exact hd n g hg
  exact hle hf

theorem map_mem_span_pow_of_gradedIdealsMapIntoPowers {M : Type*} [CommRing M] {T1 : Type*} [CommRing T1] {r : ℕ} (c : BlowupChartData M r)
    (φ : M →+* T1) (y0 : T1) (hd : GradedIdealsMapIntoPowers c φ y0) : ∀ q ∈ c.idealGens, φ q.1 ∈ Ideal.span {y0 ^ q.2} := by
  intro q hq
  apply hd q.2 q.1
  unfold BlowupChartData.reesIdeal reesOfGens
  apply Ideal.subset_span
  refine ⟨[(q.1, (q.2 : ℚ) / c.denominator)], ?_, ?_, ?_⟩
  · intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact ⟨q.1, q.2, hq, rfl⟩
  · simp
  · simp

theorem exists_chartMap_of_gradedIdealsMapIntoPowers {M : Type*} [CommRing M] {T1 : Type*} [CommRing T1] [IsDomain T1] {r : ℕ}
    (c : BlowupChartData M r) (φ : M →+* T1) (y0 : T1) (hy0 : y0 ≠ 0) (hF : y0 ^ (c.denominator * c.exponent) = φ c.radicand)
    (hdiv : ∀ q ∈ c.idealGens, φ q.1 ∈ Ideal.span {y0 ^ q.2}) :
    ∃ π1 : c.chartRing →+* T1, (∀ f, π1 (algebraMap M c.chartRing f) = φ f) ∧ π1 c.radicalInChart = y0 := by
  classical
  have hinj : Function.Injective (algebraMap T1 (FractionRing T1)) :=
    IsFractionRing.injective T1 (FractionRing T1)
  have hev : c.radicalPolynomial.eval₂ φ y0 = 0 := by
    unfold BlowupChartData.radicalPolynomial
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, hF, sub_self]
  let ψs : c.AdjoinRadical →+* T1 := AdjoinRoot.lift φ y0 hev
  have hψs_root : ψs (AdjoinRoot.root c.radicalPolynomial) = y0 := AdjoinRoot.lift_root hev
  have hψs_of : ∀ f, ψs (AdjoinRoot.of c.radicalPolynomial f) = φ f := fun f => AdjoinRoot.lift_of hev
  have hyK : IsUnit (((algebraMap T1 (FractionRing T1)).comp ψs) (AdjoinRoot.root c.radicalPolynomial)) := by
    rw [RingHom.comp_apply, hψs_root]
    exact isUnit_iff_ne_zero.mpr ((_root_.map_ne_zero_iff _ hinj).mpr hy0)
  let ψL : c.AdjoinRadicalAway →+* FractionRing T1 := IsLocalization.Away.lift (AdjoinRoot.root c.radicalPolynomial) hyK
  have hψL : ∀ x : c.AdjoinRadical, ψL (algebraMap c.AdjoinRadical c.AdjoinRadicalAway x) = algebraMap T1 (FractionRing T1) (ψs x) :=
    fun x => IsLocalization.lift_eq _ _
  have hψι : ∀ f, ψL (c.toAdjoinRadicalAway f) = algebraMap T1 (FractionRing T1) (φ f) := by
    intro f
    show ψL (algebraMap M c.AdjoinRadicalAway f) = _
    rw [IsScalarTower.algebraMap_apply M c.AdjoinRadical c.AdjoinRadicalAway, hψL, AdjoinRoot.algebraMap_eq, hψs_of]
  have hψs : ψL c.radical = algebraMap T1 (FractionRing T1) y0 := by
    show ψL (algebraMap c.AdjoinRadical c.AdjoinRadicalAway _) = _
    rw [hψL, hψs_root]
  have hspow : ∀ n : ℕ, ψL (c.radicalZpow (-(n : ℤ))) * (algebraMap T1 (FractionRing T1) y0) ^ n = 1 := by
    intro n
    rw [← hψs, ← _root_.map_pow, ← _root_.map_mul, Foliation.AllRanks.Global.Stages.radicalZpow_neg_mul_radical_pow', _root_.map_one]
  have key : ∀ x ∈ c.chartRing, ψL x ∈ (algebraMap T1 (FractionRing T1)).range := by
    intro x hx
    have hx' : x ∈ Algebra.adjoin M ({c.radical} ∪ {y | ∃ q ∈ c.idealGens, y = c.toAdjoinRadicalAway q.1 * c.radicalZpow (-(q.2 : ℤ))}) := hx
    clear hx
    induction hx' using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨q, hq, rfl⟩
      · rw [Set.mem_singleton_iff.mp hx, hψs]
        exact ⟨y0, rfl⟩
      · obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp (hdiv q hq)
        set Y := algebraMap T1 (FractionRing T1) y0 with hY
        have hY0 : Y ^ q.2 ≠ 0 := pow_ne_zero _ ((_root_.map_ne_zero_iff _ hinj).mpr hy0)
        refine ⟨t, ?_⟩
        apply mul_right_cancel₀ hY0
        rw [_root_.map_mul, mul_assoc, hspow, mul_one, hψι, ← ht, _root_.map_mul, hY, _root_.map_pow]
    | algebraMap r => exact ⟨φ r, (hψι r).symm⟩
    | add x x' _ _ hx hx' =>
      rw [_root_.map_add]
      exact Subring.add_mem _ hx hx'
    | mul x x' _ _ hx hx' =>
      rw [_root_.map_mul]
      exact Subring.mul_mem _ hx hx'
  let f1 : c.chartRing →+* FractionRing T1 := ψL.comp c.chartRing.val.toRingHom
  have hf1 : ∀ m, f1 m ∈ (algebraMap T1 (FractionRing T1)).range := fun m => key m m.2
  let e : T1 ≃+* (algebraMap T1 (FractionRing T1)).range :=
    RingEquiv.ofBijective (algebraMap T1 (FractionRing T1)).rangeRestrict
      ⟨fun a b hab => hinj (congrArg Subtype.val hab),
        (algebraMap T1 (FractionRing T1)).rangeRestrict_surjective⟩
  let π1 : c.chartRing →+* T1 := e.symm.toRingHom.comp (f1.codRestrict _ hf1)
  have hπ1 : ∀ m, algebraMap T1 (FractionRing T1) (π1 m) = ψL (m : c.AdjoinRadicalAway) := by
    intro m
    have h := e.apply_symm_apply (f1.codRestrict _ hf1 m)
    exact congrArg Subtype.val h
  refine ⟨π1, fun f => hinj ?_, hinj ?_⟩
  · rw [hπ1]
    exact hψι f
  · rw [hπ1]
    exact hψs

end Foliation.AllRanks.Global.Stages
