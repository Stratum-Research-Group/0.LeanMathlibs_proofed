import Foliation.AllRanks.Global.Stages.ChartRingBaseChangeMap
import Foliation.AllRanks.Resolution.ChartBaseChangeDegrees

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

namespace Foliation.AllRanks.Global.Stages

open Resolution Stages Polynomial

section rows

variable {A : Type u} [CommRing A] {r : ℕ} (c : BlowupChartData A r)

def chartRows : Matrix (Fin (c.numContacts + c.complementRank)) (Fin r) A := fun j => Fin.addCases (motive := fun _ => Fin r → A) c.transversalField c.β j

theorem chartRows_castAdd (l : Fin c.numContacts) : chartRows c (Fin.castAdd c.complementRank l) = c.transversalField l := by
  unfold chartRows; rw [Fin.addCases_left]

theorem chartRows_natAdd (t : Fin c.complementRank) : chartRows c (Fin.natAdd c.numContacts t) = c.β t := by
  unfold chartRows; rw [Fin.addCases_right]

def chartRowScale (j : Fin (c.numContacts + c.complementRank)) : c.AdjoinRadicalAway := Fin.addCases (motive := fun _ => c.AdjoinRadicalAway) (fun l => c.radical ^ c.scaledWeight l) (fun _ => 1) j

def chartRowScaleInv (j : Fin (c.numContacts + c.complementRank)) : c.AdjoinRadicalAway :=
  Fin.addCases (motive := fun _ => c.AdjoinRadicalAway) (fun l => c.radicalInv ^ c.scaledWeight l) (fun _ => 1) j

def chartRowDegree (j : Fin (c.numContacts + c.complementRank)) : ℚ := Fin.addCases (motive := fun _ => ℚ) (fun l => 1 / c.invariant l) (fun _ => 0) j

theorem chartRowScale_mul_chartRowScaleInv (j : Fin (c.numContacts + c.complementRank)) : chartRowScale c j * chartRowScaleInv c j = 1 := by
  refine Fin.addCases (fun l => ?_) (fun t => ?_) j
  · unfold chartRowScale chartRowScaleInv
    rw [Fin.addCases_left, Fin.addCases_left, ← mul_pow, BlowupChartGenerators.radical_mul_radicalInv, one_pow]
  · unfold chartRowScale chartRowScaleInv
    rw [Fin.addCases_right, Fin.addCases_right, one_mul]

theorem chartRowScale_mem_chartRing (j : Fin (c.numContacts + c.complementRank)) : chartRowScale c j ∈ c.chartRing := by
  refine Fin.addCases (fun l => ?_) (fun t => ?_) j
  · unfold chartRowScale; rw [Fin.addCases_left]; exact Subalgebra.pow_mem _ (BlowupChartData.radical_mem_chartRing c) _
  · unfold chartRowScale; rw [Fin.addCases_right]; exact Subalgebra.one_mem _

theorem chartBasis_eq_chartRowScale_mul (j : Fin (c.numContacts + c.complementRank)) (i : Fin r) : c.chartBasis j i = chartRowScale c j * c.toAdjoinRadicalAway (chartRows c j i) := by
  refine Fin.addCases (fun l => ?_) (fun t => ?_) j
  · rw [BlowupChartGenerators.chartBasis_castAdd, chartRows_castAdd]
    unfold chartRowScale; rw [Fin.addCases_left]
  · rw [BlowupChartGenerators.chartBasis_natAdd, chartRows_natAdd]
    unfold chartRowScale; rw [Fin.addCases_right, one_mul]

theorem chartRows_span_of_chartHypotheses {Δ : DerivationDatum A} {hr : Δ.rank = r} {v : List ℚ} (h : c.ChartHypotheses Δ hr v) :
    ∀ η : Fin r → A, ∃ V : Fin (c.numContacts + c.complementRank) → A, η = ∑ j, V j • chartRows c j := by
  intro η
  obtain ⟨⟨a, b⟩, hab, -⟩ := h.2.2.2.2.2.2.2.1 η
  refine ⟨Fin.addCases (motive := fun _ => A) a b, ?_⟩
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, chartRows_castAdd, chartRows_natAdd]
  exact hab

end rows

theorem isUnit_det_of_rows_span {A : Type u} [CommRing A] {n r : ℕ} (hnr : n = r) (Q : Matrix (Fin n) (Fin r) A)
    (hspan : ∀ i : Fin r, ∃ V : Fin n → A, Pi.single i 1 = ∑ j, V j • Q j) :
    IsUnit (Q.submatrix id (Fin.cast hnr)).det := by
  subst hnr
  choose V hV using hspan
  have hQ : Q.submatrix id (Fin.cast rfl) = Q := by
    ext i j
    simp
  rw [hQ]
  apply Matrix.isUnit_det_of_left_inverse (B := Matrix.of fun i j => V i j)
  ext i k
  have := congrFun (hV i) k
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.of_apply]
  rw [Finset.sum_apply] at this
  simp only [Pi.smul_apply, smul_eq_mul] at this
  rw [← this]
  by_cases hik : i = k
  · subst hik; simp
  · simp [Pi.single_apply, Ne.symm hik, hik]

section transport

variable {M L : Type u} [CommRing M] [CommRing L] (lam : M →+* L) {r n : ℕ}
  (Dh : Fin r → IntDerivation M) (DL : Fin r → IntDerivation L) (gL : Matrix (Fin r) (Fin r) L)

def transportedRow (Q : Matrix (Fin n) (Fin r) M) (j : Fin n) : Fin r → L := fun k => ∑ m, lam (Q j m) * (gL⁻¹) m k

theorem transportedRow_act (hgL : IsUnit gL.det) (hact : ∀ i a, DL i (lam a) = ∑ j, gL i j * lam (Dh j a))
    (Q : Matrix (Fin n) (Fin r) M) (j : Fin n) (a : M) :
    ∑ k, transportedRow lam gL Q j k * DL k (lam a) = lam (∑ m, Q j m * Dh m a) := by
  simp only [transportedRow, hact]
  have hdi : IsUnit (gL⁻¹).det := Matrix.isUnit_nonsing_inv_det gL hgL
  have := vecMul_dotProduct_inv_mulVec (gL⁻¹) hdi (fun m => lam (Q j m)) (fun l => lam (Dh l a))
  rw [Matrix.nonsing_inv_nonsing_inv gL hgL] at this
  rw [this, _root_.map_sum]
  simp only [_root_.map_mul]

theorem transportedRows_span (hgL : IsUnit gL.det) (Q : Matrix (Fin n) (Fin r) M)
    (hspan : ∀ i : Fin r, ∃ V : Fin n → M, Pi.single i 1 = ∑ j, V j • Q j) :
    ∀ ζ : Fin r → L, ∃ c : Fin n → L, ζ = ∑ j, c j • transportedRow lam gL Q j := by
  classical
  choose V hV using hspan
  intro ζ
  let ζ' : Fin r → L := Matrix.vecMul ζ gL
  let Vl : Matrix (Fin r) (Fin n) L := fun i j => lam (V i j)
  let W : Matrix (Fin n) (Fin r) L := fun j k => lam (Q j k)
  have hVW : Vl * W = 1 := by
    ext i k
    have := congrFun (hV i) k
    rw [Finset.sum_apply] at this
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [Matrix.mul_apply, Matrix.one_apply]
    have e := congrArg lam this
    rw [_root_.map_sum] at e
    simp only [_root_.map_mul] at e
    simp only [Vl, W]
    rw [← e]
    by_cases hik : i = k
    · subst hik; simp
    · simp [Pi.single_apply, Ne.symm hik, hik]
  refine ⟨Matrix.vecMul ζ' Vl, ?_⟩
  have hsum : ∀ c : Fin n → L, (∑ j, c j • transportedRow lam gL Q j) = Matrix.vecMul (Matrix.vecMul c W) (gL⁻¹) := by
    intro c
    funext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, transportedRow, Matrix.vecMul, dotProduct, W]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun j _ => by ring))
  rw [hsum, Matrix.vecMul_vecMul ζ' Vl W, hVW, Matrix.vecMul_one]
  show ζ = Matrix.vecMul (Matrix.vecMul ζ gL) gL⁻¹
  rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv gL hgL, Matrix.vecMul_one]

end transport

section more

theorem transportedRow_coeff_of_dual {M L : Type u} [CommRing M] [CommRing L] (lam : M →+* L) {r n : ℕ}
    (Dh : Fin r → IntDerivation M) (DL : Fin r → IntDerivation L) (gL : Matrix (Fin r) (Fin r) L) (hgL : IsUnit gL.det)
    (hact : ∀ i a, DL i (lam a) = ∑ j, gL i j * lam (Dh j a))
    (Q : Matrix (Fin n) (Fin r) M) (x : M) (j0 : Fin n)
    (hdual : ∀ j, ∑ mm, Q j mm * Dh mm x = if j = j0 then 1 else 0) (c : Fin n → L) :
    ∑ k, (∑ j, c j • transportedRow lam gL Q j) k * DL k (lam x) = c j0 := by
  classical
  have e : ∀ k, (∑ j, c j • transportedRow lam gL Q j) k = ∑ j, c j * transportedRow lam gL Q j k := fun k => by
    rw [Finset.sum_apply]; rfl
  simp only [e, Finset.sum_mul]
  rw [Finset.sum_comm]
  have e2 : ∀ j, ∑ k, c j * transportedRow lam gL Q j k * DL k (lam x) = c j * lam (∑ mm, Q j mm * Dh mm x) := fun j => by
    rw [← transportedRow_act lam Dh DL gL hgL hact Q j x, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  simp only [e2, hdual]
  simp

theorem chartRows_hasDegree {A : Type u} [CommRing A] (Δ : DerivationDatum A) (c : BlowupChartData A Δ.rank) {v : List ℚ} (h : c.ChartHypotheses Δ rfl v)
    (j : Fin (c.numContacts + c.complementRank)) : Δ.HasDegree c.reesIdeal (chartRows c j) (chartRowDegree c j) := by
  have h6 := h.2.2.2.2.2.1
  have h7 := h.2.2.2.2.2.2.1
  have h14 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h15 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine Fin.addCases (fun l => ?_) (fun t => ?_) j
  · rw [chartRows_castAdd]
    unfold chartRowDegree
    rw [Fin.addCases_left]
    apply h14 l
    intro y hy
    obtain ⟨m, hm, rfl⟩ := ChartBaseChange.exists_lt_of_mem_reverse_take_ofFn c.contact l y hy
    have := h6 l m
    have hlm : l ≠ m := fun e => by subst e; exact lt_irrefl _ hm
    rw [if_neg hlm] at this
    exact this
  · rw [chartRows_natAdd]
    unfold chartRowDegree
    rw [Fin.addCases_right]
    apply h15
    intro y hy
    simp only [BlowupChartData.contactList, List.mem_reverse, List.mem_ofFn] at hy
    obtain ⟨m, rfl⟩ := hy
    exact h7 t m

theorem transportedRow_mul_eq_map {M L : Type u} [CommRing M] [CommRing L] (lam : M →+* L) {r n : ℕ}
    (gL : Matrix (Fin r) (Fin r) L) (hgL : IsUnit gL.det) (Q : Matrix (Fin n) (Fin r) M) (j : Fin n) (k : Fin r) :
    ∑ m, transportedRow lam gL Q j m * gL m k = lam (Q j k) := by
  have e1 : transportedRow lam gL Q j = Matrix.vecMul (fun m => lam (Q j m)) gL⁻¹ := by
    funext k'
    simp [transportedRow, Matrix.vecMul, dotProduct]
  have e2 : ∑ m, transportedRow lam gL Q j m * gL m k = Matrix.vecMul (transportedRow lam gL Q j) gL k := by
    simp [Matrix.vecMul, dotProduct]
  rw [e2, e1, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul gL hgL, Matrix.vecMul_one]

theorem transportedRows_coeff_identity {M L : Type u} [CommRing M] [CommRing L] (lam : M →+* L) {r n n' : ℕ}
    (gL : Matrix (Fin r) (Fin r) L) (hgL : IsUnit gL.det) (Q : Matrix (Fin n) (Fin r) M)
    (Q'' : Matrix (Fin n') (Fin r) L) (Qp : Fin n' → Fin n → L)
    (hQp : ∀ i, Q'' i = ∑ j, Qp i j • transportedRow lam gL Q j) (i : Fin n') (k : Fin r) :
    ∑ m, Q'' i m * gL m k = ∑ j, Qp i j * lam (Q j k) := by
  rw [hQp i]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← transportedRow_mul_eq_map lam gL hgL Q j k, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun m _ => by ring)

end more

section chOf2

variable {M L : Type u} [CommRing M] [CommRing L] {r : ℕ} (ci : BlowupChartData M r) (lam : M →+* L)
    (x'' : Fin ci.numContacts → L) (Y'' : Fin ci.numContacts → Fin r → L) (β'' : Fin ci.complementRank → Fin r → L) (SJ'' : List (L × ℕ))

theorem transported_derivations_eq_sum_on_image (Dh : Fin r → IntDerivation M) (DL : Fin r → IntDerivation L) (gL : Matrix (Fin r) (Fin r) L)
    (hact : ∀ i a, DL i (lam a) = ∑ j, gL i j * lam (Dh j a))
    (Dt : Fin r → IntDerivation ci.AdjoinRadicalAway) (hDt : ∀ i f, Dt i (ci.toAdjoinRadicalAway f) = ci.toAdjoinRadicalAway (Dh i f))
    (Dth : Fin r → IntDerivation (transportedChartData ci lam x'' Y'' β'' SJ'').AdjoinRadicalAway)
    (hDth : ∀ i f, Dth i ((transportedChartData ci lam x'' Y'' β'' SJ'').toAdjoinRadicalAway f) = (transportedChartData ci lam x'' Y'' β'' SJ'').toAdjoinRadicalAway (DL i f))
    (hwN : IsUnit ((ci.denominator * ci.exponent : ℕ) : (transportedChartData ci lam x'' Y'' β'' SJ'').AdjoinRadicalAway)) (hpos : 1 ≤ ci.denominator * ci.exponent) :
    ∀ i x, Dth i (transportedAdjoinRadicalMap ci lam x'' Y'' β'' SJ'' x) =
      ∑ k, (transportedChartData ci lam x'' Y'' β'' SJ'').toAdjoinRadicalAway (gL i k) * transportedAdjoinRadicalMap ci lam x'' Y'' β'' SJ'' (Dt k x) := by
  intro i
  have hz := BlowupChartGenerators.eq_zero_of_leibniz_of_ι ci (transportedAdjoinRadicalMap ci lam x'' Y'' β'' SJ'')
    (fun x => Dth i (transportedAdjoinRadicalMap ci lam x'' Y'' β'' SJ'' x) -
      ∑ k, (transportedChartData ci lam x'' Y'' β'' SJ'').toAdjoinRadicalAway (gL i k) * transportedAdjoinRadicalMap ci lam x'' Y'' β'' SJ'' (Dt k x))
    (fun x y => by
      simp only [_root_.map_add, Finset.sum_add_distrib, mul_add]
      ring)
    (fun x y => by
      have hs : ∑ k, (transportedChartData ci lam x'' Y'' β'' SJ'').toAdjoinRadicalAway (gL i k) * transportedAdjoinRadicalMap ci lam x'' Y'' β'' SJ'' (Dt k (x * y)) =
          transportedAdjoinRadicalMap ci lam x'' Y'' β'' SJ'' x *
              ∑ k, (transportedChartData ci lam x'' Y'' β'' SJ'').toAdjoinRadicalAway (gL i k) * transportedAdjoinRadicalMap ci lam x'' Y'' β'' SJ'' (Dt k y) +
            transportedAdjoinRadicalMap ci lam x'' Y'' β'' SJ'' y *
              ∑ k, (transportedChartData ci lam x'' Y'' β'' SJ'').toAdjoinRadicalAway (gL i k) * transportedAdjoinRadicalMap ci lam x'' Y'' β'' SJ'' (Dt k x) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        simp only [Derivation.leibniz, smul_eq_mul, _root_.map_add, _root_.map_mul]
        ring
      rw [hs]
      simp only [_root_.map_mul, Derivation.leibniz, smul_eq_mul]
      ring)
    (fun m => by
      rw [transportedAdjoinRadicalMap_algebraMap, hDth, hact]
      simp only [hDt, transportedAdjoinRadicalMap_algebraMap, _root_.map_sum, _root_.map_mul, sub_self])
    hwN hpos
  intro x
  exact sub_eq_zero.mp (hz x)

theorem transported_chartIdeal_eq_map (Δ : DerivationDatum M) (ΔL : DerivationDatum L) (hr : Δ.rank = r) (vc : List ℚ) (hci : ci.ChartHypotheses Δ hr vc)
    (hJ : ∀ e, (ci.reesIdeal e).map lam ≤ (transportedChartData ci lam x'' Y'' β'' SJ'').reesIdeal e) (hR : ΔL.ideal = Δ.ideal.map lam)
    (hRJ : ∀ f ∈ ΔL.ideal, f ∈ (transportedChartData ci lam x'' Y'' β'' SJ'').reesIdeal 1) :
    (transportedChartData ci lam x'' Y'' β'' SJ'').chartIdeal ΔL = (ci.chartIdeal Δ).map (transportedChartRingMap ci lam x'' Y'' β'' SJ'' hci.2.1 hJ) := by
  have hw : 1 ≤ ci.denominator := hci.2.1
  have hw1 : ((ci.denominator : ℕ) : ℚ) / (ci.denominator : ℚ) = 1 := div_self (by exact_mod_cast (show ci.denominator ≠ 0 by omega))
  have tr : ∀ f ∈ Δ.ideal.map lam, (transportedChartData ci lam x'' Y'' β'' SJ'').toAdjoinRadicalAway f * (transportedChartData ci lam x'' Y'' β'' SJ'').radicalInv ^ ci.denominator ∈
      (transportedChartData ci lam x'' Y'' β'' SJ'').chartRing := by
    intro f hf
    refine BlowupChartGenerators.ι_mul_radicalInv_pow_mem_of_mem_Jr (transportedChartData ci lam x'' Y'' β'' SJ'') hw ci.denominator f ?_
    rw [show (((ci.denominator : ℕ) : ℚ) / ((transportedChartData ci lam x'' Y'' β'' SJ'').denominator : ℚ)) = 1 from hw1]
    exact hRJ f (by rw [hR]; exact hf)
  have key : ∀ f ∈ Δ.ideal.map lam, ∀ hmem : (transportedChartData ci lam x'' Y'' β'' SJ'').toAdjoinRadicalAway f *
      (transportedChartData ci lam x'' Y'' β'' SJ'').radicalInv ^ ci.denominator ∈ (transportedChartData ci lam x'' Y'' β'' SJ'').chartRing,
      (⟨_, hmem⟩ : (transportedChartData ci lam x'' Y'' β'' SJ'').chartRing) ∈ (ci.chartIdeal Δ).map (transportedChartRingMap ci lam x'' Y'' β'' SJ'' hw hJ) := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f0, hf0, rfl⟩ := hx
      intro hmem
      have hm0 : ci.toAdjoinRadicalAway f0 * ci.radicalInv ^ ci.denominator ∈ ci.chartRing := by
        refine BlowupChartGenerators.ι_mul_radicalInv_pow_mem_of_mem_Jr ci hw ci.denominator f0 ?_
        rw [hw1]
        exact chartHypotheses_rel_mem_reesIdeal_one hci f0 hf0
      have hg : (⟨_, hm0⟩ : ci.chartRing) ∈ ci.chartIdeal Δ :=
        Ideal.subset_span ⟨f0, hf0, by rw [BlowupChartGenerators.radicalZpow_neg_natCast]⟩
      have e : (⟨_, hmem⟩ : (transportedChartData ci lam x'' Y'' β'' SJ'').chartRing) = transportedChartRingMap ci lam x'' Y'' β'' SJ'' hw hJ ⟨_, hm0⟩ := by
        apply Subtype.ext
        show _ = transportedAdjoinRadicalMap ci lam x'' Y'' β'' SJ'' (ci.toAdjoinRadicalAway f0 * ci.radicalInv ^ ci.denominator)
        rw [_root_.map_mul, _root_.map_pow, transportedAdjoinRadicalMap_algebraMap, transportedAdjoinRadicalMap_radicalInv]
      rw [e]
      exact Ideal.mem_map_of_mem _ hg
    | zero =>
      intro hmem
      have : (⟨_, hmem⟩ : (transportedChartData ci lam x'' Y'' β'' SJ'').chartRing) = 0 := Subtype.ext (by simp)
      rw [this]
      exact Ideal.zero_mem _
    | add x y hx' hy' hx hy =>
      intro hmem
      have e : (⟨_, hmem⟩ : (transportedChartData ci lam x'' Y'' β'' SJ'').chartRing) = ⟨_, tr x hx'⟩ + ⟨_, tr y hy'⟩ := by
        apply Subtype.ext
        show (transportedChartData ci lam x'' Y'' β'' SJ'').toAdjoinRadicalAway (x + y) * (transportedChartData ci lam x'' Y'' β'' SJ'').radicalInv ^ ci.denominator = (transportedChartData ci lam x'' Y'' β'' SJ'').toAdjoinRadicalAway x * (transportedChartData ci lam x'' Y'' β'' SJ'').radicalInv ^ ci.denominator + (transportedChartData ci lam x'' Y'' β'' SJ'').toAdjoinRadicalAway y * (transportedChartData ci lam x'' Y'' β'' SJ'').radicalInv ^ ci.denominator
        rw [_root_.map_add, add_mul]
      rw [e]
      exact Ideal.add_mem _ (hx (tr x hx')) (hy (tr y hy'))
    | smul c x hx' hx =>
      intro hmem
      have e : (⟨_, hmem⟩ : (transportedChartData ci lam x'' Y'' β'' SJ'').chartRing) =
          algebraMap L (transportedChartData ci lam x'' Y'' β'' SJ'').chartRing c * ⟨_, tr x hx'⟩ := by
        apply Subtype.ext
        show (transportedChartData ci lam x'' Y'' β'' SJ'').toAdjoinRadicalAway (c • x) * (transportedChartData ci lam x'' Y'' β'' SJ'').radicalInv ^ ci.denominator = algebraMap L (transportedChartData ci lam x'' Y'' β'' SJ'').AdjoinRadicalAway c * ((transportedChartData ci lam x'' Y'' β'' SJ'').toAdjoinRadicalAway x * (transportedChartData ci lam x'' Y'' β'' SJ'').radicalInv ^ ci.denominator)
        rw [smul_eq_mul, _root_.map_mul, mul_assoc]
        rfl
      rw [e]
      exact Ideal.mul_mem_left _ _ (hx (tr x hx'))
  apply le_antisymm
  · unfold BlowupChartData.chartIdeal
    rw [Ideal.span_le]
    rintro m ⟨f, hf, hm⟩
    rw [hR] at hf
    have e : m = ⟨_, tr f hf⟩ := by
      apply Subtype.ext
      rw [hm, BlowupChartGenerators.radicalZpow_neg_natCast]
    rw [e]
    exact key f hf (tr f hf)
  · rw [Ideal.map_le_iff_le_comap]
    unfold BlowupChartData.chartIdeal
    rw [Ideal.span_le]
    rintro m0 ⟨f0, hf0, hm0⟩
    apply Ideal.subset_span
    refine ⟨lam f0, by rw [hR]; exact Ideal.mem_map_of_mem lam hf0, ?_⟩
    show transportedAdjoinRadicalMap ci lam x'' Y'' β'' SJ'' (m0 : ci.AdjoinRadicalAway) = _
    rw [hm0, _root_.map_mul, transportedAdjoinRadicalMap_algebraMap, BlowupChartGenerators.radicalZpow_neg_natCast, BlowupChartGenerators.radicalZpow_neg_natCast, _root_.map_pow, transportedAdjoinRadicalMap_radicalInv]

end chOf2

end Foliation.AllRanks.Global.Stages

end
