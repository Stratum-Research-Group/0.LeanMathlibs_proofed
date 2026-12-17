import LargeCharacteristic.LimitLemma.Setting

noncomputable section

namespace LargeCharacteristic

namespace LimitLemma

open MvPowerSeries
open scoped ENNReal NNReal

universe u

def tailEmb (R : Type*) [CommSemiring R] (m : ℕ) :
    MvPowerSeries (Fin m) R →ₐ[R] MvPowerSeries (Fin (m + 1)) R :=
  MvPowerSeries.rename Fin.succ

def tailGauge {m : ℕ} (g : Gauge (m + 1)) : Gauge m where
  c := Fin.tail g.c
  strictAnti := fun _ _ h => g.strictAnti (Fin.succ_lt_succ_iff.2 h)
  pos := fun _ => g.pos _
  linearIndependent := g.linearIndependent.comp Fin.succ (Fin.succ_injective _)

def LimitConclusion {p m : ℕ} (g : Gauge (m + 1)) (S : Setting.{u} p (m + 1)) : Prop :=
  ∃ V : Centre (Fin (m + 1)) S.k, S.Dominates V ∧ (∀ i, V.w i ≤ S.maxWeight) ∧
    g.psi V.w ≤ g.psi S.centre.w - gaugeKappa (m + 1) * g.c (Fin.last m) * S.defect V.Y

def OutputBound {m : ℕ} {k : Type*} [Field k] (g : Gauge (m + 1)) (w : Fin (m + 1) → ℝ)
    (V : Centre (Fin (m + 1)) k) (lb : Fin (m + 1) → ℝ) : Prop :=
  (∀ i, V.w i ≤ ⨆ j, w j) ∧
    g.psi V.w ≤ g.psi w - gaugeKappa (m + 1) * g.c (Fin.last m) * (∑ i, w i - ∑ i, lb i)

namespace Setting

variable {p n : ℕ}

structure BaseChangeData (S₀ S : Setting.{u} p n) where

  j : S₀.k →+* S.k

  φ : S.Ser ≃ₐ[S.k] S.Ser

  perm : Fin n ≃ Fin n
  isPSeparable : IsPSeparable p j
  weights_eq : S.centre.w = S₀.centre.w ∘ perm
  Fbar_eq : ∀ a, S.Fbar a = Ideal.map φ (Ideal.map (MvPowerSeries.map j) (S₀.Fbar a))

def BaseChange (S₀ S : Setting.{u} p n) : Prop :=
  Nonempty (BaseChangeData S₀ S)

@[reducible] def tailSetting (S : Setting.{u} p (n + 2)) (a : Fin (n + 1) → MvPowerSeries (Fin (n + 1)) S.K')
    (ha : IsParameters a) : Setting.{u} p (n + 1) where
  k := S.k
  K' := S.K'
  xi := fun i => S.xi i.succ
  xi_isIntegral := fun i => S.xi_isIntegral i.succ
  xi_nonunit := fun i => S.xi_nonunit i.succ
  centre := ⟨a, fun i => S.centre.w i.succ, ha, fun i => S.centre.nonneg i.succ⟩

end Setting

private theorem tailEmb_linearPart {k : Type*} [Field k] {m : ℕ}
    (g : MvPowerSeries (Fin m) k) :
    linearPart (tailEmb k m g) = Fin.cons 0 (linearPart g) := by
  funext t
  refine Fin.cases ?_ (fun j => ?_) t
  · simp only [linearPart, Fin.cons_zero, tailEmb]
    refine coeff_rename_eq_zero _ _ ?_
    rintro ⟨x, hx⟩
    have h := congrArg (fun f : Fin (m + 1) →₀ ℕ => f 0) hx
    simp only [Finsupp.single_eq_same] at h
    rw [Finsupp.mapDomain_of_notMem_range] at h
    · exact zero_ne_one h
    · rintro ⟨i, hi⟩
      exact Fin.succ_ne_zero i hi
  · simp only [linearPart, Fin.cons_succ, tailEmb]
    have : (Finsupp.single j.succ 1 : Fin (m + 1) →₀ ℕ) =
        Finsupp.embDomain (Fin.succEmb m) (Finsupp.single j 1) := by
      rw [Finsupp.embDomain_single]
      rfl
    rw [this]
    exact coeff_embDomain_rename (Fin.succEmb m) g _

theorem isParameters_cons_sub {k : Type*} [Field k] {m : ℕ}
    {Xp : Fin (m + 1) → MvPowerSeries (Fin (m + 1)) k} (hX : IsParameters Xp)
    {c : MvPowerSeries (Fin (m + 1)) k} (hc : constantCoeff c = 0) :
    IsParameters (Fin.cons (X 0 - tailEmb k (m + 1) c) (fun i => tailEmb k (m + 1) (Xp i)) :
      Fin (m + 2) → MvPowerSeries (Fin (m + 2)) k) := by
  classical
  refine ⟨fun s => ?_, ?_⟩
  · refine Fin.cases ?_ (fun j => ?_) s
    · rw [Fin.cons_zero, mem_seriesMaximalIdeal]
      simp [tailEmb, hc]
    · rw [Fin.cons_succ, mem_seriesMaximalIdeal]
      have := mem_seriesMaximalIdeal.1 (hX.mem_maximalIdeal j)
      simpa [tailEmb] using this
  · have hfun : (fun s => linearPart ((Fin.cons (X 0 - tailEmb k (m + 1) c)
        (fun i => tailEmb k (m + 1) (Xp i)) : Fin (m + 2) → MvPowerSeries (Fin (m + 2)) k) s)) =
        Fin.cons (linearPart (X 0 - tailEmb k (m + 1) c))
          (fun i => (Fin.cons 0 (linearPart (Xp i)) : Fin (m + 2) → k)) := by
      funext s
      refine Fin.cases ?_ (fun j => ?_) s
      · simp only [Fin.cons_zero]
      · simp only [Fin.cons_succ, tailEmb_linearPart]
    rw [hfun, linearIndependent_finCons]
    have htail : LinearIndependent k
        (fun i => (Fin.cons 0 (linearPart (Xp i)) : Fin (m + 2) → k)) := by
      refine LinearIndependent.of_comp (LinearMap.funLeft k k Fin.succ) ?_
      convert hX.linearIndependent using 1
      funext i j
      simp [LinearMap.funLeft_apply]
    refine ⟨htail, fun hmem => ?_⟩
    have hzero : ∀ v ∈ Submodule.span k (Set.range
        (fun i => (Fin.cons 0 (linearPart (Xp i)) : Fin (m + 2) → k))), v 0 = 0 := by
      intro v hv
      have := Submodule.span_le (p := LinearMap.ker (LinearMap.proj (R := k)
        (φ := fun _ : Fin (m + 2) => k) 0)) |>.2 (by
          rintro _ ⟨i, rfl⟩
          simp) hv
      simpa using this
    have h0 := hzero _ hmem
    have : linearPart (X 0 - tailEmb k (m + 1) c : MvPowerSeries (Fin (m + 2)) k) 0 = 1 := by
      have h1 : linearPart (X 0 - tailEmb k (m + 1) c : MvPowerSeries (Fin (m + 2)) k) =
          linearPart (X 0 : MvPowerSeries (Fin (m + 2)) k) - linearPart (tailEmb k (m + 1) c) :=
        map_sub (linearPartMap (Fin (m + 2)) k) _ _
      rw [h1, tailEmb_linearPart, linearPart_X]
      simp
    rw [this] at h0
    exact one_ne_zero h0

theorem cons_nonneg {m : ℕ} {r : ℝ} {v : Fin m → ℝ} (hr : 0 ≤ r) (hv : ∀ i, 0 ≤ v i) :
    ∀ i, 0 ≤ (Fin.cons r v : Fin (m + 1) → ℝ) i := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using hr
  · simpa using hv j

namespace Setting

variable {p n : ℕ}

abbrev embA (S : Setting.{u} p (n + 2)) : MvPowerSeries (Fin (n + 1)) S.k →ₐ[S.k] S.Ser :=
  tailEmb S.k (n + 1)

end Setting

structure ProjectedData {p n : ℕ} (g : Gauge (n + 2)) (S : Setting.{u} p (n + 2)) where
  w_zero : S.centre.w 0 = S.maxWeight

  ctilde : MvPowerSeries (Fin (n + 1)) S.K'
  constantCoeff_ctilde : constantCoeff ctilde = S.xi 0

  a : Fin (n + 1) → MvPowerSeries (Fin (n + 1)) S.K'
  a_isParameters : IsParameters a
  centre_equiv : ∃ C' : Centre (Fin (n + 2)) S.K',
    C'.Y = Fin.cons (C (S.xi 0) + X 0 - tailEmb S.K' (n + 1) ctilde)
      (fun i => tailEmb S.K' (n + 1) (a i)) ∧ C'.w = S.centre.w ∧ S.centre.Equiv C'

  be1 : ℝ
  be1_nonneg : 0 ≤ be1
  be1_le : be1 ≤ S.maxWeight

  cu : MvPowerSeries (Fin (n + 1)) S.k
  constantCoeff_cu : constantCoeff cu = 0
  ubar_x_sub_cu : S.ubar (X 0 - S.embA cu) = ENNReal.ofReal be1
  ubar_le_be1 : ∀ y : S.Ser, y ∈ seriesMaximalIdeal (Fin (n + 2)) S.k →
    y ∉ seriesMaximalIdeal (Fin (n + 2)) S.k ^ 2 → S.ubar y ≤ ENNReal.ofReal be1

  Xp : Fin (n + 1) → MvPowerSeries (Fin (n + 1)) S.k
  Xp_isParameters : IsParameters Xp

  b : Fin (n + 1) → ℝ
  b_pos : ∀ i, 0 < b i
  b_le : ∀ i, b i ≤ S.maxWeight
  dominates_tail : (S.tailSetting a a_isParameters).Dominates
    ⟨Xp, b, Xp_isParameters, fun i => (b_pos i).le⟩
  defect_nonneg : 0 ≤ (S.tailSetting a a_isParameters).defect Xp
  psi_le : (tailGauge g).psi b ≤ (tailGauge g).psi (fun i : Fin (n + 1) => S.centre.w i.succ) -
    gaugeKappa (n + 1) * g.c (Fin.last (n + 1)) * (S.tailSetting a a_isParameters).defect Xp
  be_le_b : ∀ i, ((S.tailSetting a a_isParameters).ubar (Xp i)).toReal ≤ b i
  b_le_be : ∀ i, b i ≤ ((S.tailSetting a a_isParameters).ubar (Xp i)).toReal +
    2 * (S.tailSetting a a_isParameters).defect Xp
  be_le_be1 : ∀ i, ((S.tailSetting a a_isParameters).ubar (Xp i)).toReal ≤ be1

namespace ProjectedData

variable {p n : ℕ} {g : Gauge (n + 2)} {S : Setting.{u} p (n + 2)} (P : ProjectedData g S)

abbrev tail : Setting.{u} p (n + 1) :=
  S.tailSetting P.a P.a_isParameters

def be (i : Fin (n + 1)) : ℝ :=
  (P.tail.ubar (P.Xp i)).toReal

def eta : ℝ :=
  S.maxWeight - P.be1

def deltaLow : ℝ :=
  P.tail.defect P.Xp

def splitCentre (c : MvPowerSeries (Fin (n + 1)) S.k) (hc : constantCoeff c = 0)
    (ω : Fin (n + 2) → ℝ) (hω : ∀ i, 0 ≤ ω i) : Centre (Fin (n + 2)) S.k :=
  ⟨Fin.cons (X 0 - S.embA c) (fun i => S.embA (P.Xp i)), ω,
    isParameters_cons_sub P.Xp_isParameters hc, hω⟩

include P in
theorem maxWeight_nonneg : 0 ≤ S.maxWeight :=
  P.w_zero ▸ S.centre.nonneg 0

def centreV (Z : ℝ≥0) (c : MvPowerSeries (Fin (n + 1)) S.k) (hc : constantCoeff c = 0) :
    Centre (Fin (n + 2)) S.k :=
  P.splitCentre c hc (Fin.cons S.maxWeight fun i => P.b i + Z)
    (cons_nonneg P.maxWeight_nonneg fun i => add_nonneg (P.b_pos i).le Z.2)

def centreVCap (Z : ℝ≥0) (c : MvPowerSeries (Fin (n + 1)) S.k) (hc : constantCoeff c = 0) :
    Centre (Fin (n + 2)) S.k :=
  P.splitCentre c hc (Fin.cons S.maxWeight fun i => min (P.b i + Z) S.maxWeight)
    (cons_nonneg P.maxWeight_nonneg fun i =>
      le_min (add_nonneg (P.b_pos i).le Z.2) P.maxWeight_nonneg)

def vZ (Z : ℝ≥0) : Centre (Fin (n + 1)) S.k :=
  ⟨P.Xp, fun i => P.b i + Z, P.Xp_isParameters, fun i => add_nonneg (P.b_pos i).le Z.2⟩

def Z0 : ℝ≥0 :=
  sInf {Z : ℝ≥0 | ∃ (c : MvPowerSeries (Fin (n + 1)) S.k) (hc : constantCoeff c = 0),
    S.Dominates (P.centreV Z c hc)}

end ProjectedData

namespace ProjectedData

variable {p n : ℕ} {g : Gauge (n + 2)} {S : Setting.{u} p (n + 2)}

def constM (_P : ProjectedData g S) : ℝ :=
  gaugeM (n + 2) (g.c 1 / g.c (Fin.last (n + 1)))

def bExt (P : ProjectedData g S) : Fin (n + 2) → ℝ :=
  Fin.cons S.maxWeight P.b

def IsLow (P : ProjectedData g S) (Z1 : ℝ) (l : Fin (n + 2)) : Prop :=
  Z1 / gaugeL < |P.bExt l - S.maxWeight|

open Classical in

def om1 (P : ProjectedData g S) (Z1 Xs : ℝ) (l : Fin (n + 2)) : ℝ :=
  if P.IsLow Z1 l then Z1 + sSup {t | ∃ i, |P.bExt i - P.bExt l| ≤ Z1 / gaugeL ∧ P.bExt i = t}
  else S.maxWeight - Xs

structure ScaleData (P : ProjectedData g S) where

  Z1 : ℝ

  Xs : ℝ
  Z1_ge : gaugeL * max P.eta P.deltaLow ≤ Z1
  Z1_le : Z1 ≤ gaugeLn (n + 2) * max P.eta P.deltaLow
  Xs_ge : Z1 / (2 * P.constM) ≤ Xs
  Xs_le : Xs ≤ Z1 / P.constM
  gap : ∀ i l, |P.bExt i - P.bExt l| ≤ Z1 / gaugeL ∨ 2 * Z1 < |P.bExt i - P.bExt l|
  not_mem_span : S.maxWeight - Xs ∉
    Submodule.span ℚ ((fun l => P.om1 Z1 Xs l) '' {l | P.IsLow Z1 l})
  Xs_le_delta : Xs ≤ gaugeDelta * S.maxWeight
  om1_low_lt : ∀ l, P.IsLow Z1 l → P.om1 Z1 Xs l < S.maxWeight - Xs
  om1_le : ∀ i : Fin (n + 1), P.om1 Z1 Xs i.succ ≤ P.b i + 2 * Z1
  om1_nonneg : ∀ l, 0 ≤ P.om1 Z1 Xs l

structure ScalePair (P : ProjectedData g S) (sc : P.ScaleData) where

  Za : ℝ≥0

  c0 : MvPowerSeries (Fin (n + 1)) S.k
  constantCoeff_c0 : constantCoeff c0 = 0
  dominates : S.Dominates (P.centreV Za c0 constantCoeff_c0)
  Za_le : (Za : ℝ) ≤ sc.Z1 / 50

namespace ScalePair

variable {P : ProjectedData g S} {sc : P.ScaleData} (pr : P.ScalePair sc)

def V0 : Centre (Fin (n + 2)) S.k :=
  P.centreVCap pr.Za pr.c0 pr.constantCoeff_c0

def V1 : Centre (Fin (n + 2)) S.k :=
  P.splitCentre pr.c0 pr.constantCoeff_c0 (P.om1 sc.Z1 sc.Xs) sc.om1_nonneg

def ConditionBPrime : Prop :=
  ∃ (Q : S.Ser) (j : ℕ) (ga : Fin (n + 1) →₀ ℕ) (ord : MonomialOrder.{0, 0} (Fin (n + 2)))
    (φ : S.Ser ≃ₐ[S.k] S.Ser),
    (∀ i, φ (pr.V1.Y i) = X i) ∧ 1 ≤ j ∧ (∀ i, ga i ≠ 0 → P.IsLow sc.Z1 i.succ) ∧
    (ga.degree : ℝ) < 2 * j / P.constM ∧
    coeff (Finsupp.cons j ga) (φ Q) ≠ 0 ∧
    pr.V1.value Q = ENNReal.ofReal (exponentWeight (P.om1 sc.Z1 sc.Xs) (Finsupp.cons j ga)) ∧
    (∀ e, coeff e (φ Q) ≠ 0 →
      exponentWeight (P.om1 sc.Z1 sc.Xs) e =
        exponentWeight (P.om1 sc.Z1 sc.Xs) (Finsupp.cons j ga) →
      ord.toSyn e ≤ ord.toSyn (Finsupp.cons j ga)) ∧
    ENNReal.ofReal (j * (S.maxWeight - sc.Xs) + ∑ i, (ga i : ℝ) * P.b i +
      sc.Z1 * ga.degree) < S.ubar Q

end ScalePair

end ProjectedData

end LimitLemma

end LargeCharacteristic

end
