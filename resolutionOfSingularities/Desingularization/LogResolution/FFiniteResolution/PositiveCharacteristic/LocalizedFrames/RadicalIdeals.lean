import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.BallSupIntegralClosure
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsLambdaRadius
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

noncomputable section
section
variable {K : Type u} [Field K] [Algebra k K]

def rangeSum (t : ℕ → IdealSheaf k K) : ℕ → IdealSheaf k K
  | 0 => t 0
  | n + 1 => addIdeal (rangeSum t n) (t (n + 1))

def sumTerm (D : ℕ → IdealSheaf k K) (e : ℕ → ℕ) (s g₁ g₂ : IdealSheaf k K) (ν n : ℕ) : IdealSheaf k K :=
  mulIdeal (mulIdeal (D n) (powIdeal s (e n))) (mulIdeal (powIdeal g₁ n) (powIdeal g₂ (ν - n)))

def denomTerm (D : ℕ → IdealSheaf k K) (e : ℕ → ℕ) (s g₂ c : IdealSheaf k K) (ν M n : ℕ) : IdealSheaf k K :=
  mulIdeal (powIdeal (mulIdeal (mulIdeal (D n) (powIdeal s (e n))) (powIdeal g₂ ν)) (M / n)) (powIdeal c (M - M / n))
end

structure RadicalHypotheses (A : LocalizedFrame k) (s W' g₁ g₂ : IdealSheaf k A.K) (ν : ℕ) (D : ℕ → IdealSheaf k A.K) (d : ℕ → ℕ) : Prop where
  hs : A.IsStable s
  hW : A.IsStable W'
  h1 : A.IsStable g₁
  h2 : A.IsStable g₂
  hD : ∀ n, A.IsStable (D n)
  hDn : ∀ n, ∀ w ∈ A.F.tube A.space, IsLogRegularAtCenter A.F s w → A.idealNorm (D n) w = A.idealNorm s w ^ d n * maxDerivNorm A.F s W' n w
  hν : ∀ w ∈ A.F.tube A.space, IsLogRegularAtCenter A.F s w → maxDerivNorm A.F s W' ν w = ballSup A.F s W' 1 w

def partialDegreeSum (d : ℕ → ℕ) (ν : ℕ) : ℕ := ∑ n ∈ Finset.range (ν + 1), d n
def radicalSumIdeal {A : LocalizedFrame k} (s g₁ g₂ : IdealSheaf k A.K) (ν : ℕ) (D : ℕ → IdealSheaf k A.K) (d : ℕ → ℕ) : IdealSheaf k A.K :=
  rangeSum (sumTerm D (fun n => partialDegreeSum d ν - d n) s g₁ g₂ ν) ν
def radicalPowIdeal {A : LocalizedFrame k} (s g₁ g₂ : IdealSheaf k A.K) (ν : ℕ) (D : ℕ → IdealSheaf k A.K) (d : ℕ → ℕ) : IdealSheaf k A.K :=
  powIdeal (radicalSumIdeal s g₁ g₂ ν D d) ν.factorial
def radicalDenomIdeal {A : LocalizedFrame k} (s g₁ g₂ : IdealSheaf k A.K) (ν : ℕ) (D : ℕ → IdealSheaf k A.K) (d : ℕ → ℕ) : IdealSheaf k A.K :=
  rangeSum (denomTerm D (fun n => partialDegreeSum d ν - d n) s g₂ (radicalSumIdeal s g₁ g₂ ν D d) ν ν.factorial) ν
end

lemma isStable_rangeSum (C : OrderCalculus k) {A : LocalizedFrame k} {t : ℕ → IdealSheaf k A.K} (ht : ∀ n, A.IsStable (t n)) : ∀ N, A.IsStable (rangeSum t N)
  | 0 => ht 0
  | N + 1 => ((C.see.st A).2.2 _ _ (isStable_rangeSum C ht N) (ht (N + 1))).2.1

lemma isMaxOfRange_idealNorm_rangeSum (L : CommutativeAlgebraHypotheses k) (C : OrderCalculus k) {A : LocalizedFrame k} {t : ℕ → IdealSheaf k A.K} (ht : ∀ n, A.IsStable (t n)) {x : A.Point}
    (hx : x ∈ A.F.tube A.space) : ∀ N, IsMaxOfRange (A.idealNorm (rangeSum t N) x) (fun n => A.idealNorm (t n) x) N
  | 0 => IsMaxOfRange.zero _
  | N + 1 => by
    show IsMaxOfRange (A.idealNorm (addIdeal (rangeSum t N) (t (N + 1))) x) _ _
    rw [(idealNorm_mulIdeal_addIdeal_powIdeal_integralClosureIdeal L (isStable_rangeSum C ht N) (ht (N + 1)) hx).2.1]
    exact (isMaxOfRange_idealNorm_rangeSum L C ht hx N).succ

section
variable {A : LocalizedFrame k} {s W' g₁ g₂ : IdealSheaf k A.K} {ν : ℕ} {D : ℕ → IdealSheaf k A.K} {d : ℕ → ℕ}

lemma isStable_mulIdeal (C : OrderCalculus k) {A : LocalizedFrame k} {a b : IdealSheaf k A.K} (ha : A.IsStable a) (hb : A.IsStable b) : A.IsStable (mulIdeal a b) :=
  ((C.see.st A).2.2 _ _ ha hb).1
lemma isStable_powIdeal (C : OrderCalculus k) {A : LocalizedFrame k} {a : IdealSheaf k A.K} (ha : A.IsStable a) (n : ℕ) : A.IsStable (powIdeal a n) :=
  ((C.see.st A).2.2 _ _ ha ha).2.2 n

lemma isStable_mulIdeal_powIdeal (C : OrderCalculus k) (S : RadicalHypotheses A s W' g₁ g₂ ν D d) (n : ℕ) : A.IsStable (mulIdeal (D n) (powIdeal s (partialDegreeSum d ν - d n))) :=
  isStable_mulIdeal C (S.hD n) (isStable_powIdeal C S.hs _)
lemma isStable_sumTerm (C : OrderCalculus k) (S : RadicalHypotheses A s W' g₁ g₂ ν D d) (n : ℕ) : A.IsStable (sumTerm D (fun n => partialDegreeSum d ν - d n) s g₁ g₂ ν n) :=
  isStable_mulIdeal C (isStable_mulIdeal_powIdeal C S n) (isStable_mulIdeal C (isStable_powIdeal C S.h1 _) (isStable_powIdeal C S.h2 _))
lemma isStable_radicalSumIdeal (C : OrderCalculus k) (S : RadicalHypotheses A s W' g₁ g₂ ν D d) : A.IsStable (radicalSumIdeal s g₁ g₂ ν D d) := isStable_rangeSum C (isStable_sumTerm C S) ν
lemma isStable_radicalPowIdeal (C : OrderCalculus k) (S : RadicalHypotheses A s W' g₁ g₂ ν D d) : A.IsStable (radicalPowIdeal s g₁ g₂ ν D d) := isStable_powIdeal C (isStable_radicalSumIdeal C S) _
lemma isStable_denomTerm (C : OrderCalculus k) (S : RadicalHypotheses A s W' g₁ g₂ ν D d) (n : ℕ) :
    A.IsStable (denomTerm D (fun n => partialDegreeSum d ν - d n) s g₂ (radicalSumIdeal s g₁ g₂ ν D d) ν ν.factorial n) :=
  isStable_mulIdeal C (isStable_powIdeal C (isStable_mulIdeal C (isStable_mulIdeal_powIdeal C S n) (isStable_powIdeal C S.h2 _)) _) (isStable_powIdeal C (isStable_radicalSumIdeal C S) _)
lemma isStable_radicalDenomIdeal (C : OrderCalculus k) (S : RadicalHypotheses A s W' g₁ g₂ ν D d) : A.IsStable (radicalDenomIdeal s g₁ g₂ ν D d) := isStable_rangeSum C (isStable_denomTerm C S) ν

lemma idealNorm_mulIdeal_powIdeal_eq_maxDerivNorm (L : CommutativeAlgebraHypotheses k) (C : OrderCalculus k) (S : RadicalHypotheses A s W' g₁ g₂ ν D d) {x : A.Point} (hx : x ∈ A.F.tube A.space) (hG : IsLogRegularAtCenter A.F s x) {n : ℕ}
    (hn : n ≤ ν) : A.idealNorm (mulIdeal (D n) (powIdeal s (partialDegreeSum d ν - d n))) x = A.idealNorm s x ^ partialDegreeSum d ν * maxDerivNorm A.F s W' n x := by
  have h := idealNorm_mulIdeal_addIdeal_powIdeal_integralClosureIdeal L (S.hD n) (isStable_powIdeal C S.hs (partialDegreeSum d ν - d n)) hx
  have h' := idealNorm_mulIdeal_addIdeal_powIdeal_integralClosureIdeal L S.hs S.hs hx
  rw [h.1, h'.2.2.1, S.hDn n x hx hG]
  have hle : d n ≤ partialDegreeSum d ν := Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
  have : partialDegreeSum d ν = d n + (partialDegreeSum d ν - d n) := by omega
  conv_rhs => rw [this, pow_add]
  ring

lemma idealNorm_nonneg (L : CommutativeAlgebraHypotheses k) {J : IdealSheaf k A.K} (hJ : A.IsStable J) {x : A.Point} (hx : x ∈ A.F.tube A.space) : 0 ≤ A.idealNorm J x :=
  (L.valuation_point.norm_ops A.F.var hJ.1.1 hJ.1.1 hx.2.2).2.2.2.2.1

lemma idealNorm_sumTerm (L : CommutativeAlgebraHypotheses k) (C : OrderCalculus k) (S : RadicalHypotheses A s W' g₁ g₂ ν D d) {x : A.Point} (hx : x ∈ A.F.tube A.space)
    (hG : IsLogRegularAtCenter A.F s x) {n : ℕ} (hn : n ≤ ν) :
    A.idealNorm (sumTerm D (fun n => partialDegreeSum d ν - d n) s g₁ g₂ ν n) x =
      A.idealNorm s x ^ partialDegreeSum d ν * maxDerivNorm A.F s W' n x * (A.idealNorm g₁ x ^ n * A.idealNorm g₂ x ^ (ν - n)) := by
  simp only [sumTerm]
  rw [(idealNorm_mulIdeal_addIdeal_powIdeal_integralClosureIdeal L (isStable_mulIdeal_powIdeal C S n) (isStable_mulIdeal C (isStable_powIdeal C S.h1 n) (isStable_powIdeal C S.h2 _)) hx).1, idealNorm_mulIdeal_powIdeal_eq_maxDerivNorm L C S hx hG hn,
    (idealNorm_mulIdeal_addIdeal_powIdeal_integralClosureIdeal L (isStable_powIdeal C S.h1 n) (isStable_powIdeal C S.h2 _) hx).1, (idealNorm_mulIdeal_addIdeal_powIdeal_integralClosureIdeal L S.h1 S.h1 hx).2.2.1, (idealNorm_mulIdeal_addIdeal_powIdeal_integralClosureIdeal L S.h2 S.h2 hx).2.2.1]

lemma maxDerivNorm_nonneg_and_ballSup_eq_sup (C : OrderCalculus k) (S : RadicalHypotheses A s W' g₁ g₂ ν D d) {x : A.Point} (hx : x ∈ A.F.tube A.space) (hG : IsLogRegularAtCenter A.F s x) :
    (∀ n, 0 ≤ maxDerivNorm A.F s W' n x) ∧ (∀ n, maxDerivNorm A.F s W' n x ≤ maxDerivNorm A.F s W' ν x) ∧ 0 < maxDerivNorm A.F s W' 0 x ∧
    ∀ r, 0 ≤ r → r ≤ 1 → (∀ n, maxDerivNorm A.F s W' n x * r ^ n ≤ ballSup A.F s W' r x) ∧
      ∃ n, maxDerivNorm A.F s W' n x * r ^ n = ballSup A.F s W' r x := by
  have N := C.num A.K A.j A.F s W' S.hs.1 S.hW.1 x hx
  obtain ⟨hD0, hpos, hmon, hDB, _, _, hrmax, _, _, _⟩ := N.2 hG
  have h0 : 0 < maxDerivNorm A.F s W' 0 x := hD0 ▸ hpos
  refine ⟨fun n => h0.le.trans ?_, fun n => (S.hν x hx hG).symm ▸ hDB n, h0, hrmax⟩
  have := hmon (Nat.zero_le n); simpa using this

lemma idealNorm_radicalSumIdeal (L : CommutativeAlgebraHypotheses k) (C : OrderCalculus k) (S : RadicalHypotheses A s W' g₁ g₂ ν D d) {x : A.Point} (hx : x ∈ A.F.tube A.space)
    (hG : IsLogRegularAtCenter A.F s x) (h2 : 0 < A.idealNorm g₂ x) (h12 : A.idealNorm g₁ x ≤ A.idealNorm g₂ x) :
    A.idealNorm (radicalSumIdeal s g₁ g₂ ν D d) x = (A.idealNorm s x ^ partialDegreeSum d ν * A.idealNorm g₂ x ^ ν) * ballSup A.F s W' (A.idealNorm g₁ x / A.idealNorm g₂ x) x := by
  have hg1 : 0 ≤ A.idealNorm g₁ x := idealNorm_nonneg L S.h1 hx
  have hs0 : 0 ≤ A.idealNorm s x := idealNorm_nonneg L S.hs hx
  have ht0 : 0 ≤ A.idealNorm g₁ x / A.idealNorm g₂ x := div_nonneg hg1 h2.le
  have ht1 : A.idealNorm g₁ x / A.idealNorm g₂ x ≤ 1 := (div_le_one h2).2 h12
  obtain ⟨hDnn, hν', -, hrmax⟩ := maxDerivNorm_nonneg_and_ballSup_eq_sup C S hx hG
  have mx := (isMaxOfRange_mul_pow ht0 ht1 (hrmax _ ht0 ht1).1 (hrmax _ ht0 ht1).2 hDnn hν').const_mul
    (c := A.idealNorm s x ^ partialDegreeSum d ν * A.idealNorm g₂ x ^ ν) (mul_nonneg (pow_nonneg hs0 _) (pow_nonneg h2.le _))
  refine ((isMaxOfRange_idealNorm_rangeSum L C (isStable_sumTerm C S) hx ν).congr fun n hn => ?_).unique mx
  beta_reduce
  rw [idealNorm_sumTerm L C S hx hG hn, div_pow]
  have : A.idealNorm g₂ x ^ ν = A.idealNorm g₂ x ^ n * A.idealNorm g₂ x ^ (ν - n) := by rw [← pow_add]; congr 1; omega
  rw [this]
  have : A.idealNorm g₂ x ^ n ≠ 0 := pow_ne_zero _ h2.ne'
  field_simp

lemma isMaxOfRange_idealNorm_radicalDenomIdeal (L : CommutativeAlgebraHypotheses k) (C : OrderCalculus k) (S : RadicalHypotheses A s W' g₁ g₂ ν D d) {x : A.Point} (hx : x ∈ A.F.tube A.space)
    (hG : IsLogRegularAtCenter A.F s x) : IsMaxOfRange (A.idealNorm (radicalDenomIdeal s g₁ g₂ ν D d) x) (fun n => (A.idealNorm s x ^ partialDegreeSum d ν * maxDerivNorm A.F s W' n x *
      A.idealNorm g₂ x ^ ν) ^ (ν.factorial / n) * A.idealNorm (radicalSumIdeal s g₁ g₂ ν D d) x ^ (ν.factorial - ν.factorial / n)) ν := by
  refine (isMaxOfRange_idealNorm_rangeSum L C (isStable_denomTerm C S) hx ν).congr fun n hn => ?_
  beta_reduce
  simp only [denomTerm]
  rw [(idealNorm_mulIdeal_addIdeal_powIdeal_integralClosureIdeal L (isStable_powIdeal C (isStable_mulIdeal C (isStable_mulIdeal_powIdeal C S n) (isStable_powIdeal C S.h2 _)) _) (isStable_powIdeal C (isStable_radicalSumIdeal C S) _) hx).1,
    (idealNorm_mulIdeal_addIdeal_powIdeal_integralClosureIdeal L (isStable_mulIdeal C (isStable_mulIdeal_powIdeal C S n) (isStable_powIdeal C S.h2 _)) S.h2 hx).2.2.1, (idealNorm_mulIdeal_addIdeal_powIdeal_integralClosureIdeal L (isStable_radicalSumIdeal C S) S.h2 hx).2.2.1,
    (idealNorm_mulIdeal_addIdeal_powIdeal_integralClosureIdeal L (isStable_mulIdeal_powIdeal C S n) (isStable_powIdeal C S.h2 _) hx).1, idealNorm_mulIdeal_powIdeal_eq_maxDerivNorm L C S hx hG hn, (idealNorm_mulIdeal_addIdeal_powIdeal_integralClosureIdeal L S.h2 S.h2 hx).2.2.1]

lemma idealNorm_radicalPowIdeal (L : CommutativeAlgebraHypotheses k) (C : OrderCalculus k) (S : RadicalHypotheses A s W' g₁ g₂ ν D d) {x : A.Point} (hx : x ∈ A.F.tube A.space) :
    A.idealNorm (radicalPowIdeal s g₁ g₂ ν D d) x = A.idealNorm (radicalSumIdeal s g₁ g₂ ν D d) x ^ ν.factorial :=
  (idealNorm_mulIdeal_addIdeal_powIdeal_integralClosureIdeal L (isStable_radicalSumIdeal C S) (isStable_radicalSumIdeal C S) hx).2.2.1 _

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsLambdaRadius
