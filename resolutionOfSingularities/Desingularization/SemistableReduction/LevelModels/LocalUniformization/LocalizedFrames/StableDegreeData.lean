import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.SupNormIdealNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsLambdaRadius
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

noncomputable section
section
variable {K : Type u} [Field K] [Algebra k K]

def idealSumRange (t : ℕ → IdealSheaf vk K) : ℕ → IdealSheaf vk K
  | 0 => t 0
  | n + 1 => idealAdd (idealSumRange t n) (t (n + 1))

def monomialTerm (D : ℕ → IdealSheaf vk K) (e : ℕ → ℕ) (s g₁ g₂ : IdealSheaf vk K) (ν n : ℕ) : IdealSheaf vk K :=
  idealMul (idealMul (D n) (idealPow s (e n))) (idealMul (idealPow g₁ n) (idealPow g₂ (ν - n)))

def powerTerm (D : ℕ → IdealSheaf vk K) (e : ℕ → ℕ) (s g₂ c : IdealSheaf vk K) (ν M n : ℕ) : IdealSheaf vk K :=
  idealMul (idealPow (idealMul (idealMul (D n) (idealPow s (e n))) (idealPow g₂ ν)) (M / n)) (idealPow c (M - M / n))
end

structure StableDegreeData (A : LocalizedFrame vk) (s W' g₁ g₂ : IdealSheaf vk A.K) (ν : ℕ) (D : ℕ → IdealSheaf vk A.K) (d : ℕ → ℕ) : Prop where
  hs : A.IsStableIdeal s
  hW : A.IsStableIdeal W'
  h1 : A.IsStableIdeal g₁
  h2 : A.IsStableIdeal g₂
  hD : ∀ n, A.IsStableIdeal (D n)
  hDn : ∀ n, ∀ w ∈ A.F.tube A.variety, HasLogCoordinatesAtCenter A.F s w → A.idealNorm (D n) w = A.idealNorm s w ^ d n * maxTaylorCoeffNorm A.F s W' n w
  hν : ∀ w ∈ A.F.tube A.variety, HasLogCoordinatesAtCenter A.F s w → maxTaylorCoeffNorm A.F s W' ν w = supNormOnBall A.F s W' 1 w

def partialDegreeSum (d : ℕ → ℕ) (ν : ℕ) : ℕ := ∑ n ∈ Finset.range (ν + 1), d n
def combinedIdeal {A : LocalizedFrame vk} (s g₁ g₂ : IdealSheaf vk A.K) (ν : ℕ) (D : ℕ → IdealSheaf vk A.K) (d : ℕ → ℕ) : IdealSheaf vk A.K :=
  idealSumRange (monomialTerm D (fun n => partialDegreeSum d ν - d n) s g₁ g₂ ν) ν
def combinedIdealFactorialPow {A : LocalizedFrame vk} (s g₁ g₂ : IdealSheaf vk A.K) (ν : ℕ) (D : ℕ → IdealSheaf vk A.K) (d : ℕ → ℕ) : IdealSheaf vk A.K :=
  idealPow (combinedIdeal s g₁ g₂ ν D d) ν.factorial
def combinedPowSum {A : LocalizedFrame vk} (s g₁ g₂ : IdealSheaf vk A.K) (ν : ℕ) (D : ℕ → IdealSheaf vk A.K) (d : ℕ → ℕ) : IdealSheaf vk A.K :=
  idealSumRange (powerTerm D (fun n => partialDegreeSum d ν - d n) s g₂ (combinedIdeal s g₁ g₂ ν D d) ν ν.factorial) ν
end

lemma isStableIdeal_partialSum (C : LogTaylorCalculus vk) {A : LocalizedFrame vk} {t : ℕ → IdealSheaf vk A.K} (ht : ∀ n, A.IsStableIdeal (t n)) : ∀ N, A.IsStableIdeal (idealSumRange t N)
  | 0 => ht 0
  | N + 1 => ((C.see.st A).2.2 _ _ (isStableIdeal_partialSum C ht N) (ht (N + 1))).2.1

lemma isMaxUpTo_idealNorm_partialSum (L : AlgebraicLemmas vk) (C : LogTaylorCalculus vk) {A : LocalizedFrame vk} {t : ℕ → IdealSheaf vk A.K} (ht : ∀ n, A.IsStableIdeal (t n)) {x : A.Point}
    (hx : x ∈ A.F.tube A.variety) : ∀ N, IsMaxUpTo (A.idealNorm (idealSumRange t N) x) (fun n => A.idealNorm (t n) x) N
  | 0 => IsMaxUpTo.zero _
  | N + 1 => by
    show IsMaxUpTo (A.idealNorm (idealAdd (idealSumRange t N) (t (N + 1))) x) _ _
    rw [(idealNorm_idealMul_idealAdd_idealPow L (isStableIdeal_partialSum C ht N) (ht (N + 1)) hx).2.1]
    exact (isMaxUpTo_idealNorm_partialSum L C ht hx N).succ

section
variable {A : LocalizedFrame vk} {s W' g₁ g₂ : IdealSheaf vk A.K} {ν : ℕ} {D : ℕ → IdealSheaf vk A.K} {d : ℕ → ℕ}

lemma isStableIdeal_idealMul (C : LogTaylorCalculus vk) {A : LocalizedFrame vk} {a b : IdealSheaf vk A.K} (ha : A.IsStableIdeal a) (hb : A.IsStableIdeal b) : A.IsStableIdeal (idealMul a b) :=
  ((C.see.st A).2.2 _ _ ha hb).1
lemma isStableIdeal_idealPow (C : LogTaylorCalculus vk) {A : LocalizedFrame vk} {a : IdealSheaf vk A.K} (ha : A.IsStableIdeal a) (n : ℕ) : A.IsStableIdeal (idealPow a n) :=
  ((C.see.st A).2.2 _ _ ha ha).2.2 n

lemma isStableIdeal_mul_pow_partialDegree (C : LogTaylorCalculus vk) (S : StableDegreeData A s W' g₁ g₂ ν D d) (n : ℕ) : A.IsStableIdeal (idealMul (D n) (idealPow s (partialDegreeSum d ν - d n))) :=
  isStableIdeal_idealMul C (S.hD n) (isStableIdeal_idealPow C S.hs _)
lemma isStableIdeal_term (C : LogTaylorCalculus vk) (S : StableDegreeData A s W' g₁ g₂ ν D d) (n : ℕ) : A.IsStableIdeal (monomialTerm D (fun n => partialDegreeSum d ν - d n) s g₁ g₂ ν n) :=
  isStableIdeal_idealMul C (isStableIdeal_mul_pow_partialDegree C S n) (isStableIdeal_idealMul C (isStableIdeal_idealPow C S.h1 _) (isStableIdeal_idealPow C S.h2 _))
lemma isStableIdeal_combinedIdeal (C : LogTaylorCalculus vk) (S : StableDegreeData A s W' g₁ g₂ ν D d) : A.IsStableIdeal (combinedIdeal s g₁ g₂ ν D d) := isStableIdeal_partialSum C (isStableIdeal_term C S) ν
lemma isStableIdeal_combinedIdealFactorialPow (C : LogTaylorCalculus vk) (S : StableDegreeData A s W' g₁ g₂ ν D d) : A.IsStableIdeal (combinedIdealFactorialPow s g₁ g₂ ν D d) := isStableIdeal_idealPow C (isStableIdeal_combinedIdeal C S) _
lemma isStableIdeal_powSumTerm (C : LogTaylorCalculus vk) (S : StableDegreeData A s W' g₁ g₂ ν D d) (n : ℕ) :
    A.IsStableIdeal (powerTerm D (fun n => partialDegreeSum d ν - d n) s g₂ (combinedIdeal s g₁ g₂ ν D d) ν ν.factorial n) :=
  isStableIdeal_idealMul C (isStableIdeal_idealPow C (isStableIdeal_idealMul C (isStableIdeal_mul_pow_partialDegree C S n) (isStableIdeal_idealPow C S.h2 _)) _) (isStableIdeal_idealPow C (isStableIdeal_combinedIdeal C S) _)
lemma isStableIdeal_combinedPowSum (C : LogTaylorCalculus vk) (S : StableDegreeData A s W' g₁ g₂ ν D d) : A.IsStableIdeal (combinedPowSum s g₁ g₂ ν D d) := isStableIdeal_partialSum C (isStableIdeal_powSumTerm C S) ν

lemma idealNorm_mul_pow_eq_maxTaylorCoeffNorm (L : AlgebraicLemmas vk) (C : LogTaylorCalculus vk) (S : StableDegreeData A s W' g₁ g₂ ν D d) {x : A.Point} (hx : x ∈ A.F.tube A.variety) (hG : HasLogCoordinatesAtCenter A.F s x) {n : ℕ}
    (hn : n ≤ ν) : A.idealNorm (idealMul (D n) (idealPow s (partialDegreeSum d ν - d n))) x = A.idealNorm s x ^ partialDegreeSum d ν * maxTaylorCoeffNorm A.F s W' n x := by
  have h := idealNorm_idealMul_idealAdd_idealPow L (S.hD n) (isStableIdeal_idealPow C S.hs (partialDegreeSum d ν - d n)) hx
  have h' := idealNorm_idealMul_idealAdd_idealPow L S.hs S.hs hx
  rw [h.1, h'.2.2.1, S.hDn n x hx hG]
  have hle : d n ≤ partialDegreeSum d ν := Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
  have : partialDegreeSum d ν = d n + (partialDegreeSum d ν - d n) := by omega
  conv_rhs => rw [this, pow_add]
  ring

lemma idealNorm_nonneg (L : AlgebraicLemmas vk) {J : IdealSheaf vk A.K} (hJ : A.IsStableIdeal J) {x : A.Point} (hx : x ∈ A.F.tube A.variety) : 0 ≤ A.idealNorm J x :=
  (L.valuation_point.norm_ops A.F.var hJ.1.1 hJ.1.1 hx.2.2).2.2.2.2.1

lemma idealNorm_term (L : AlgebraicLemmas vk) (C : LogTaylorCalculus vk) (S : StableDegreeData A s W' g₁ g₂ ν D d) {x : A.Point} (hx : x ∈ A.F.tube A.variety)
    (hG : HasLogCoordinatesAtCenter A.F s x) {n : ℕ} (hn : n ≤ ν) :
    A.idealNorm (monomialTerm D (fun n => partialDegreeSum d ν - d n) s g₁ g₂ ν n) x =
      A.idealNorm s x ^ partialDegreeSum d ν * maxTaylorCoeffNorm A.F s W' n x * (A.idealNorm g₁ x ^ n * A.idealNorm g₂ x ^ (ν - n)) := by
  simp only [monomialTerm]
  rw [(idealNorm_idealMul_idealAdd_idealPow L (isStableIdeal_mul_pow_partialDegree C S n) (isStableIdeal_idealMul C (isStableIdeal_idealPow C S.h1 n) (isStableIdeal_idealPow C S.h2 _)) hx).1, idealNorm_mul_pow_eq_maxTaylorCoeffNorm L C S hx hG hn,
    (idealNorm_idealMul_idealAdd_idealPow L (isStableIdeal_idealPow C S.h1 n) (isStableIdeal_idealPow C S.h2 _) hx).1, (idealNorm_idealMul_idealAdd_idealPow L S.h1 S.h1 hx).2.2.1, (idealNorm_idealMul_idealAdd_idealPow L S.h2 S.h2 hx).2.2.1]

lemma maxTaylorCoeffNorm_bounds_of_hasLogCoordinatesAtCenter (C : LogTaylorCalculus vk) (S : StableDegreeData A s W' g₁ g₂ ν D d) {x : A.Point} (hx : x ∈ A.F.tube A.variety) (hG : HasLogCoordinatesAtCenter A.F s x) :
    (∀ n, 0 ≤ maxTaylorCoeffNorm A.F s W' n x) ∧ (∀ n, maxTaylorCoeffNorm A.F s W' n x ≤ maxTaylorCoeffNorm A.F s W' ν x) ∧ 0 < maxTaylorCoeffNorm A.F s W' 0 x ∧
    ∀ r, 0 ≤ r → r ≤ 1 → (∀ n, maxTaylorCoeffNorm A.F s W' n x * r ^ n ≤ supNormOnBall A.F s W' r x) ∧
      ∃ n, maxTaylorCoeffNorm A.F s W' n x * r ^ n = supNormOnBall A.F s W' r x := by
  have N := C.num A.K A.j A.F s W' S.hs.1 S.hW.1 x hx
  obtain ⟨hD0, hpos, hmon, hDB, _, _, hrmax, _, _, _⟩ := N.2 hG
  have h0 : 0 < maxTaylorCoeffNorm A.F s W' 0 x := hD0 ▸ hpos
  refine ⟨fun n => h0.le.trans ?_, fun n => (S.hν x hx hG).symm ▸ hDB n, h0, hrmax⟩
  have := hmon (Nat.zero_le n); simpa using this

lemma idealNorm_combinedIdeal (L : AlgebraicLemmas vk) (C : LogTaylorCalculus vk) (S : StableDegreeData A s W' g₁ g₂ ν D d) {x : A.Point} (hx : x ∈ A.F.tube A.variety)
    (hG : HasLogCoordinatesAtCenter A.F s x) (h2 : 0 < A.idealNorm g₂ x) (h12 : A.idealNorm g₁ x ≤ A.idealNorm g₂ x) :
    A.idealNorm (combinedIdeal s g₁ g₂ ν D d) x = (A.idealNorm s x ^ partialDegreeSum d ν * A.idealNorm g₂ x ^ ν) * supNormOnBall A.F s W' (A.idealNorm g₁ x / A.idealNorm g₂ x) x := by
  have hg1 : 0 ≤ A.idealNorm g₁ x := idealNorm_nonneg L S.h1 hx
  have hs0 : 0 ≤ A.idealNorm s x := idealNorm_nonneg L S.hs hx
  have ht0 : 0 ≤ A.idealNorm g₁ x / A.idealNorm g₂ x := div_nonneg hg1 h2.le
  have ht1 : A.idealNorm g₁ x / A.idealNorm g₂ x ≤ 1 := (div_le_one h2).2 h12
  obtain ⟨hDnn, hν', -, hrmax⟩ := maxTaylorCoeffNorm_bounds_of_hasLogCoordinatesAtCenter C S hx hG
  have mx := (isMaxUpTo_mul_pow_of_le_one ht0 ht1 (hrmax _ ht0 ht1).1 (hrmax _ ht0 ht1).2 hDnn hν').mul_left
    (c := A.idealNorm s x ^ partialDegreeSum d ν * A.idealNorm g₂ x ^ ν) (mul_nonneg (pow_nonneg hs0 _) (pow_nonneg h2.le _))
  refine ((isMaxUpTo_idealNorm_partialSum L C (isStableIdeal_term C S) hx ν).congr fun n hn => ?_).unique mx
  beta_reduce
  rw [idealNorm_term L C S hx hG hn, div_pow]
  have : A.idealNorm g₂ x ^ ν = A.idealNorm g₂ x ^ n * A.idealNorm g₂ x ^ (ν - n) := by rw [← pow_add]; congr 1; omega
  rw [this]
  have : A.idealNorm g₂ x ^ n ≠ 0 := pow_ne_zero _ h2.ne'
  field_simp

lemma isMaxUpTo_idealNorm_combinedPowSum (L : AlgebraicLemmas vk) (C : LogTaylorCalculus vk) (S : StableDegreeData A s W' g₁ g₂ ν D d) {x : A.Point} (hx : x ∈ A.F.tube A.variety)
    (hG : HasLogCoordinatesAtCenter A.F s x) : IsMaxUpTo (A.idealNorm (combinedPowSum s g₁ g₂ ν D d) x) (fun n => (A.idealNorm s x ^ partialDegreeSum d ν * maxTaylorCoeffNorm A.F s W' n x *
      A.idealNorm g₂ x ^ ν) ^ (ν.factorial / n) * A.idealNorm (combinedIdeal s g₁ g₂ ν D d) x ^ (ν.factorial - ν.factorial / n)) ν := by
  refine (isMaxUpTo_idealNorm_partialSum L C (isStableIdeal_powSumTerm C S) hx ν).congr fun n hn => ?_
  beta_reduce
  simp only [powerTerm]
  rw [(idealNorm_idealMul_idealAdd_idealPow L (isStableIdeal_idealPow C (isStableIdeal_idealMul C (isStableIdeal_mul_pow_partialDegree C S n) (isStableIdeal_idealPow C S.h2 _)) _) (isStableIdeal_idealPow C (isStableIdeal_combinedIdeal C S) _) hx).1,
    (idealNorm_idealMul_idealAdd_idealPow L (isStableIdeal_idealMul C (isStableIdeal_mul_pow_partialDegree C S n) (isStableIdeal_idealPow C S.h2 _)) S.h2 hx).2.2.1, (idealNorm_idealMul_idealAdd_idealPow L (isStableIdeal_combinedIdeal C S) S.h2 hx).2.2.1,
    (idealNorm_idealMul_idealAdd_idealPow L (isStableIdeal_mul_pow_partialDegree C S n) (isStableIdeal_idealPow C S.h2 _) hx).1, idealNorm_mul_pow_eq_maxTaylorCoeffNorm L C S hx hG hn, (idealNorm_idealMul_idealAdd_idealPow L S.h2 S.h2 hx).2.2.1]

lemma idealNorm_combinedIdealFactorialPow (L : AlgebraicLemmas vk) (C : LogTaylorCalculus vk) (S : StableDegreeData A s W' g₁ g₂ ν D d) {x : A.Point} (hx : x ∈ A.F.tube A.variety) :
    A.idealNorm (combinedIdealFactorialPow s g₁ g₂ ν D d) x = A.idealNorm (combinedIdeal s g₁ g₂ ν D d) x ^ ν.factorial :=
  (idealNorm_idealMul_idealAdd_idealPow L (isStableIdeal_combinedIdeal C S) (isStableIdeal_combinedIdeal C S) hx).2.2.1 _

end
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsLambdaRadius
