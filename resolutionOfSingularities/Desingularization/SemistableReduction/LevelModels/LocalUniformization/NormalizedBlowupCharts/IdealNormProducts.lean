import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.StableInvariantIdeal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalConclusionOfMonomialPoint
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem exists_hasCenter_of_mem_tube {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : EquivariantVarietyWithBoundary vk K j} {w : GlobalPrincipalization.SeminormPoint vk K}
    (hw : w ∈ F.tube F.X) : ∃ R ∈ F.X, w.HasCenter R := hw.2.2

theorem idealNorm_idealMul (hL : CubeTowers.AlgebraicLemmas vk) (A : LocalizedFrame vk) {I J : IdealSheaf vk A.K} (hI : A.F.IsAdmissibleIdeal A.variety I) (hJ : A.F.IsAdmissibleIdeal A.variety J)
    {w : A.Point} (hw : w ∈ A.F.tube A.variety) : A.idealNorm (idealMul I J) w = A.idealNorm I w * A.idealNorm J w :=
  (hL.valuation_point.norm_ops A.F.var hI.1 hJ.1 (exists_hasCenter_of_mem_tube hw)).1

theorem idealNorm_idealPow (hL : CubeTowers.AlgebraicLemmas vk) (A : LocalizedFrame vk) {I : IdealSheaf vk A.K} (hI : A.F.IsAdmissibleIdeal A.variety I) (n : ℕ)
    {w : A.Point} (hw : w ∈ A.F.tube A.variety) : A.idealNorm (idealPow I n) w = A.idealNorm I w ^ n :=
  (hL.valuation_point.norm_ops A.F.var hI.1 hI.1 (exists_hasCenter_of_mem_tube hw)).2.2.1 n

def idealListProd {K : Type u} [Field K] [Algebra k K] : List (IdealSheaf vk K) → IdealSheaf vk K
  | [] => fun R => (R : Set K)
  | I :: l => idealMul I (idealListProd l)

theorem isStableIdeal_idealListProd (hC : CubeTowers.LogTaylorCalculus vk) (A : LocalizedFrame vk) (l : List (IdealSheaf vk A.K)) (h : ∀ I ∈ l, A.IsStableIdeal I) :
    A.IsStableIdeal (idealListProd l) := by
  induction l with
  | nil => exact (hC.see.st A).1
  | cons I l ih =>
    exact (((hC.see.st A).2.2 I (idealListProd l) (h I (by simp)) (ih fun J hJ => h J (by simp [hJ])))).1

theorem isPrincipalAt_of_isPrincipalAt_idealListProd (hC : CubeTowers.LogTaylorCalculus vk) (A : LocalizedFrame vk) {s : IdealSheaf vk A.K} (hs : A.F.IsAdmissibleIdeal A.variety s) {R : Subalgebra vk.integer A.K}
    (hR : R ∈ normalizedBlowup A.variety s) (l : List (IdealSheaf vk A.K)) (h : ∀ I ∈ l, A.IsStableIdeal I)
    (hp : IsPrincipalAt (pullback A.variety (idealListProd l)) R) : ∀ I ∈ l, IsPrincipalAt (pullback A.variety I) R := by
  induction l with
  | nil => simp
  | cons I l ih =>
    have hl : ∀ J ∈ l, A.IsStableIdeal J := fun J hJ => h J (by simp [hJ])
    have := (hC.cn.pr_mul (F := A.F) hs (h I (by simp)).1 (isStableIdeal_idealListProd hC A l hl).1 hR).1 hp
    intro J hJ
    rcases List.mem_cons.1 hJ with rfl | hJ
    · exact this.1
    · exact ih hl this.2 J hJ

theorem supNormOnBall_le_iff (hC : CubeTowers.LogTaylorCalculus vk) (A : LocalizedFrame vk) {s J : IdealSheaf vk A.K} (hs : A.F.IsAdmissibleIdeal A.variety s) (hJ : A.F.IsAdmissibleIdeal A.variety J)
    {w : A.Point} (hw : w ∈ A.F.tube A.variety) (hg : HasLogCoordinatesAtCenter A.F s w) {ν : ℕ} (hν : maxTaylorCoeffNorm A.F s J ν w = supNormOnBall A.F s J 1 w)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    supNormOnBall A.F s J r w ≤ A.idealNorm J w ↔ ∀ n ≤ ν, maxTaylorCoeffNorm A.F s J n w * r ^ n ≤ A.idealNorm J w := by
  have h := (hC.num A.K A.j A.F s J hs hJ w hw).2 hg
  have hrs := h.2.2.2.2.2.2.1 r hr0 hr1
  have hnn : ∀ n, 0 ≤ maxTaylorCoeffNorm A.F s J n w := fun n => by
    have := h.2.2.1 (Nat.zero_le n); simp only at this; rw [h.1] at this; exact h.2.1.le.trans this
  constructor
  · intro hb n _; exact (hrs.1 n).trans hb
  · intro hd
    obtain ⟨n₀, hn₀⟩ := hrs.2
    rw [← hn₀]
    by_cases hle : n₀ ≤ ν
    · exact hd n₀ hle
    · have h1 : maxTaylorCoeffNorm A.F s J n₀ w ≤ maxTaylorCoeffNorm A.F s J ν w := by rw [hν]; exact h.2.2.2.1 n₀
      have h2 : r ^ n₀ ≤ r ^ ν := pow_le_pow_of_le_one hr0 hr1 (by omega)
      exact (mul_le_mul h1 h2 (pow_nonneg hr0 _) (hnn ν)).trans (hd ν le_rfl)

theorem mul_pow_le_iff_pow_mul_pow_div_le {a b T r : ℝ} {n d L : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hT : 0 < T) (hr : 0 ≤ r) (hn : 0 < n)
    (hL0 : 0 < L) (hnL : n ∣ L) : b * r ^ n ≤ a ↔ r ^ L * (T ^ d * b) ^ (L / n) ≤ (a * T ^ d) ^ (L / n) := by
  have hm : 0 < L / n := Nat.div_pos (Nat.le_of_dvd hL0 hnL) hn
  have hL : r ^ L = (r ^ n) ^ (L / n) := by rw [← pow_mul, Nat.mul_div_cancel' hnL]
  have hTd : 0 < T ^ d := pow_pos hT d
  rw [hL, ← mul_pow, pow_le_pow_iff_left₀ (by positivity) (by positivity) hm.ne']
  rw [show r ^ n * (T ^ d * b) = T ^ d * (b * r ^ n) by ring, mul_comm a]
  exact (mul_le_mul_iff_right₀ hTd).symm
