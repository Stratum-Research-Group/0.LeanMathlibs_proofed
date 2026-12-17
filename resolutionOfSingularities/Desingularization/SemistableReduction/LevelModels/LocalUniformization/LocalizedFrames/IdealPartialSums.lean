import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.SupNormOnBall
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsGammaRadius
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem rpow_one_div_pow_factorial {ν n : ℕ} (hn : n < ν) {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((1:ℝ) / ((ν - n : ℕ) : ℝ))) ^ ν.factorial = x ^ (ν.factorial / (ν - n)) := by
  have hm : 0 < ν - n := Nat.sub_pos_of_lt hn
  have hdvd : (ν - n) ∣ ν.factorial := Nat.dvd_factorial hm (Nat.sub_le ν n)
  have hM : ν.factorial = (ν - n) * (ν.factorial / (ν - n)) := (Nat.mul_div_cancel' hdvd).symm
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, ← Real.rpow_natCast x]
  congr 1
  conv_lhs => rw [hM]
  have : ((ν - n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  push_cast
  field_simp

theorem exists_eq_sSup_and_le_sSup {ν : ℕ} (hν : 1 ≤ ν) (y : ℕ → ℝ) :
    (∃ n < ν, sSup {t | ∃ n < ν, t = y n} = y n) ∧ ∀ n < ν, y n ≤ sSup {t | ∃ n < ν, t = y n} := by
  have hS : {t | ∃ n < ν, t = y n} = y '' Set.Iio ν := by
    ext t; constructor
    · rintro ⟨n, hn, rfl⟩; exact ⟨n, hn, rfl⟩
    · rintro ⟨n, hn, rfl⟩; exact ⟨n, hn, rfl⟩
  have hfin : (y '' Set.Iio ν).Finite := (Set.finite_Iio ν).image y
  have hne : (y '' Set.Iio ν).Nonempty := ⟨y 0, 0, (show 0 < ν by omega), rfl⟩
  rw [hS]
  refine ⟨?_, fun n hn => le_csSup hfin.bddAbove ⟨n, hn, rfl⟩⟩
  obtain ⟨n, hn, he⟩ := hne.csSup_mem hfin
  exact ⟨n, hn, he.symm⟩

theorem pow_eq_sSup_rpow_pow_factorial_of_isMax {ν : ℕ} (hν : 1 ≤ ν) (x : ℕ → ℝ) (hx : ∀ n, 0 ≤ x n) {n₀ : ℕ} (hn₀ : n₀ < ν)
    (hmax : ∀ n < ν, x n ^ (ν.factorial / (ν - n)) ≤ x n₀ ^ (ν.factorial / (ν - n₀))) :
    x n₀ ^ (ν.factorial / (ν - n₀)) =
      sSup {t | ∃ n < ν, t = x n ^ ((1:ℝ) / ((ν - n : ℕ) : ℝ))} ^ ν.factorial := by
  set y : ℕ → ℝ := fun n => x n ^ ((1:ℝ) / ((ν - n : ℕ) : ℝ)) with hy
  have hy0 : ∀ n, 0 ≤ y n := fun n => Real.rpow_nonneg (hx n) _
  obtain ⟨⟨n₁, hn₁, h1⟩, h2⟩ := exists_eq_sSup_and_le_sSup hν y
  change x n₀ ^ (ν.factorial / (ν - n₀)) = sSup {t | ∃ n < ν, t = y n} ^ ν.factorial
  rw [h1]
  have hM : ν.factorial ≠ 0 := Nat.factorial_ne_zero ν
  have e0 : y n₀ ^ ν.factorial = x n₀ ^ (ν.factorial / (ν - n₀)) := rpow_one_div_pow_factorial hn₀ (hx n₀)
  have e1 : y n₁ ^ ν.factorial = x n₁ ^ (ν.factorial / (ν - n₁)) := rpow_one_div_pow_factorial hn₁ (hx n₁)
  have hle : y n₀ ≤ y n₁ := h1 ▸ h2 n₀ hn₀
  have hge : y n₁ ≤ y n₀ := by
    rw [← pow_le_pow_iff_left₀ (hy0 n₁) (hy0 n₀) hM, e0, e1]; exact hmax n₁ hn₁
  rw [← e0, le_antisymm hle hge]

theorem sSup_rpow_le_one {ν : ℕ} (hν : 1 ≤ ν) (x : ℕ → ℝ) (hx : ∀ n, 0 ≤ x n ∧ x n ≤ 1) :
    sSup {t | ∃ n < ν, t = x n ^ ((1:ℝ) / ((ν - n : ℕ) : ℝ))} ≤ 1 := by
  obtain ⟨⟨n₁, -, h1⟩, -⟩ := exists_eq_sSup_and_le_sSup hν (fun n => x n ^ ((1:ℝ) / ((ν - n : ℕ) : ℝ)))
  rw [h1]
  exact Real.rpow_le_one (hx n₁).1 (hx n₁).2 (by positivity)

theorem sSup_rpow_nonneg {ν : ℕ} (hν : 1 ≤ ν) (x : ℕ → ℝ) (hx : ∀ n, 0 ≤ x n) :
    0 ≤ sSup {t | ∃ n < ν, t = x n ^ ((1:ℝ) / ((ν - n : ℕ) : ℝ))} := by
  obtain ⟨⟨n₁, -, h1⟩, -⟩ := exists_eq_sSup_and_le_sSup hν (fun n => x n ^ ((1:ℝ) / ((ν - n : ℕ) : ℝ)))
  rw [h1]; exact Real.rpow_nonneg (hx n₁) _

theorem exists_gaussPoint_supNormOnBall (C : LogTaylorCalculus vk) (A : LocalizedFrame vk) {s : IdealSheaf vk A.K} (hs : A.F.IsAdmissibleIdeal A.variety s) {w : A.Point}
    (hw : w ∈ A.F.tube A.variety) (hg : HasLogCoordinatesAtCenter A.F s w) (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    ∃ η ∈ A.F.tube A.variety, HasLogCoordinatesAtCenter A.F s η ∧ A.idealNorm s η = A.idealNorm s w ∧ ∀ J, A.F.IsAdmissibleIdeal A.variety J →
      A.idealNorm J η = supNormOnBall A.F s J r w ∧ ∀ r', 0 ≤ r' → r' ≤ 1 → supNormOnBall A.F s J r' η = supNormOnBall A.F s J (max r r') w := by
  obtain ⟨R, hR, hgood⟩ := hg
  obtain ⟨η, hη, R', hCn', -, hgood', -, -, hJ⟩ := C.ballPt _ _ _ s A.pp hs w hw R hR hgood r h0 h1
  refine ⟨η, hη, ⟨R', hCn', hgood'⟩, ?_, hJ⟩
  show idealNorm A.F.X s η = idealNorm A.F.X s w
  rw [(hJ s hs).1]
  obtain ⟨-, -, -, -, -, hBs0, -, hBmono, -⟩ := (C.num _ _ _ s s hs hs w hw).2 ⟨R, hR, hgood⟩
  have hsee : A.BoundsIdealAt s s w := ((C.see.ops A s s s hs hs hs w hw).2.2.2.2.2 ⟨R, hR, hgood⟩).1
  have hle := ((C.num _ _ _ s s hs hs w hw).1.1 hsee).2
  refine le_antisymm (le_trans (hBmono r 1 h0 h1 le_rfl) hle) ?_
  rw [← hBs0]; exact hBmono 0 r le_rfl h0 h1

section
variable {K : Type u} [Field K] [Algebra k K]
def idealPowSucc (c : IdealSheaf vk K) : ℕ → IdealSheaf vk K
  | 0 => c
  | m + 1 => idealMul (idealPowSucc c m) c
def idealPartialSum (T : ℕ → IdealSheaf vk K) : ℕ → IdealSheaf vk K
  | 0 => T 0
  | m + 1 => idealAdd (idealPartialSum T m) (T (m + 1))
end

theorem isStableIdeal_idealPowSucc (C : LogTaylorCalculus vk) (A : LocalizedFrame vk) {c : IdealSheaf vk A.K} (hc : A.IsStableIdeal c) : ∀ m, A.IsStableIdeal (idealPowSucc c m)
  | 0 => hc
  | m + 1 => ((C.see.st A).2.2 _ _ (isStableIdeal_idealPowSucc C A hc m) hc).1

theorem isStableIdeal_idealPartialSum (C : LogTaylorCalculus vk) (A : LocalizedFrame vk) {T : ℕ → IdealSheaf vk A.K} (hT : ∀ n, A.IsStableIdeal (T n)) : ∀ m, A.IsStableIdeal (idealPartialSum T m)
  | 0 => hT 0
  | m + 1 => ((C.see.st A).2.2 _ _ (isStableIdeal_idealPartialSum C A hT m) (hT (m + 1))).2.1

theorem idealNorm_idealPowSucc (L : AlgebraicLemmas vk) (C : LogTaylorCalculus vk) (A : LocalizedFrame vk) {c : IdealSheaf vk A.K} (hc : A.IsStableIdeal c) {w : A.Point}
    (hw : w ∈ A.F.tube A.variety) : ∀ m, A.idealNorm (idealPowSucc c m) w = A.idealNorm c w ^ (m + 1)
  | 0 => by simp [idealPowSucc]
  | m + 1 => by
    have ih := idealNorm_idealPowSucc L C A hc hw m
    simp only [LocalizedFrame.idealNorm] at ih ⊢
    show idealNorm A.F.X (idealMul (idealPowSucc c m) c) w = _
    rw [(L.valuation_point.norm_ops A.F.var (isStableIdeal_idealPowSucc C A hc m).1.1 hc.1.1 hw.2.2).1, ih, ← pow_succ]

theorem le_idealNorm_idealPartialSum_and_exists_eq (L : AlgebraicLemmas vk) (C : LogTaylorCalculus vk) (A : LocalizedFrame vk) {T : ℕ → IdealSheaf vk A.K} (hT : ∀ n, A.IsStableIdeal (T n)) {w : A.Point}
    (hw : w ∈ A.F.tube A.variety) : ∀ m, (∀ n ≤ m, A.idealNorm (T n) w ≤ A.idealNorm (idealPartialSum T m) w) ∧
      ∃ n ≤ m, A.idealNorm (idealPartialSum T m) w = A.idealNorm (T n) w
  | 0 => ⟨fun n hn => by rw [Nat.le_zero.1 hn]; rfl, ⟨0, le_rfl, rfl⟩⟩
  | m + 1 => by
    have e : A.idealNorm (idealPartialSum T (m + 1)) w = max (A.idealNorm (idealPartialSum T m) w) (A.idealNorm (T (m + 1)) w) :=
      (L.valuation_point.norm_ops A.F.var (isStableIdeal_idealPartialSum C A hT m).1.1 (hT (m + 1)).1.1 hw.2.2).2.1
    obtain ⟨ih1, n, hn, ih2⟩ := le_idealNorm_idealPartialSum_and_exists_eq L C A hT hw m
    rw [e]
    refine ⟨fun n' hn' => ?_, ?_⟩
    · rcases Nat.lt_or_ge n' (m + 1) with h | h
      · exact le_trans (ih1 n' (Nat.lt_succ_iff.1 h)) (le_max_left _ _)
      · rw [le_antisymm hn' h]; exact le_max_right _ _
    · rcases le_total (A.idealNorm (idealPartialSum T m) w) (A.idealNorm (T (m + 1)) w) with h | h
      · exact ⟨m + 1, le_rfl, max_eq_right h⟩
      · exact ⟨n, Nat.le_succ_of_le hn, (max_eq_left h).trans ih2⟩

theorem isPrincipalAt_pullback_idealPowSucc (C : LogTaylorCalculus vk) (A : LocalizedFrame vk) {t c : IdealSheaf vk A.K} (ht : A.F.IsAdmissibleIdeal A.variety t) (hc : A.IsStableIdeal c) {R : Subalgebra vk.integer A.K}
    (hR : R ∈ normalizedBlowup A.variety t) (hp : IsPrincipalAt (pullback A.variety c) R) : ∀ m, IsPrincipalAt (pullback A.variety (idealPowSucc c m)) R
  | 0 => hp
  | m + 1 => (C.cn.pr_mul ht (isStableIdeal_idealPowSucc C A hc m).1 hc.1 hR).2 ⟨isPrincipalAt_pullback_idealPowSucc C A ht hc hR hp m, hp⟩

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsGammaRadius
