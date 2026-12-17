import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.FrameDimension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.PointwisePrincipalization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule
open Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies (VariableIndex)
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogNorm
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

section
variable (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (C : LogTaylorCalculus vk) (h0 : HasCodimDimAddRank vk) (n : ℕ)

theorem frame_lower_of_lower (hS : ExistsCubeSystem vk) (Y : (familyOfDimLE L Fm C h0 n).Fr) {m : ℕ} (H : (familyOfDimLE L Fm C h0 n).ExtensionInLowerCodim Y m) (S : Finset VariableIndex) :
    (Y.1.A S).ExtendsEquivalenceBelowCodim m := by
  intro B m' hBn hm hBc
  obtain ⟨Y', e⟩ := hS B
  have hn' : (Y'.A ∅).degreeZeroTrdeg ≤ n := by rw [e, hBn, frame_dim_eq Fm]; exact Y.2
  have := extensionProperty_frame_empty L Fm C h0 n ⟨Y', hn'⟩ (H ⟨Y', hn'⟩ m'
    (by show (Y'.A ∅).degreeZeroTrdeg = (Y.1.A ∅).degreeZeroTrdeg; rw [e, hBn, frame_dim_eq Fm]) hm (by show (Y'.A ∅).CodimLE m'; rw [e]; exact hBc))
  exact e ▸ this

theorem frame_smaller_of_smaller (hS : ExistsCubeSystem vk) (Y : (familyOfDimLE L Fm C h0 n).Fr) {m : ℕ} (H : (familyOfDimLE L Fm C h0 n).ExtensionForSmallerInvariants Y m)
    (S : Finset VariableIndex) : (Y.1.A S).ExtendsEquivalenceOnSmallerFrames m S.card := by
  intro B hB
  obtain ⟨Y', e⟩ := hS B
  rw [frame_dim_eq Fm, frame_rank_eq_add_card Fm] at hB
  have hY := Y.2
  have hn' : (Y'.A ∅).degreeZeroTrdeg ≤ n := by
    rw [e]; rcases hB with h | ⟨h, -⟩ <;> omega
  have := extensionProperty_frame_empty L Fm C h0 n ⟨Y', hn'⟩ (H ⟨Y', hn'⟩ (by
    show (Y'.A ∅).degreeZeroTrdeg < (Y.1.A ∅).degreeZeroTrdeg ∨ ((Y'.A ∅).degreeZeroTrdeg = (Y.1.A ∅).degreeZeroTrdeg ∧ (Y'.A ∅).rank < (Y.1.A ∅).rank ∧ (Y'.A ∅).CodimLE m)
    rw [e]
    rcases hB with h | ⟨h1, h2, h3⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, by omega, h3⟩))
  exact e ▸ this
end

variable {A : LocalizedFrame vk}

theorem logNorm_sub_eq (L : AlgebraicLemmas vk) (a b : StableRationalIdeal A) (w : NormalizedTubeSpace A) : logNorm a w - logNorm b w =
    (Real.log (A.idealNorm (idealPow a.1.1 b.1.2) w.1) - Real.log (A.idealNorm (idealPow b.1.1 a.1.2) w.1)) / ((a.1.2 * b.1.2 : ℕ) : ℝ) := by
  have na := stableRationalIdeal_exponent_pos a; have nb := stableRationalIdeal_exponent_pos b
  rw [idealNorm_idealPow L (stableRationalIdeal_isAdmissibleIdeal a).1 w.2.1, idealNorm_idealPow L (stableRationalIdeal_isAdmissibleIdeal b).1 w.2.1, Real.log_pow, Real.log_pow]
  unfold logNorm
  push_cast
  field_simp

theorem log_sub_log_le_iff {P Q c : ℝ} (hP : 0 < P) (hQ : 0 < Q) : Real.log P - Real.log Q ≤ c ↔ P ≤ Real.exp c * Q := by
  rw [← Real.log_le_log_iff hP (mul_pos (Real.exp_pos c) hQ), Real.log_mul (Real.exp_pos c).ne' hQ.ne', Real.log_exp]
  constructor <;> intro h <;> linarith

theorem le_log_sub_log_iff {P Q c : ℝ} (hP : 0 < P) (hQ : 0 < Q) : c ≤ Real.log P - Real.log Q ↔ Real.exp c * Q ≤ P := by
  rw [← Real.log_le_log_iff (mul_pos (Real.exp_pos c) hQ) hP, Real.log_mul (Real.exp_pos c).ne' hQ.ne', Real.log_exp]
  constructor <;> intro h <;> linarith

theorem idealNorm_idealPow_pos (L : AlgebraicLemmas vk) (a : StableRationalIdeal A) (n : ℕ) (w : NormalizedTubeSpace A) : 0 < A.idealNorm (idealPow a.1.1 n) w.1 := by
  rw [idealNorm_idealPow L (stableRationalIdeal_isAdmissibleIdeal a).1 w.2.1]; exact pow_pos (idealNorm_pos L (stableRationalIdeal_isAdmissibleIdeal a) w.2.1) _

theorem logNorm_sub_le_iff (L : AlgebraicLemmas vk) (a b : StableRationalIdeal A) (w : NormalizedTubeSpace A) (y : ℝ) : logNorm a w - logNorm b w ≤ y ↔
    A.idealNorm (idealPow a.1.1 b.1.2) w.1 ≤ Real.exp (y * ((a.1.2 * b.1.2 : ℕ) : ℝ)) * A.idealNorm (idealPow b.1.1 a.1.2) w.1 := by
  have hM : (0 : ℝ) < ((a.1.2 * b.1.2 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.mul_pos a.2.2 b.2.2)
  rw [logNorm_sub_eq L, div_le_iff₀ hM]
  exact log_sub_log_le_iff (idealNorm_idealPow_pos L a _ w) (idealNorm_idealPow_pos L b _ w)

theorem le_logNorm_sub_iff (L : AlgebraicLemmas vk) (a b : StableRationalIdeal A) (w : NormalizedTubeSpace A) (y : ℝ) : y ≤ logNorm a w - logNorm b w ↔
    Real.exp (y * ((a.1.2 * b.1.2 : ℕ) : ℝ)) * A.idealNorm (idealPow b.1.1 a.1.2) w.1 ≤ A.idealNorm (idealPow a.1.1 b.1.2) w.1 := by
  have hM : (0 : ℝ) < ((a.1.2 * b.1.2 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.mul_pos a.2.2 b.2.2)
  rw [logNorm_sub_eq L, le_div_iff₀ hM]
  exact le_log_sub_log_iff (idealNorm_idealPow_pos L a _ w) (idealNorm_idealPow_pos L b _ w)

theorem boundsIdealAt_of_idealNorm_eq (L : AlgebraicLemmas vk) (C : LogTaylorCalculus vk) (s : StableModel A) {J₁ J₂ : IdealSheaf vk A.K} (h₁ : A.F.IsAdmissibleIdeal A.variety J₁)
    (h₂ : A.F.IsAdmissibleIdeal A.variety J₂) (e : ∀ z : NormalizedTubeSpace A, A.idealNorm J₁ z.1 = A.idealNorm J₂ z.1) (w : NormalizedTubeSpace A) :
    A.BoundsIdealAt s.1 J₁ w.1 → A.BoundsIdealAt s.1 J₂ w.1 := by
  intro h
  have gd := (C.see.ops A s.1 J₁ J₁ (stableModel_isAdmissibleIdeal s) h₁ h₁ w.1 w.2.1).2.2.2.2.1 h
  obtain ⟨η, hη, he⟩ := C.see.gauss A s.1 (stableModel_isAdmissibleIdeal s) w.1 w.2 gd
  refine (he J₂ h₂).2 ?_
  rw [← e ⟨η, hη⟩, ← e w]
  exact (he J₁ h₁).1 h

theorem linearIndependent_natCast_mul {r : ℕ} (c : Fin r → ℕ) (hc : ∀ l, 0 < c l) {f : Fin r → ℝ} (h : LinearIndependent ℚ f) :
    LinearIndependent ℚ (fun l => (c l : ℝ) * f l) := by
  have := h.units_smul (fun l => Units.mk0 (c l : ℚ) (Nat.cast_ne_zero.2 (hc l).ne'))
  convert this using 1
  funext l
  simp [Units.smul_def, Rat.smul_def]

def uniqueSdiffOfOneVariable {S T : Finset VariableIndex} {v : VariableIndex} (hv : v ∈ T) (hvS : v ∉ S) (hT : ∀ x ∈ T, x ∈ S ∨ x = v) :
    Unique ↥(T \ S) where
  default := ⟨v, Finset.mem_sdiff.2 ⟨hv, hvS⟩⟩
  uniq a := Subtype.ext (by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 a.2
    rcases hT _ h1 with h | h
    · exact absurd h h2
    · exact h)

theorem natCast_bound_eq (v : VariableIndex) : ((variableBoundExponent v : ℕ) : ℝ) = ValuationSpaceFamilies.variableBound v := by
  cases v <;> simp [variableBoundExponent, ValuationSpaceFamilies.variableBound]

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogNorm
