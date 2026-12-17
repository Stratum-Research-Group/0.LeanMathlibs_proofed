import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.GluedFrameDimension
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RadiusFunction
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Submodule
open Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables (Variable)
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TubeGluing
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

section
variable (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (h0 : HasCodimLEEffectiveDimAddRank k) (n : ℕ)

theorem lower_frame_of_lower_glued (hS : ExistsCubeSystem k) (Y : (boundedDimSystems L Fm C h0 n).Fr) {m : ℕ} (H : (boundedDimSystems L Fm C h0 n).RelativeExtensionInLowerCodim Y m) (S : Finset Variable) :
    (Y.1.A S).ResolvedInLowerCodim m := by
  intro B m' hBn hm hBc
  obtain ⟨Y', e⟩ := hS B
  have hn' : (Y'.A ∅).effectiveDim ≤ n := by rw [e, hBn, effectiveDim_frame_eq Fm]; exact Y.2
  have := relativeResolution_frame_empty_of_glued L Fm C h0 n ⟨Y', hn'⟩ (H ⟨Y', hn'⟩ m'
    (by show (Y'.A ∅).effectiveDim = (Y.1.A ∅).effectiveDim; rw [e, hBn, effectiveDim_frame_eq Fm]) hm (by show (Y'.A ∅).HasCodimLE m'; rw [e]; exact hBc))
  exact e ▸ this

theorem smaller_frame_of_smaller_glued (hS : ExistsCubeSystem k) (Y : (boundedDimSystems L Fm C h0 n).Fr) {m : ℕ} (H : (boundedDimSystems L Fm C h0 n).RelativeExtensionForSmallerInvariants Y m)
    (S : Finset Variable) : (Y.1.A S).ResolvedForSmaller m S.card := by
  intro B hB
  obtain ⟨Y', e⟩ := hS B
  rw [effectiveDim_frame_eq Fm, rank_frame_eq_add_card Fm] at hB
  have hY := Y.2
  have hn' : (Y'.A ∅).effectiveDim ≤ n := by
    rw [e]; rcases hB with h | ⟨h, -⟩ <;> omega
  have := relativeResolution_frame_empty_of_glued L Fm C h0 n ⟨Y', hn'⟩ (H ⟨Y', hn'⟩ (by
    show (Y'.A ∅).effectiveDim < (Y.1.A ∅).effectiveDim ∨ ((Y'.A ∅).effectiveDim = (Y.1.A ∅).effectiveDim ∧ (Y'.A ∅).rank + 1 < (Y.1.A ∅).rank ∧ (Y'.A ∅).HasCodimLE m)
    rw [e]
    rcases hB with h | ⟨h1, h2, h3⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, by omega, h3⟩))
  exact e ▸ this
end

variable {A : LocalizedFrame k}

theorem logNorm_sub_eq (L : CommutativeAlgebraHypotheses k) (a b : StableRationalIdeal A) (w : NormalizedTube A) : logNorm a w - logNorm b w =
    (Real.log (A.idealNorm (powIdeal a.1.1 b.1.2) w.1) - Real.log (A.idealNorm (powIdeal b.1.1 a.1.2) w.1)) / ((a.1.2 * b.1.2 : ℕ) : ℝ) := by
  have na := stableRationalIdeal_exponent_pos a; have nb := stableRationalIdeal_exponent_pos b
  rw [idealNorm_powIdeal L (isAdmissibleIdeal_stableRationalIdeal a).1 w.2.1, idealNorm_powIdeal L (isAdmissibleIdeal_stableRationalIdeal b).1 w.2.1, Real.log_pow, Real.log_pow]
  unfold logNorm
  push_cast
  field_simp

theorem log_sub_log_le_iff {P Q c : ℝ} (hP : 0 < P) (hQ : 0 < Q) : Real.log P - Real.log Q ≤ c ↔ P ≤ Real.exp c * Q := by
  rw [← Real.log_le_log_iff hP (mul_pos (Real.exp_pos c) hQ), Real.log_mul (Real.exp_pos c).ne' hQ.ne', Real.log_exp]
  constructor <;> intro h <;> linarith

theorem le_log_sub_log_iff {P Q c : ℝ} (hP : 0 < P) (hQ : 0 < Q) : c ≤ Real.log P - Real.log Q ↔ Real.exp c * Q ≤ P := by
  rw [← Real.log_le_log_iff (mul_pos (Real.exp_pos c) hQ) hP, Real.log_mul (Real.exp_pos c).ne' hQ.ne', Real.log_exp]
  constructor <;> intro h <;> linarith

theorem idealNorm_powIdeal_pos (L : CommutativeAlgebraHypotheses k) (a : StableRationalIdeal A) (n : ℕ) (w : NormalizedTube A) : 0 < A.idealNorm (powIdeal a.1.1 n) w.1 := by
  rw [idealNorm_powIdeal L (isAdmissibleIdeal_stableRationalIdeal a).1 w.2.1]; exact pow_pos (idealNorm_pos L (isAdmissibleIdeal_stableRationalIdeal a) w.2.1) _

theorem logNorm_sub_le_iff (L : CommutativeAlgebraHypotheses k) (a b : StableRationalIdeal A) (w : NormalizedTube A) (y : ℝ) : logNorm a w - logNorm b w ≤ y ↔
    A.idealNorm (powIdeal a.1.1 b.1.2) w.1 ≤ Real.exp (y * ((a.1.2 * b.1.2 : ℕ) : ℝ)) * A.idealNorm (powIdeal b.1.1 a.1.2) w.1 := by
  have hM : (0 : ℝ) < ((a.1.2 * b.1.2 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.mul_pos a.2.2 b.2.2)
  rw [logNorm_sub_eq L, div_le_iff₀ hM]
  exact log_sub_log_le_iff (idealNorm_powIdeal_pos L a _ w) (idealNorm_powIdeal_pos L b _ w)

theorem le_logNorm_sub_iff (L : CommutativeAlgebraHypotheses k) (a b : StableRationalIdeal A) (w : NormalizedTube A) (y : ℝ) : y ≤ logNorm a w - logNorm b w ↔
    Real.exp (y * ((a.1.2 * b.1.2 : ℕ) : ℝ)) * A.idealNorm (powIdeal b.1.1 a.1.2) w.1 ≤ A.idealNorm (powIdeal a.1.1 b.1.2) w.1 := by
  have hM : (0 : ℝ) < ((a.1.2 * b.1.2 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.mul_pos a.2.2 b.2.2)
  rw [logNorm_sub_eq L, le_div_iff₀ hM]
  exact le_log_sub_log_iff (idealNorm_powIdeal_pos L a _ w) (idealNorm_powIdeal_pos L b _ w)

theorem isDominatedAt_of_idealNorm_eq (L : CommutativeAlgebraHypotheses k) (C : OrderCalculus k) (s : StableIdeal A) {J₁ J₂ : IdealSheaf k A.K} (h₁ : A.F.IsAdmissibleIdeal A.space J₁)
    (h₂ : A.F.IsAdmissibleIdeal A.space J₂) (e : ∀ z : NormalizedTube A, A.idealNorm J₁ z.1 = A.idealNorm J₂ z.1) (w : NormalizedTube A) :
    A.IsDominatedAt s.1 J₁ w.1 → A.IsDominatedAt s.1 J₂ w.1 := by
  intro h
  have gd := (C.see.ops A s.1 J₁ J₁ (isAdmissibleIdeal_stableIdeal s) h₁ h₁ w.1 w.2.1).2.2.2.2.1 h
  obtain ⟨η, hη, he⟩ := C.see.gauss A s.1 (isAdmissibleIdeal_stableIdeal s) w.1 w.2 gd
  refine (he J₂ h₂).2 ?_
  rw [← e ⟨η, hη⟩, ← e w]
  exact (he J₁ h₁).1 h

theorem linearIndependent_natCast_mul {r : ℕ} (c : Fin r → ℕ) (hc : ∀ l, 0 < c l) {f : Fin r → ℝ} (h : LinearIndependent ℚ f) :
    LinearIndependent ℚ (fun l => (c l : ℝ) * f l) := by
  have := h.units_smul (fun l => Units.mk0 (c l : ℚ) (Nat.cast_ne_zero.2 (hc l).ne'))
  convert this using 1
  funext l
  simp [Units.smul_def, Rat.smul_def]

def uniqueSdiffOfSingleVar {S T : Finset Variable} {v : Variable} (hv : v ∈ T) (hvS : v ∉ S) (hT : ∀ x ∈ T, x ∈ S ∨ x = v) :
    Unique ↥(T \ S) where
  default := ⟨v, Finset.mem_sdiff.2 ⟨hv, hvS⟩⟩
  uniq a := Subtype.ext (by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 a.2
    rcases hT _ h1 with h | h
    · exact absurd h h2
    · exact h)

theorem natCast_bound_eq (v : Variable) : ((variableExponent v : ℕ) : ℝ) = CubeVariables.logBound v := by
  cases v <;> simp [variableExponent, CubeVariables.logBound]

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TubeGluing
