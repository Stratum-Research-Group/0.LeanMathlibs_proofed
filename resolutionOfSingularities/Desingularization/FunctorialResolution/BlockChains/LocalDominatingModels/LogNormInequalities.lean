import Desingularization.SemistableReduction.LocalDominatingModels.LogNormInequalities
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.GermFamily
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.PointwiseOrderReduction
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Submodule
open Desingularization.Patching (Variable)
namespace Desingularization.SemistableReduction.Cubes.LogNorm
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

section
variable (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (h0 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CodimLeDimAddRank k) (n : ℕ)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.lower_frame_of_lower (hS : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsCubeSystem k) (Y : (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.germFamilyOfDimLE L Fm C h0 n).Fr) {m : ℕ} (H : (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.germFamilyOfDimLE L Fm C h0 n).WeakRelativeExtensionBelowCodim Y m) (S : Finset Desingularization.Patching.Variable) :
    (Y.1.A S).ExistsIdealSeeingOfLowerCodim m := by
  intro B m' hBn hm hBc
  obtain ⟨Y', e⟩ := hS B
  have hn' : (Y'.A ∅).effectiveDim ≤ n := by
    rw [e, hBn, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.dim_frame_eq_dim_frame_empty Fm]
    exact Y.2
  have key := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.localRefinement_frame_empty L Fm C h0 n ⟨Y', hn'⟩ (H ⟨Y', hn'⟩ m'
    (by show (Y'.A ∅).effectiveDim = (Y.1.A ∅).effectiveDim; rw [e, hBn, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.dim_frame_eq_dim_frame_empty Fm]) hm
    (by show (Y'.A ∅).CodimLE m'; rw [e]; exact hBc))
  exact e ▸ key

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.smaller_frame_of_smaller (hS : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsCubeSystem k) (Y : (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.germFamilyOfDimLE L Fm C h0 n).Fr) {m : ℕ} (H : (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.germFamilyOfDimLE L Fm C h0 n).WeakRelativeExtensionLexSmaller Y m)
    (S : Finset Desingularization.Patching.Variable) : (Y.1.A S).ExistsIdealSeeingOfSmaller m S.card := by
  intro B hB
  obtain ⟨Y', e⟩ := hS B
  rw [_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.dim_frame_eq_dim_frame_empty Fm, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.rank_frame_eq_rank_frame_empty_add_card Fm] at hB
  have hY := Y.2
  have hn' : (Y'.A ∅).effectiveDim ≤ n := by
    rw [e]
    rcases hB with h | ⟨h, -⟩ <;> omega
  have key := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.localRefinement_frame_empty L Fm C h0 n ⟨Y', hn'⟩ (H ⟨Y', hn'⟩ (by
    show (Y'.A ∅).effectiveDim < (Y.1.A ∅).effectiveDim ∨
      ((Y'.A ∅).effectiveDim = (Y.1.A ∅).effectiveDim ∧ (Y'.A ∅).rank < (Y.1.A ∅).rank ∧ (Y'.A ∅).CodimLE m)
    rw [e]
    rcases hB with h | ⟨h1, h2, h3⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, by omega, h3⟩))
  exact e ▸ key
end

variable {A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm_sub_eq (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (a b : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableQIdeal A) (w : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint A) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm a w - _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm b w =
    (Real.log (A.idealNorm (powIdeal a.1.1 b.1.2) w.1) - Real.log (A.idealNorm (powIdeal b.1.1 a.1.2) w.1)) / ((a.1.2 * b.1.2 : ℕ) : ℝ) := by
  have na := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.stableQIdeal_denom_pos a
  have nb := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.stableQIdeal_denom_pos b
  rw [_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.idealNorm_powIdeal L (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isAdmissibleIdeal_stableQIdeal a).1 w.2.1, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.idealNorm_powIdeal L (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isAdmissibleIdeal_stableQIdeal b).1 w.2.1, Real.log_pow, Real.log_pow]
  unfold _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm
  push_cast
  field_simp

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.idealNorm_powIdeal_pos (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (a : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableQIdeal A) (n : ℕ) (w : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint A) : 0 < A.idealNorm (powIdeal a.1.1 n) w.1 := by
  rw [_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.idealNorm_powIdeal L (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isAdmissibleIdeal_stableQIdeal a).1 w.2.1]
  exact pow_pos (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.idealNorm_pos L (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isAdmissibleIdeal_stableQIdeal a) w.2.1) _

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm_sub_le_iff (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (a b : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableQIdeal A) (w : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint A) (y : ℝ) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm a w - _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm b w ≤ y ↔
    A.idealNorm (powIdeal a.1.1 b.1.2) w.1 ≤ Real.exp (y * ((a.1.2 * b.1.2 : ℕ) : ℝ)) * A.idealNorm (powIdeal b.1.1 a.1.2) w.1 := by
  have hM : (0 : ℝ) < ((a.1.2 * b.1.2 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.mul_pos a.2.2 b.2.2)
  rw [_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm_sub_eq L, div_le_iff₀ hM]
  exact log_sub_log_le_iff (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.idealNorm_powIdeal_pos L a _ w) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.idealNorm_powIdeal_pos L b _ w)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.le_logNorm_sub_iff (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (a b : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableQIdeal A) (w : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint A) (y : ℝ) : y ≤ _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm a w - _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm b w ↔
    Real.exp (y * ((a.1.2 * b.1.2 : ℕ) : ℝ)) * A.idealNorm (powIdeal b.1.1 a.1.2) w.1 ≤ A.idealNorm (powIdeal a.1.1 b.1.2) w.1 := by
  have hM : (0 : ℝ) < ((a.1.2 * b.1.2 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.mul_pos a.2.2 b.2.2)
  rw [_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm_sub_eq L, le_div_iff₀ hM]
  exact le_log_sub_log_iff (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.idealNorm_powIdeal_pos L a _ w) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.idealNorm_powIdeal_pos L b _ w)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.modelBoundsTaylorNorm_congr (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (s : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableModel A) {J₁ J₂ : Desingularization.LogRegularModels.IdealSheaf k A.K} (h₁ : A.F.IsAdmissibleIdeal A.space J₁)
    (h₂ : A.F.IsAdmissibleIdeal A.space J₂) (e : ∀ z : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint A, A.idealNorm J₁ z.1 = A.idealNorm J₂ z.1) (w : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint A) :
    A.ModelBoundsTaylorNorm s.1 J₁ w.1 → A.ModelBoundsTaylorNorm s.1 J₂ w.1 := by
  intro h
  have gd := (C.see.ops A s.1 J₁ J₁ (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isAdmissibleIdeal_stableModel s) h₁ h₁ w.1 w.2.1).2.2.2.2.1 h
  obtain ⟨η, hη, he⟩ := C.see.gauss A s.1 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isAdmissibleIdeal_stableModel s) w.1 w.2 gd
  refine (he J₂ h₂).2 ?_
  rw [← e ⟨η, hη⟩, ← e w]
  exact (he J₁ h₁).1 h

end Desingularization.SemistableReduction.Cubes.LogNorm
