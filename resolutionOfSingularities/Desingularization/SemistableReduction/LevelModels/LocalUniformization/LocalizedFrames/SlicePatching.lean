import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.LogNormInequalities
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.UniformizerPowerIdeals
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule
open Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies (VariableIndex)
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogNorm
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]
variable (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (C : LogTaylorCalculus vk) (Y : CubeSystem vk)
include L Fm C

theorem patchingGlue : (toPointwiseModelSystem L Fm C Y).GluingProperty := by
  intro S Cs a b x y s t hxy h1 h2 h3
  have hM : (0 : ℝ) < ((a.1.2 * b.1.2 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.mul_pos a.2.2 b.2.2)
  obtain ⟨I, hI, hw⟩ := pointwiseGluing_of_standingHypotheses L.standing_hypotheses (Y.A S).K (Y.A S).j (Y.A S).F (Y.A S).c (idealPow a.1.1 b.1.2)
    (idealPow b.1.1 a.1.2) s.1 t.1 (Real.exp (x * _)) (Real.exp (y * _)) (Y.A S).pp (isStableIdeal_idealPow C a.2.1 _)
    (isStableIdeal_idealPow C b.2.1 _) s.2 t.2 (Real.exp_pos _) (Real.exp_lt_exp.2 (mul_lt_mul_of_pos_right hxy hM))
  have K : ∀ w : NormalizedTubeSpace (Y.A S), w ∈ Cs → _ := fun w hw' => hw w.1 w.2
    (fun l => have hl := (logNorm_sub_le_iff L a b w y).2 l
      ⟨(boundsIdealAt_idealPow_iff L C a.2.1 b.2.2).2 (h1 w hw' hl).1, (boundsIdealAt_idealPow_iff L C b.2.1 a.2.2).2 (h1 w hw' hl).2⟩)
    (fun l => have hl := (le_logNorm_sub_iff L a b w x).2 l
      ⟨(boundsIdealAt_idealPow_iff L C a.2.1 b.2.2).2 (h2 w hw' hl).1, (boundsIdealAt_idealPow_iff L C b.2.1 a.2.2).2 (h2 w hw' hl).2⟩)
    (fun l l' => h3 w hw' ((le_logNorm_sub_iff L a b w x).2 l') ((logNorm_sub_le_iff L a b w y).2 l))
  exact ⟨⟨I, hI⟩, fun w hw' hl => (K w hw').1 ((logNorm_sub_le_iff L a b w y).1 hl),
    fun w hw' hl => (K w hw').2 ((le_logNorm_sub_iff L a b w x).1 hl)⟩

theorem boundsIdealAt_pullbackIdeal_idealPow {S T : Finset VariableIndex} (h : S ⊆ T) (Ξ : StableModel (Y.A T)) (a : StableRationalIdeal (Y.A S)) {n : ℕ} (hn : 0 < n)
    (u : NormalizedTubeSpace (Y.A T)) : (Y.A T).BoundsIdealAt Ξ.1 (pullbackIdeal (Y.i h) (Y.A S).variety a.1.1) u.1 →
    (Y.A T).BoundsIdealAt Ξ.1 (pullbackIdeal (Y.i h) (Y.A S).variety (idealPow a.1.1 n)) u.1 := by
  intro hs
  have h1 := (boundsIdealAt_idealPow_iff L C (pullbackRationalIdeal Fm Y h a).2.1 hn).2 hs
  have hst := (Fm.cube_properties _ _ _ _ _ _ (Y.cube h)).2.2.2.1 _ (isStableIdeal_idealPow C a.2.1 n)
  refine boundsIdealAt_of_idealNorm_eq L C Ξ (isStableIdeal_idealPow C (pullbackRationalIdeal Fm Y h a).2.1 n).1 hst.1 (fun z => ?_) u h1
  rw [idealNorm_idealPow L (pullbackRationalIdeal Fm Y h a).2.1.1.1 z.2.1]
  show (Y.A T).idealNorm (pullbackIdeal (Y.i h) (Y.A S).variety a.1.1) z.1 ^ n = _
  rw [idealNorm_pullbackIdeal_eq_restrictPoint Fm Y h a.1.1 (stableRationalIdeal_isAdmissibleIdeal a).1 z,
    idealNorm_pullbackIdeal_eq_restrictPoint Fm Y h _ (isStableIdeal_idealPow C a.2.1 n).1.1 z, idealNorm_idealPow L (stableRationalIdeal_isAdmissibleIdeal a).1 (restrictPoint Fm Y h z).2.1]

theorem patchingAlongSlice (h2 : PatchingAlongSliceForAllFrames vk) : (toPointwiseModelSystem L Fm C Y).SlicingProperty := by
  intro S T h v hv hvS hT a b J Ξ s₁ s₂
  letI := uniqueSdiffOfOneVariable hv hvS hT
  obtain ⟨r, hr, H⟩ := h2 (Y.A S) (Y.A T) (Y.i h) ↥(T \ S) (fun a => Y.μ a.1 (Finset.mem_sdiff.1 a.2).1)
    (fun a => variableBoundExponent a.1) (Y.cube h) (idealPow a.1.1 b.1.2) (idealPow b.1.1 a.1.2) J.1.1 s₁.1 s₂.1 (a.1.2 * b.1.2) Ξ.1
    (isStableIdeal_idealPow C a.2.1 _) (isStableIdeal_idealPow C b.2.1 _) J.2.1 s₁.2 s₂.2 (Nat.mul_pos a.2.2 b.2.2) Ξ.2
  refine ⟨⟨r, hr⟩, fun w hlo hhi hov => ?_⟩
  have ov : ∀ (u : (Y.A T).Point) (hu : u ∈ (Y.A T).F.normalizedTube), IsRestriction (Y.i h) u w.1 →
      Real.log (u.v (Y.μ v hv)) = (Real.log ((Y.A S).idealNorm (idealPow a.1.1 b.1.2) w.1) -
        Real.log ((Y.A S).idealNorm (idealPow b.1.1 a.1.2) w.1)) / ((a.1.2 * b.1.2 : ℕ) : ℝ) →
      restrictPoint Fm Y h (NormalizedTubeSpace.mk u hu) = w ∧ (toPointwiseModelSystem L Fm C Y).lg ((toPointwiseModelSystem L Fm C Y).mu v hv) (NormalizedTubeSpace.mk u hu) =
        (toPointwiseModelSystem L Fm C Y).lg a w - (toPointwiseModelSystem L Fm C Y).lg b w := fun u hu hr e =>
    ⟨restrictPoint_eq_of_isRestriction Fm Y h (NormalizedTubeSpace.mk u hu) hr, by
      show logNorm (variableRationalIdeal L Fm C Y v hv) (NormalizedTubeSpace.mk u hu) = logNorm a w - logNorm b w
      rw [logNorm_variableRationalIdeal L Fm C Y, logNorm_sub_eq L a b w]; exact e⟩
  have R := H w.1 w.2 (by rw [← natCast_bound_eq v, ← logNorm_sub_eq L a b w] at *; exact hlo.le)
    (by rw [← logNorm_sub_eq L a b w]; exact hhi.le)
    (fun u ⟨hu, hr, e⟩ => by
      obtain ⟨p, q⟩ := ov u hu hr e
      obtain ⟨o1, o2, o3⟩ := hov (NormalizedTubeSpace.mk u hu) p q
      exact ⟨boundsIdealAt_pullbackIdeal_idealPow L Fm C Y h Ξ a b.2.2 (NormalizedTubeSpace.mk u hu) o1, boundsIdealAt_pullbackIdeal_idealPow L Fm C Y h Ξ b a.2.2 (NormalizedTubeSpace.mk u hu) o2, o3⟩)
  refine ⟨R.1, fun s hs hsa hsb hsE => R.2 s.1
    (hs.elim (fun e => Or.inl (congrArg Subtype.val e)) (fun e => Or.inr (congrArg Subtype.val e)))
    ((boundsIdealAt_idealPow_iff L C a.2.1 b.2.2).2 hsa) ((boundsIdealAt_idealPow_iff L C b.2.1 a.2.2).2 hsb) (fun u ⟨hu, hr, e⟩ => ?_)⟩
  obtain ⟨p, q⟩ := ov u hu hr e
  exact hsE (NormalizedTubeSpace.mk u hu) p q

theorem abhyankarInequality (h1 : AbhyankarInequalityForAllFrames vk) : (toPointwiseModelSystem L Fm C Y).RationalRankLE ((Y.A ∅).degreeZeroTrdeg + (Y.A ∅).rank + 1) := by
  intro w r f hli
  refine h1 (Y.A ∅) w.1 w.2 r (fun l => idealPow (f l).1.1.1 (f l).2.1.2) (fun l => idealPow (f l).2.1.1 (f l).1.1.2)
    (fun l => ⟨isStableIdeal_idealPow C (f l).1.2.1 _, isStableIdeal_idealPow C (f l).2.2.1 _⟩) ?_
  have e : (fun l => (Y.A ∅).logNorm (idealPow (f l).1.1.1 (f l).2.1.2) w.1 - (Y.A ∅).logNorm (idealPow (f l).2.1.1 (f l).1.1.2) w.1) =
      fun l => (((f l).1.1.2 * (f l).2.1.2 : ℕ) : ℝ) * (logNorm (f l).1 w - logNorm (f l).2 w) := by
    funext l
    rw [logNorm_sub_eq L (f l).1 (f l).2 w]
    have : (0 : ℝ) < (((f l).1.1.2 * (f l).2.1.2 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.mul_pos (f l).1.2.2 (f l).2.2.2)
    field_simp
  rw [e]
  exact linearIndependent_natCast_mul _ (fun l => Nat.mul_pos (f l).1.2.2 (f l).2.2.2) hli

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogNorm
