import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.GluedFrameLogBounds
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.GluedModel
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Submodule
open Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables (Variable)
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TubeGluing
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
variable (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (Y : CubeSystem k)
include L Fm C

theorem principalGlue_gluedPoints : (toPointwiseCalculus L Fm C Y).GluingProperty := by
  intro S Cs a b x y s t hxy h1 h2 h3
  have hM : (0 : ℝ) < ((a.1.2 * b.1.2 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.mul_pos a.2.2 b.2.2)
  obtain ⟨I, hI, hw⟩ := existsGluedModel_of_localResolutionHypotheses L.localResolutionHypotheses (Y.A S).K (Y.A S).j (Y.A S).F (Y.A S).c (powIdeal a.1.1 b.1.2)
    (powIdeal b.1.1 a.1.2) s.1 t.1 (Real.exp (x * _)) (Real.exp (y * _)) (Y.A S).pp (isStable_powIdeal C a.2.1 _)
    (isStable_powIdeal C b.2.1 _) s.2 t.2 (Real.exp_pos _) (Real.exp_lt_exp.2 (mul_lt_mul_of_pos_right hxy hM))
  have K : ∀ w : NormalizedTube (Y.A S), w ∈ Cs → _ := fun w hw' => hw w.1 w.2
    (fun l => have hl := (logNorm_sub_le_iff L a b w y).2 l
      ⟨(isDominatedAt_powIdeal_iff L C a.2.1 b.2.2).2 (h1 w hw' hl).1, (isDominatedAt_powIdeal_iff L C b.2.1 a.2.2).2 (h1 w hw' hl).2⟩)
    (fun l => have hl := (le_logNorm_sub_iff L a b w x).2 l
      ⟨(isDominatedAt_powIdeal_iff L C a.2.1 b.2.2).2 (h2 w hw' hl).1, (isDominatedAt_powIdeal_iff L C b.2.1 a.2.2).2 (h2 w hw' hl).2⟩)
    (fun l l' => h3 w hw' ((le_logNorm_sub_iff L a b w x).2 l') ((logNorm_sub_le_iff L a b w y).2 l))
  exact ⟨⟨I, hI⟩, fun w hw' hl => (K w hw').1 ((logNorm_sub_le_iff L a b w y).1 hl),
    fun w hw' hl => (K w hw').2 ((le_logNorm_sub_iff L a b w x).1 hl)⟩

theorem isDominatedAt_pullbackIdeal_powIdeal {S T : Finset Variable} (h : S ⊆ T) (Ξ : StableIdeal (Y.A T)) (a : StableRationalIdeal (Y.A S)) {n : ℕ} (hn : 0 < n)
    (u : NormalizedTube (Y.A T)) : (Y.A T).IsDominatedAt Ξ.1 (pullbackIdeal (Y.i h) (Y.A S).space a.1.1) u.1 →
    (Y.A T).IsDominatedAt Ξ.1 (pullbackIdeal (Y.i h) (Y.A S).space (powIdeal a.1.1 n)) u.1 := by
  intro hs
  have h1 := (isDominatedAt_powIdeal_iff L C (pullbackRationalIdeal Fm Y h a).2.1 hn).2 hs
  have hst := (Fm.cubeProperties _ _ _ _ _ _ (Y.cube h)).2.2.2.1 _ (isStable_powIdeal C a.2.1 n)
  refine isDominatedAt_of_idealNorm_eq L C Ξ (isStable_powIdeal C (pullbackRationalIdeal Fm Y h a).2.1 n).1 hst.1 (fun z => ?_) u h1
  rw [idealNorm_powIdeal L (pullbackRationalIdeal Fm Y h a).2.1.1.1 z.2.1]
  show (Y.A T).idealNorm (pullbackIdeal (Y.i h) (Y.A S).space a.1.1) z.1 ^ n = _
  rw [idealNorm_pullbackIdeal_eq_restrictPoint Fm Y h a.1.1 (isAdmissibleIdeal_stableRationalIdeal a).1 z,
    idealNorm_pullbackIdeal_eq_restrictPoint Fm Y h _ (isStable_powIdeal C a.2.1 n).1.1 z, idealNorm_powIdeal L (isAdmissibleIdeal_stableRationalIdeal a).1 (restrictPoint Fm Y h z).2.1]

theorem principalSlice_gluedPoints (h2 : PrincipalSliceForAll k) : (toPointwiseCalculus L Fm C Y).SliceGluing := by
  intro S T h v hv hvS hT a b J Ξ s₁ s₂
  letI := uniqueSdiffOfSingleVar hv hvS hT
  obtain ⟨r, hr, H⟩ := h2 (Y.A S) (Y.A T) (Y.i h) ↥(T \ S) (fun a => Y.μ a.1 (Finset.mem_sdiff.1 a.2).1)
    (fun a => variableExponent a.1) (Y.cube h) (powIdeal a.1.1 b.1.2) (powIdeal b.1.1 a.1.2) J.1.1 s₁.1 s₂.1 (a.1.2 * b.1.2) Ξ.1
    (isStable_powIdeal C a.2.1 _) (isStable_powIdeal C b.2.1 _) J.2.1 s₁.2 s₂.2 (Nat.mul_pos a.2.2 b.2.2) Ξ.2
  refine ⟨⟨r, hr⟩, fun w hlo hhi hov => ?_⟩
  have ov : ∀ (u : (Y.A T).Point) (hu : u ∈ (Y.A T).F.normalizedTube), IsRestriction (Y.i h) u w.1 →
      Real.log (u.v (Y.μ v hv)) = (Real.log ((Y.A S).idealNorm (powIdeal a.1.1 b.1.2) w.1) -
        Real.log ((Y.A S).idealNorm (powIdeal b.1.1 a.1.2) w.1)) / ((a.1.2 * b.1.2 : ℕ) : ℝ) →
      restrictPoint Fm Y h (NormalizedTube.mk u hu) = w ∧ (toPointwiseCalculus L Fm C Y).lg ((toPointwiseCalculus L Fm C Y).mu v hv) (NormalizedTube.mk u hu) =
        (toPointwiseCalculus L Fm C Y).lg a w - (toPointwiseCalculus L Fm C Y).lg b w := fun u hu hr e =>
    ⟨restrictPoint_eq_of_isRestriction Fm Y h (NormalizedTube.mk u hu) hr, by
      show logNorm (variableRationalIdeal L Fm C Y v hv) (NormalizedTube.mk u hu) = logNorm a w - logNorm b w
      rw [logNorm_variableRationalIdeal L Fm C Y, logNorm_sub_eq L a b w]; exact e⟩
  have R := H w.1 w.2 (by rw [← natCast_bound_eq v, ← logNorm_sub_eq L a b w] at *; exact hlo.le)
    (by rw [← logNorm_sub_eq L a b w]; exact hhi.le)
    (fun u ⟨hu, hr, e⟩ => by
      obtain ⟨p, q⟩ := ov u hu hr e
      obtain ⟨o1, o2, o3⟩ := hov (NormalizedTube.mk u hu) p q
      exact ⟨isDominatedAt_pullbackIdeal_powIdeal L Fm C Y h Ξ a b.2.2 (NormalizedTube.mk u hu) o1,
        isDominatedAt_pullbackIdeal_powIdeal L Fm C Y h Ξ b a.2.2 (NormalizedTube.mk u hu) o2, o3⟩)
  refine ⟨R.1, fun s hs hsa hsb hsE => R.2 s.1
    (hs.elim (fun e => Or.inl (congrArg Subtype.val e)) (fun e => Or.inr (congrArg Subtype.val e)))
    ((isDominatedAt_powIdeal_iff L C a.2.1 b.2.2).2 hsa) ((isDominatedAt_powIdeal_iff L C b.2.1 a.2.2).2 hsb) (fun u ⟨hu, hr, e⟩ => ?_)⟩
  obtain ⟨p, q⟩ := ov u hu hr e
  exact hsE (NormalizedTube.mk u hu) p q

theorem rankLE_gluedPoints (h1 : RankLEForAll k) : (toPointwiseCalculus L Fm C Y).RationalRankLe ((Y.A ∅).effectiveDim + (Y.A ∅).rank) := by
  intro w r f hli
  refine h1 (Y.A ∅) w.1 w.2 r (fun l => powIdeal (f l).1.1.1 (f l).2.1.2) (fun l => powIdeal (f l).2.1.1 (f l).1.1.2)
    (fun l => ⟨isStable_powIdeal C (f l).1.2.1 _, isStable_powIdeal C (f l).2.2.1 _⟩) ?_
  have e : (fun l => (Y.A ∅).logIdealNorm (powIdeal (f l).1.1.1 (f l).2.1.2) w.1 - (Y.A ∅).logIdealNorm (powIdeal (f l).2.1.1 (f l).1.1.2) w.1) =
      fun l => (((f l).1.1.2 * (f l).2.1.2 : ℕ) : ℝ) * (logNorm (f l).1 w - logNorm (f l).2 w) := by
    funext l
    rw [logNorm_sub_eq L (f l).1 (f l).2 w]
    have : (0 : ℝ) < (((f l).1.1.2 * (f l).2.1.2 : ℕ) : ℝ) :=
      Nat.cast_pos.2 (Nat.mul_pos (f l).1.2.2 (f l).2.2.2)
    field_simp
  rw [e]
  exact linearIndependent_natCast_mul _ (fun l => Nat.mul_pos (f l).1.2.2 (f l).2.2.2) hli

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TubeGluing
