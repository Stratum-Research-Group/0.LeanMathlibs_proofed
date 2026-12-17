import Desingularization.SemistableReduction.LocalDominatingModels.PatchGluing
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.LogNormInequalities
import Desingularization.FunctorialResolution.BlockChains.Patching.GlueIdealsAcrossOverlap
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Submodule
open Desingularization.Patching (Variable)
namespace Desingularization.SemistableReduction.Cubes.LogNorm
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
variable (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (Y : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystem k)
include L Fm C

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.existsPatchGluing : (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.pointwiseCalculus L Fm C Y).GluingProperty := by
  intro S Cs a b x y s t hxy h1 h2 h3
  have hM : (0 : ℝ) < ((a.1.2 * b.1.2 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.mul_pos a.2.2 b.2.2)
  obtain ⟨I, hI, hw⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.glueIdealsAcrossOverlap L.resolutionHypotheses_of_logRegularChartProperties (Y.A S).K (Y.A S).j (Y.A S).F (Y.A S).c (powIdeal a.1.1 b.1.2)
    (powIdeal b.1.1 a.1.2) s.1 t.1 (Real.exp (x * _)) (Real.exp (y * _)) (Y.A S).pp (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isStable_powIdeal C a.2.1 _)
    (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isStable_powIdeal C b.2.1 _) s.2 t.2 (Real.exp_pos _) (Real.exp_lt_exp.2 (mul_lt_mul_of_pos_right hxy hM))
  have K : ∀ w : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint (Y.A S), w ∈ Cs → _ := fun w hw' => hw w.1 w.2
    (fun l => have hl := (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm_sub_le_iff L a b w y).2 l
      ⟨(_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.modelBoundsTaylorNorm_powIdeal_iff L C a.2.1 b.2.2).2 (h1 w hw' hl).1, (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.modelBoundsTaylorNorm_powIdeal_iff L C b.2.1 a.2.2).2 (h1 w hw' hl).2⟩)
    (fun l => have hl := (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.le_logNorm_sub_iff L a b w x).2 l
      ⟨(_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.modelBoundsTaylorNorm_powIdeal_iff L C a.2.1 b.2.2).2 (h2 w hw' hl).1, (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.modelBoundsTaylorNorm_powIdeal_iff L C b.2.1 a.2.2).2 (h2 w hw' hl).2⟩)
    (fun l l' => h3 w hw' ((_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.le_logNorm_sub_iff L a b w x).2 l') ((_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm_sub_le_iff L a b w y).2 l))
  exact ⟨⟨I, hI⟩, fun w hw' hl => (K w hw').1 ((_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm_sub_le_iff L a b w y).1 hl),
    fun w hw' hl => (K w hw').2 ((_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.le_logNorm_sub_iff L a b w x).1 hl)⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.modelBoundsTaylorNorm_pullAlong_powIdeal {S T : Finset Desingularization.Patching.Variable} (h : S ⊆ T) (Ξ : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableModel (Y.A T)) (a : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableQIdeal (Y.A S)) {n : ℕ} (hn : 0 < n)
    (u : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint (Y.A T)) : (Y.A T).ModelBoundsTaylorNorm Ξ.1 (pullAlong (Y.i h) (Y.A S).space a.1.1) u.1 →
    (Y.A T).ModelBoundsTaylorNorm Ξ.1 (pullAlong (Y.i h) (Y.A S).space (powIdeal a.1.1 n)) u.1 := by
  intro hs
  have h1 := (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.modelBoundsTaylorNorm_powIdeal_iff L C (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.pullQIdeal Fm Y h a).2.1 hn).2 hs
  have hst := (Fm.cubeProperties _ _ _ _ _ _ (Y.cube h)).2.2.2.1 _ (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isStable_powIdeal C a.2.1 n)
  refine _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.modelBoundsTaylorNorm_congr L C Ξ (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isStable_powIdeal C (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.pullQIdeal Fm Y h a).2.1 n).1 hst.1 (fun z => ?_) u h1
  rw [_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.idealNorm_powIdeal L (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.pullQIdeal Fm Y h a).2.1.1.1 z.2.1]
  show (Y.A T).idealNorm (pullAlong (Y.i h) (Y.A S).space a.1.1) z.1 ^ n = _
  rw [_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.idealNorm_pullAlong_eq_restrictPoint Fm Y h a.1.1 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isAdmissibleIdeal_stableQIdeal a).1 z,
    _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.idealNorm_pullAlong_eq_restrictPoint Fm Y h _ (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isStable_powIdeal C a.2.1 n).1.1 z, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.idealNorm_powIdeal L (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isAdmissibleIdeal_stableQIdeal a).1 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.restrictPoint Fm Y h z).2.1]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.existsPatchOnSlice (h2 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsPatchOnSliceForAllFrames k) : (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.pointwiseCalculus L Fm C Y).SliceGluingProperty := by
  intro S T h v hv hvS hT a b J Ξ s₁ s₂
  letI := uniqueSdiff hv hvS hT
  obtain ⟨r, hr, H⟩ := h2 (Y.A S) (Y.A T) (Y.i h) ↥(T \ S) (fun a => Y.μ a.1 (Finset.mem_sdiff.1 a.2).1)
    (fun a => varExponent a.1) (Y.cube h) (powIdeal a.1.1 b.1.2) (powIdeal b.1.1 a.1.2) J.1.1 s₁.1 s₂.1 (a.1.2 * b.1.2) Ξ.1
    (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isStable_powIdeal C a.2.1 _) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isStable_powIdeal C b.2.1 _) J.2.1 s₁.2 s₂.2 (Nat.mul_pos a.2.2 b.2.2) Ξ.2
  refine ⟨⟨r, hr⟩, fun w hlo hhi hov => ?_⟩
  have ov : ∀ (u : (Y.A T).Point) (hu : u ∈ (Y.A T).F.link), IsRestriction (Y.i h) u w.1 →
      Real.log (u.v (Y.μ v hv)) = (Real.log ((Y.A S).idealNorm (powIdeal a.1.1 b.1.2) w.1) -
        Real.log ((Y.A S).idealNorm (powIdeal b.1.1 a.1.2) w.1)) / ((a.1.2 * b.1.2 : ℕ) : ℝ) →
      _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.restrictPoint Fm Y h (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint.mk u hu) = w ∧ (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.pointwiseCalculus L Fm C Y).lg ((_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.pointwiseCalculus L Fm C Y).mu v hv) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint.mk u hu) =
        (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.pointwiseCalculus L Fm C Y).lg a w - (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.pointwiseCalculus L Fm C Y).lg b w := fun u hu hr e =>
    ⟨_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.restrictPoint_eq_of_isRestriction Fm Y h (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint.mk u hu) hr, by
      show _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.muQIdeal L Fm C Y v hv) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint.mk u hu) = _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm a w - _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm b w
      rw [_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm_muQIdeal L Fm C Y, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm_sub_eq L a b w]; exact e⟩
  have R := H w.1 w.2 (by rw [← cast_natBound_eq_bound v, ← _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm_sub_eq L a b w] at *; exact hlo.le)
    (by rw [← _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm_sub_eq L a b w]; exact hhi.le)
    (fun u ⟨hu, hr, e⟩ => by
      obtain ⟨p, q⟩ := ov u hu hr e
      obtain ⟨o1, o2, o3⟩ := hov (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint.mk u hu) p q
      exact ⟨_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.modelBoundsTaylorNorm_pullAlong_powIdeal L Fm C Y h Ξ a b.2.2 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint.mk u hu) o1,
        _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.modelBoundsTaylorNorm_pullAlong_powIdeal L Fm C Y h Ξ b a.2.2 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint.mk u hu) o2, o3⟩)
  refine ⟨R.1, fun s hs hsa hsb hsE => R.2 s.1
    (hs.elim (fun e => Or.inl (congrArg Subtype.val e)) (fun e => Or.inr (congrArg Subtype.val e)))
    ((_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.modelBoundsTaylorNorm_powIdeal_iff L C a.2.1 b.2.2).2 hsa) ((_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.modelBoundsTaylorNorm_powIdeal_iff L C b.2.1 a.2.2).2 hsb) (fun u ⟨hu, hr, e⟩ => ?_)⟩
  obtain ⟨p, q⟩ := ov u hu hr e
  exact hsE (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint.mk u hu) p q

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.abhyankarInequality (h1 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.AbhyankarInequalityForAllFrames k) : (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.pointwiseCalculus L Fm C Y).RationalRankLE ((Y.A ∅).effectiveDim + (Y.A ∅).rank) := by
  intro w r f hli
  refine h1 (Y.A ∅) w.1 w.2 r (fun l => powIdeal (f l).1.1.1 (f l).2.1.2) (fun l => powIdeal (f l).2.1.1 (f l).1.1.2)
    (fun l => ⟨_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isStable_powIdeal C (f l).1.2.1 _, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isStable_powIdeal C (f l).2.2.1 _⟩) ?_
  have e : (fun l => (Y.A ∅).logNorm (powIdeal (f l).1.1.1 (f l).2.1.2) w.1 -
      (Y.A ∅).logNorm (powIdeal (f l).2.1.1 (f l).1.1.2) w.1) =
      fun l => (((f l).1.1.2 * (f l).2.1.2 : ℕ) : ℝ) * (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm (f l).1 w - _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm (f l).2 w) := by
    funext l
    rw [_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm_sub_eq L (f l).1 (f l).2 w]
    have : (0 : ℝ) < (((f l).1.1.2 * (f l).2.1.2 : ℕ) : ℝ) :=
      Nat.cast_pos.2 (Nat.mul_pos (f l).1.2.2 (f l).2.2.2)
    field_simp
  rw [e]
  exact linearIndependent_natCast_mul _ (fun l => Nat.mul_pos (f l).1.2.2 (f l).2.2.2) hli

end Desingularization.SemistableReduction.Cubes.LogNorm
