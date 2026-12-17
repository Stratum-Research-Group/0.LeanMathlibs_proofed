import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LocalDominatingModels.RestrictPoint
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Submodule
open Desingularization.Patching (Variable)
namespace Desingularization.SemistableReduction.Cubes.LogNorm
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem idealNorm_principalIdeal (L : LocalAlgebraInputs k) {A : LocalizedFrame k} {f : A.K} (hf : ∀ R ∈ A.space, f ∈ Desingularization.LogRegularModels.monomials A.F.π R) {w : A.Point}
    (hw : w ∈ A.F.tube A.space) : A.idealNorm (principalIdeal f) w = w.v f := by
  obtain ⟨R, hR, c⟩ := hw.2.2
  obtain ⟨⟨g, hg, e⟩, -⟩ := L.valuation_point.norm (J := principalIdeal f) A.F.var hR c (Set.finite_singleton f)
    (Set.singleton_nonempty f) (Set.singleton_subset_iff.2 (hf R hR).1) rfl
  rw [Set.mem_singleton_iff.1 hg] at e
  exact e

def pullQIdeal (Fm : CubeTorusBallProperties k) (Y : CubeSystem k) {S T : Finset Desingularization.Patching.Variable} (h : S ⊆ T) (J : StableQIdeal (Y.A S)) : StableQIdeal (Y.A T) :=
  ⟨(pullAlong (Y.i h) (Y.A S).space J.1.1, J.1.2), (Fm.cubeProperties _ _ _ _ _ _ (Y.cube h)).2.2.2.1 J.1.1 J.2.1, J.2.2⟩
def pullModel (Fm : CubeTorusBallProperties k) (Y : CubeSystem k) {S T : Finset Desingularization.Patching.Variable} (h : S ⊆ T) (s : StableModel (Y.A S)) : StableModel (Y.A T) :=
  ⟨pullAlong (Y.i h) (Y.A S).space s.1, (Fm.cubeProperties _ _ _ _ _ _ (Y.cube h)).2.2.2.1 s.1 s.2⟩

variable (L : LocalAlgebraInputs k) (Fm : CubeTorusBallProperties k) (C : NormCalculus k) (Y : CubeSystem k)
include L Fm C

theorem isStable_principalIdeal_var_and_mem_monomials {S : Finset Desingularization.Patching.Variable} (v : Desingularization.Patching.Variable) (hv : v ∈ S) :
    (Y.A S).IsStable (principalIdeal (Y.μ v hv)) ∧ ∀ R ∈ (Y.A S).space, Y.μ v hv ∈ Desingularization.LogRegularModels.monomials (Y.A S).F.π R :=
  (Fm.cubeProperties _ _ _ _ _ _ (Y.cube (Finset.empty_subset S))).2.2.2.2.2.1
    ⟨v, Finset.mem_sdiff.2 ⟨hv, Finset.notMem_empty v⟩⟩

def muQIdeal (L : LocalAlgebraInputs k) (Fm : CubeTorusBallProperties k) (C : NormCalculus k) (Y : CubeSystem k) {S : Finset Desingularization.Patching.Variable} (v : Desingularization.Patching.Variable) (hv : v ∈ S) : StableQIdeal (Y.A S) :=
  ⟨(principalIdeal (Y.μ v hv), 1), (isStable_principalIdeal_var_and_mem_monomials L Fm C Y v hv).1, one_pos⟩

theorem logNorm_muQIdeal {S : Finset Desingularization.Patching.Variable} (v : Desingularization.Patching.Variable) (hv : v ∈ S) (w : LocusPoint (Y.A S)) :
    logNorm (muQIdeal L Fm C Y v hv) w = Real.log (w.1.v (Y.μ v hv)) := by
  show Real.log ((Y.A S).idealNorm (principalIdeal (Y.μ v hv)) w.1) / ((1 : ℕ) : ℝ) = _
  rw [idealNorm_principalIdeal L (isStable_principalIdeal_var_and_mem_monomials L Fm C Y v hv).2 w.2.1]; simp

theorem logNorm_pullQIdeal {S T : Finset Desingularization.Patching.Variable} (h : S ⊆ T) (a : StableQIdeal (Y.A S)) (w : LocusPoint (Y.A T)) :
    logNorm (pullQIdeal Fm Y h a) w = logNorm a (restrictPoint Fm Y h w) := by
  show Real.log ((Y.A T).idealNorm (pullAlong (Y.i h) (Y.A S).space a.1.1) w.1) / _ = Real.log ((Y.A S).idealNorm a.1.1 _) / _
  rw [idealNorm_pullAlong_eq_restrictPoint Fm Y h a.1.1 (isAdmissibleIdeal_stableQIdeal a).1 w]; rfl

theorem logNorm_muQIdeal_eq_restrictPoint {S T : Finset Desingularization.Patching.Variable} (h : S ⊆ T) (v : Desingularization.Patching.Variable) (hv : v ∈ S) (w : LocusPoint (Y.A T)) :
    logNorm (muQIdeal L Fm C Y v (h hv)) w = logNorm (muQIdeal L Fm C Y v hv) (restrictPoint Fm Y h w) := by
  rw [logNorm_muQIdeal L Fm C, logNorm_muQIdeal L Fm C, ← Y.i_μ h v hv, (isRestriction_restrictPoint Fm Y h w).2]

theorem dominatedLocus_oneQIdeal_subset_muQIdeal {S : Finset Desingularization.Patching.Variable} (s : StableModel (Y.A S)) (v : Desingularization.Patching.Variable) (hv : v ∈ S) :
    dominatedLocus s (oneQIdeal C) ⊆ dominatedLocus s (muQIdeal L Fm C Y v hv) := by
  intro w hw
  have gd := isGoodAtCenter_of_mem_dominatedLocus_oneQIdeal L C hw
  obtain ⟨R, c, -⟩ := id gd
  obtain ⟨R₀, X⟩ := exists_hasUniqueCenter L.resolutionHypotheses_of_logRegularChartProperties w.2.1
  refine C.cn.pr_see (Y.A S).pp (isAdmissibleIdeal_stableModel s) (isStable_principalIdeal_var_and_mem_monomials L Fm C Y v hv).1.1 w.2.1 gd ⟨R, c, Y.μ v hv, ?_⟩
  rw [IsUniqueCenterInTube.pullback_eq_span X c.2 (X.le_of_isCenterInBlowup c)]
  show ((span R (Desingularization.LogRegularModels.spanIn R₀ {Y.μ v hv}) : Submodule R _) : Set _) = Desingularization.LogRegularModels.spanIn R {Y.μ v hv}
  unfold Desingularization.LogRegularModels.spanIn
  rw [span_coe_span_of_le (X.le_of_isCenterInBlowup c)]

theorem preimage_restrictPoint_dominatedLocus_subset {S T : Finset Desingularization.Patching.Variable} (h : S ⊆ T) (s : StableModel (Y.A S)) (J : StableQIdeal (Y.A S)) :
    restrictPoint Fm Y h ⁻¹' dominatedLocus s J ⊆ dominatedLocus (pullModel Fm Y h s) (pullQIdeal Fm Y h J) := fun u hu =>
  (C.see.up _ _ _ _ _ _ (Y.cube h) s.1 J.1.1 (isAdmissibleIdeal_stableModel s) (isAdmissibleIdeal_stableQIdeal J) u.1 u.2.1 (restrictPoint Fm Y h u).1
    (isRestriction_restrictPoint Fm Y h u) (isGoodAtCenter_of_mem_dominatedLocus L C hu)).2 hu

theorem continuous_logNorm {S : Finset Desingularization.Patching.Variable} (J : StableQIdeal (Y.A S)) : Continuous (logNorm J) :=
  ((continuous_idealNorm J.1.1 (isCoherentIdeal_and_isCosupportedIn (isAdmissibleIdeal_stableQIdeal J))).log fun u => (idealNorm_pos L (isAdmissibleIdeal_stableQIdeal J) u.2.1).ne').div_const _

omit L Fm C in
noncomputable def pointwiseCalculus (L : LocalAlgebraInputs k) (Fm : CubeTorusBallProperties k) (C : NormCalculus k) (Y : CubeSystem k) : Desingularization.Patching.PointwiseModelSystem.{u} where
  L S := LocusPoint (Y.A S)
  top _ := inferInstance
  cpt _ := compactSpace_locusPoint L
  t2 _ := hausdorffSpace_locusPoint L
  pr h := restrictPoint Fm Y h
  pr_cont h := continuous_restrictPoint Fm Y h
  pr_refl h z := restrictPoint_self Fm Y h z
  pr_pr h h' z := restrictPoint_restrictPoint Fm Y h h' z
  LogFunctionIndex S := StableQIdeal (Y.A S)
  lg := logNorm
  lg_cont J := continuous_logNorm L Fm C Y J
  lg_nonpos := logNorm_nonpos L C
  one _ := oneQIdeal C
  pi _ := uniformizerQIdeal C
  mul := mulQIdeal C
  sup := supQIdeal C
  pow := ratPowQIdeal C
  mu v hv := muQIdeal L Fm C Y v hv
  pull h := pullQIdeal Fm Y h
  lg_one _ := logNorm_oneQIdeal L C
  lg_pi _ := logNorm_uniformizerQIdeal L C
  lg_mul := logNorm_mulQIdeal L C
  lg_sup := logNorm_supQIdeal L C
  lg_pow := logNorm_ratPowQIdeal L C
  lg_pull h a w := logNorm_pullQIdeal L Fm C Y h a w
  lg_mu h v hv w := logNorm_muQIdeal_eq_restrictPoint L Fm C Y h v hv w
  Mod S := StableModel (Y.A S)
  mod_ne _ := ⟨trivialModel C⟩
  idl := qIdealOfModel
  PS := dominatedLocus
  ps_sub := dominatedLocus_subset_oneQIdeal L C
  ps_idl := dominatedLocus_oneQIdeal_subset_qIdealOfModel L C
  ps_pi := dominatedLocus_oneQIdeal_subset_uniformizerQIdeal L C
  ps_mu s v hv := dominatedLocus_oneQIdeal_subset_muQIdeal L Fm C Y s v hv
  ps_trans := dominatedLocus_trans L C
  ps_mul := dominatedLocus_mulQIdeal L C
  ps_sup := inter_dominatedLocus_subset_supQIdeal L C
  ps_pow := dominatedLocus_ratPowQIdeal L C
  ps_loc := mem_dominatedLocus_of_logNorm_sub_eq L C
  up h := pullModel Fm Y h
  idl_up _ _ := rfl
  ps_up h s J := preimage_restrictPoint_dominatedLocus_subset L Fm C Y h s J
  Princ _ _ _ _ := False
  Ext _ _ _ _ _ := False
  Rho t W z := (Y.A _).HasTaylorRadiusFormula t.1 W.1 z.1

end Desingularization.SemistableReduction.Cubes.LogNorm
