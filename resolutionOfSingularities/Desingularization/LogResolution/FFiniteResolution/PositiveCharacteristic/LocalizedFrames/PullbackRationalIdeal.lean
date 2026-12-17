import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.TubeRestriction
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Submodule
open Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables (Variable)
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TubeGluing
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem idealNorm_principalIdeal (L : CommutativeAlgebraHypotheses k) {A : LocalizedFrame k} {f : A.K} (hf : ∀ R ∈ A.space, f ∈ monomials A.F.π R) {w : A.Point}
    (hw : w ∈ A.F.tube A.space) : A.idealNorm (principalIdeal f) w = w.v f := by
  obtain ⟨R, hR, c⟩ := hw.2.2
  obtain ⟨⟨g, hg, e⟩, -⟩ := L.valuation_point.norm (J := principalIdeal f) A.F.var hR c (Set.finite_singleton f)
    (Set.singleton_nonempty f) (Set.singleton_subset_iff.2 (hf R hR).1) rfl
  rw [Set.mem_singleton_iff.1 hg] at e
  exact e

def pullbackRationalIdeal (Fm : FamilyProperties k) (Y : CubeSystem k) {S T : Finset Variable} (h : S ⊆ T) (J : StableRationalIdeal (Y.A S)) : StableRationalIdeal (Y.A T) :=
  ⟨(pullbackIdeal (Y.i h) (Y.A S).space J.1.1, J.1.2), (Fm.cubeProperties _ _ _ _ _ _ (Y.cube h)).2.2.2.1 J.1.1 J.2.1, J.2.2⟩

def pullbackStableIdeal (Fm : FamilyProperties k) (Y : CubeSystem k) {S T : Finset Variable} (h : S ⊆ T) (s : StableIdeal (Y.A S)) : StableIdeal (Y.A T) :=
  ⟨pullbackIdeal (Y.i h) (Y.A S).space s.1, (Fm.cubeProperties _ _ _ _ _ _ (Y.cube h)).2.2.2.1 s.1 s.2⟩

variable (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (Y : CubeSystem k)
include L Fm C

theorem isStable_principalIdeal_variable_and_mem_monomials {S : Finset Variable} (v : Variable) (hv : v ∈ S) :
    (Y.A S).IsStable (principalIdeal (Y.μ v hv)) ∧ ∀ R ∈ (Y.A S).space, Y.μ v hv ∈ monomials (Y.A S).F.π R :=
  (Fm.cubeProperties _ _ _ _ _ _ (Y.cube (Finset.empty_subset S))).2.2.2.2.2.1
    ⟨v, Finset.mem_sdiff.2 ⟨hv, Finset.notMem_empty v⟩⟩

def variableRationalIdeal (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (Y : CubeSystem k) {S : Finset Variable} (v : Variable) (hv : v ∈ S) : StableRationalIdeal (Y.A S) :=
  ⟨(principalIdeal (Y.μ v hv), 1), (isStable_principalIdeal_variable_and_mem_monomials L Fm C Y v hv).1, one_pos⟩

theorem logNorm_variableRationalIdeal {S : Finset Variable} (v : Variable) (hv : v ∈ S) (w : NormalizedTube (Y.A S)) :
    logNorm (variableRationalIdeal L Fm C Y v hv) w = Real.log (w.1.v (Y.μ v hv)) := by
  show Real.log ((Y.A S).idealNorm (principalIdeal (Y.μ v hv)) w.1) / ((1 : ℕ) : ℝ) = _
  rw [idealNorm_principalIdeal L (isStable_principalIdeal_variable_and_mem_monomials L Fm C Y v hv).2 w.2.1]
  simp

theorem logNorm_pullbackRationalIdeal {S T : Finset Variable} (h : S ⊆ T) (a : StableRationalIdeal (Y.A S)) (w : NormalizedTube (Y.A T)) :
    logNorm (pullbackRationalIdeal Fm Y h a) w = logNorm a (restrictPoint Fm Y h w) := by
  show Real.log ((Y.A T).idealNorm (pullbackIdeal (Y.i h) (Y.A S).space a.1.1) w.1) / _ = Real.log ((Y.A S).idealNorm a.1.1 _) / _
  rw [idealNorm_pullbackIdeal_eq_restrictPoint Fm Y h a.1.1 (isAdmissibleIdeal_stableRationalIdeal a).1 w]
  rfl

theorem logNorm_variableRationalIdeal_eq_restrictPoint {S T : Finset Variable} (h : S ⊆ T) (v : Variable) (hv : v ∈ S) (w : NormalizedTube (Y.A T)) :
    logNorm (variableRationalIdeal L Fm C Y v (h hv)) w = logNorm (variableRationalIdeal L Fm C Y v hv) (restrictPoint Fm Y h w) := by
  rw [logNorm_variableRationalIdeal L Fm C, logNorm_variableRationalIdeal L Fm C, ← Y.i_μ h v hv, (isRestriction_restrictPoint Fm Y h w).2]

theorem dominatedLocus_one_subset_variable {S : Finset Variable} (s : StableIdeal (Y.A S)) (v : Variable) (hv : v ∈ S) :
    dominatedLocus s (rationalIdealOne C) ⊆ dominatedLocus s (variableRationalIdeal L Fm C Y v hv) := by
  intro w hw
  have gd := isLogRegularAtCenter_of_mem_dominatedLocus_one L C hw
  obtain ⟨R, c, -⟩ := id gd
  obtain ⟨R₀, X⟩ := exists_hasUniqueCenter L.localResolutionHypotheses w.2.1
  refine C.cn.pr_see (Y.A S).pp (isAdmissibleIdeal_stableIdeal s) (isStable_principalIdeal_variable_and_mem_monomials L Fm C Y v hv).1.1 w.2.1 gd ⟨R, c, Y.μ v hv, ?_⟩
  rw [HasUniqueCenter.pullback_eq_span X c.2 (X.le_of_isCenterInBlowup c)]
  show ((span R (spanIn R₀ {Y.μ v hv}) : Submodule R _) : Set _) = spanIn R {Y.μ v hv}
  unfold spanIn
  rw [span_span_of_le (X.le_of_isCenterInBlowup c)]

theorem preimage_dominatedLocus_subset_pullback {S T : Finset Variable} (h : S ⊆ T) (s : StableIdeal (Y.A S)) (J : StableRationalIdeal (Y.A S)) :
    restrictPoint Fm Y h ⁻¹' dominatedLocus s J ⊆ dominatedLocus (pullbackStableIdeal Fm Y h s) (pullbackRationalIdeal Fm Y h J) := fun u hu =>
  (C.see.up _ _ _ _ _ _ (Y.cube h) s.1 J.1.1 (isAdmissibleIdeal_stableIdeal s) (isAdmissibleIdeal_stableRationalIdeal J) u.1 u.2.1 (restrictPoint Fm Y h u).1
    (isRestriction_restrictPoint Fm Y h u) (isLogRegularAtCenter_of_mem_dominatedLocus L C hu)).2 hu

theorem continuous_logNorm {S : Finset Variable} (J : StableRationalIdeal (Y.A S)) : Continuous (logNorm J) :=
  ((continuous_idealNorm J.1.1 (isCoherentIdeal_and_isCosupportedIn_of_isAdmissibleIdeal (isAdmissibleIdeal_stableRationalIdeal J))).log fun u => (idealNorm_pos L (isAdmissibleIdeal_stableRationalIdeal J) u.2.1).ne').div_const _

omit L Fm C in
noncomputable def toPointwiseCalculus (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (Y : CubeSystem k) : CubeVariables.PointwiseTower.{u} where
  L S := NormalizedTube (Y.A S)
  top _ := inferInstance
  cpt _ := compactSpace_normalizedTube L
  t2 _ := hausdorffSpace_normalizedTube L
  pr h := restrictPoint Fm Y h
  pr_cont h := continuous_restrictPoint Fm Y h
  pr_refl h z := restrictPoint_refl Fm Y h z
  pr_pr h h' z := restrictPoint_restrictPoint Fm Y h h' z
  LogFunctionIndex S := StableRationalIdeal (Y.A S)
  lg := logNorm
  lg_cont J := continuous_logNorm L Fm C Y J
  lg_nonpos := logNorm_nonpos L C
  one _ := rationalIdealOne C
  pi _ := rationalIdealBoundary C
  mul := rationalIdealMul C
  sup := rationalIdealSup C
  pow := rationalIdealPow C
  mu v hv := variableRationalIdeal L Fm C Y v hv
  pull h := pullbackRationalIdeal Fm Y h
  lg_one _ := logNorm_rationalIdealOne L C
  lg_pi _ := logNorm_rationalIdealBoundary L C
  lg_mul := logNorm_rationalIdealMul L C
  lg_sup := logNorm_rationalIdealSup L C
  lg_pow := logNorm_rationalIdealPow L C
  lg_pull h a w := logNorm_pullbackRationalIdeal L Fm C Y h a w
  lg_mu h v hv w := logNorm_variableRationalIdeal_eq_restrictPoint L Fm C Y h v hv w
  Mod S := StableIdeal (Y.A S)
  mod_ne _ := ⟨stableIdealOne C⟩
  idl := toRationalIdeal
  PS := dominatedLocus
  ps_sub := dominatedLocus_subset_one L C
  ps_idl := dominatedLocus_one_subset_toRationalIdeal L C
  ps_pi := dominatedLocus_one_subset_boundary L C
  ps_mu s v hv := dominatedLocus_one_subset_variable L Fm C Y s v hv
  ps_trans := dominatedLocus_trans L C
  ps_mul := dominatedLocus_rationalIdealMul L C
  ps_sup := inter_dominatedLocus_subset_sup L C
  ps_pow := dominatedLocus_rationalIdealPow L C
  ps_loc := mem_dominatedLocus_of_logNorm_eq L C
  up h := pullbackStableIdeal Fm Y h
  idl_up _ _ := rfl
  ps_up h s J := preimage_dominatedLocus_subset_pullback L Fm C Y h s J
  Princ _ _ _ _ := False
  Ext _ _ _ _ _ := False
  Rho t W z := (Y.A _).HasBallRadius t.1 W.1 z.1

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TubeGluing
