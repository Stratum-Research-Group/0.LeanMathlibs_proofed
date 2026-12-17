import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.TubeRestriction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule
open Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies (VariableIndex)
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogNorm
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem idealNorm_principalIdeal_of_isMonomial (L : AlgebraicLemmas vk) {A : LocalizedFrame vk} {f : A.K} (hf : ∀ R ∈ A.variety, f ∈ monomials A.F.π R) {w : A.Point}
    (hw : w ∈ A.F.tube A.variety) : A.idealNorm (principalIdeal f) w = w.v f := by
  obtain ⟨R, hR, c⟩ := hw.2.2
  obtain ⟨⟨g, hg, e⟩, -⟩ := L.valuation_point.norm (J := principalIdeal f) A.F.var hR c (Set.finite_singleton f)
    (Set.singleton_nonempty f) (Set.singleton_subset_iff.2 (hf R hR).1) rfl
  rw [Set.mem_singleton_iff.1 hg] at e
  exact e

def pullbackRationalIdeal (Fm : CubeFamilyProperties vk) (Y : CubeSystem vk) {S T : Finset VariableIndex} (h : S ⊆ T) (J : StableRationalIdeal (Y.A S)) : StableRationalIdeal (Y.A T) :=
  ⟨(pullbackIdeal (Y.i h) (Y.A S).variety J.1.1, J.1.2), (Fm.cube_properties _ _ _ _ _ _ (Y.cube h)).2.2.2.1 J.1.1 J.2.1, J.2.2⟩
def pullbackModel (Fm : CubeFamilyProperties vk) (Y : CubeSystem vk) {S T : Finset VariableIndex} (h : S ⊆ T) (s : StableModel (Y.A S)) : StableModel (Y.A T) :=
  ⟨pullbackIdeal (Y.i h) (Y.A S).variety s.1, (Fm.cube_properties _ _ _ _ _ _ (Y.cube h)).2.2.2.1 s.1 s.2⟩

variable (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (C : LogTaylorCalculus vk) (Y : CubeSystem vk)
include L Fm C

theorem isStableIdeal_and_isMonomial_variable {S : Finset VariableIndex} (v : VariableIndex) (hv : v ∈ S) :
    (Y.A S).IsStableIdeal (principalIdeal (Y.μ v hv)) ∧ ∀ R ∈ (Y.A S).variety, Y.μ v hv ∈ monomials (Y.A S).F.π R :=
  (Fm.cube_properties _ _ _ _ _ _ (Y.cube (Finset.empty_subset S))).2.2.2.2.2.1
    ⟨v, Finset.mem_sdiff.2 ⟨hv, Finset.notMem_empty v⟩⟩

def variableRationalIdeal (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (C : LogTaylorCalculus vk) (Y : CubeSystem vk) {S : Finset VariableIndex} (v : VariableIndex) (hv : v ∈ S) : StableRationalIdeal (Y.A S) :=
  ⟨(principalIdeal (Y.μ v hv), 1), (isStableIdeal_and_isMonomial_variable L Fm C Y v hv).1, one_pos⟩

theorem logNorm_variableRationalIdeal {S : Finset VariableIndex} (v : VariableIndex) (hv : v ∈ S) (w : NormalizedTubeSpace (Y.A S)) :
    logNorm (variableRationalIdeal L Fm C Y v hv) w = Real.log (w.1.v (Y.μ v hv)) := by
  show Real.log ((Y.A S).idealNorm (principalIdeal (Y.μ v hv)) w.1) / ((1 : ℕ) : ℝ) = _
  rw [idealNorm_principalIdeal_of_isMonomial L (isStableIdeal_and_isMonomial_variable L Fm C Y v hv).2 w.2.1]; simp

theorem logNorm_pullback_eq_restrictPoint {S T : Finset VariableIndex} (h : S ⊆ T) (a : StableRationalIdeal (Y.A S)) (w : NormalizedTubeSpace (Y.A T)) :
    logNorm (pullbackRationalIdeal Fm Y h a) w = logNorm a (restrictPoint Fm Y h w) := by
  show Real.log ((Y.A T).idealNorm (pullbackIdeal (Y.i h) (Y.A S).variety a.1.1) w.1) / _ = Real.log ((Y.A S).idealNorm a.1.1 _) / _
  rw [idealNorm_pullbackIdeal_eq_restrictPoint Fm Y h a.1.1 (stableRationalIdeal_isAdmissibleIdeal a).1 w]; rfl

theorem logNorm_variableRationalIdeal_restrictPoint {S T : Finset VariableIndex} (h : S ⊆ T) (v : VariableIndex) (hv : v ∈ S) (w : NormalizedTubeSpace (Y.A T)) :
    logNorm (variableRationalIdeal L Fm C Y v (h hv)) w = logNorm (variableRationalIdeal L Fm C Y v hv) (restrictPoint Fm Y h w) := by
  rw [logNorm_variableRationalIdeal L Fm C, logNorm_variableRationalIdeal L Fm C, ← Y.i_μ h v hv, (isRestriction_restrictPoint Fm Y h w).2]

theorem dominanceLocus_one_subset_variableRationalIdeal {S : Finset VariableIndex} (s : StableModel (Y.A S)) (v : VariableIndex) (hv : v ∈ S) :
    dominanceLocus s (rationalIdealOne C) ⊆ dominanceLocus s (variableRationalIdeal L Fm C Y v hv) := by
  intro w hw
  have gd := hasLogCoordinatesAtCenter_of_mem_dominanceLocus_one L C hw
  obtain ⟨R, c, -⟩ := id gd
  obtain ⟨R₀, X⟩ := exists_hasUniqueCenterIn L.standing_hypotheses w.2.1
  refine C.cn.pr_see (Y.A S).pp (stableModel_isAdmissibleIdeal s) (isStableIdeal_and_isMonomial_variable L Fm C Y v hv).1.1 w.2.1 gd ⟨R, c, Y.μ v hv, ?_⟩
  rw [HasUniqueCenterIn.pullback_eq_span X c.2 (X.le_of_center c)]
  show ((Submodule.span R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R₀ {Y.μ v hv}) : Submodule R _) : Set _) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {Y.μ v hv}
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span
  rw [span_span_of_le (X.le_of_center c)]

theorem preimage_restrictPoint_dominanceLocus_subset {S T : Finset VariableIndex} (h : S ⊆ T) (s : StableModel (Y.A S)) (J : StableRationalIdeal (Y.A S)) :
    restrictPoint Fm Y h ⁻¹' dominanceLocus s J ⊆ dominanceLocus (pullbackModel Fm Y h s) (pullbackRationalIdeal Fm Y h J) := fun u hu =>
  (C.see.up _ _ _ _ _ _ (Y.cube h) s.1 J.1.1 (stableModel_isAdmissibleIdeal s) (stableRationalIdeal_isAdmissibleIdeal J) u.1 u.2.1 (restrictPoint Fm Y h u).1
    (isRestriction_restrictPoint Fm Y h u) (hasLogCoordinatesAtCenter_of_mem_dominanceLocus L C hu)).2 hu

theorem continuous_logNorm {S : Finset VariableIndex} (J : StableRationalIdeal (Y.A S)) : Continuous (logNorm J) :=
  ((continuous_idealNorm J.1.1 (isCoherentIdealSheaf_and_isCosupportedIn (stableRationalIdeal_isAdmissibleIdeal J))).log fun u => (idealNorm_pos L (stableRationalIdeal_isAdmissibleIdeal J) u.2.1).ne').div_const _

omit L Fm C in
noncomputable def toPointwiseModelSystem (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (C : LogTaylorCalculus vk) (Y : CubeSystem vk) : ValuationSpaceFamilies.PointwiseModelSystem.{u} where
  L S := NormalizedTubeSpace (Y.A S)
  top _ := inferInstance
  cpt _ := compactSpace_normalizedTubeSpace L
  t2 _ := normalizedTubeSpace_isHausdorff L
  pr h := restrictPoint Fm Y h
  pr_cont h := continuous_restrictPoint Fm Y h
  pr_refl h z := restrictPoint_self Fm Y h z
  pr_pr h h' z := restrictPoint_restrictPoint Fm Y h h' z
  LogFunctionIndex S := StableRationalIdeal (Y.A S)
  lg := logNorm
  lg_cont J := continuous_logNorm L Fm C Y J
  lg_nonpos := logNorm_nonpos L C
  one _ := rationalIdealOne C
  pi _ := boundaryRationalIdeal C
  mul := rationalIdealMul C
  sup := rationalIdealSup C
  pow := rationalIdealPow C
  mu v hv := variableRationalIdeal L Fm C Y v hv
  pull h := pullbackRationalIdeal Fm Y h
  lg_one _ := logNorm_rationalIdealOne L C
  lg_pi _ := logNorm_boundaryRationalIdeal L C
  lg_mul := logNorm_rationalIdealMul L C
  lg_sup := logNorm_rationalIdealSup L C
  lg_pow := logNorm_rationalIdealPow L C
  lg_pull h a w := logNorm_pullback_eq_restrictPoint L Fm C Y h a w
  lg_mu h v hv w := logNorm_variableRationalIdeal_restrictPoint L Fm C Y h v hv w
  Mod S := StableModel (Y.A S)
  mod_ne _ := ⟨trivialModel C⟩
  idl := toRationalIdeal
  PS := dominanceLocus
  ps_sub := dominanceLocus_subset_one L C
  ps_idl := dominanceLocus_one_subset_toRationalIdeal L C
  ps_pi := dominanceLocus_one_subset_boundaryRationalIdeal L C
  ps_mu s v hv := dominanceLocus_one_subset_variableRationalIdeal L Fm C Y s v hv
  ps_trans := dominanceLocus_trans L C
  ps_mul := dominanceLocus_rationalIdealMul L C
  ps_sup := inter_dominanceLocus_subset_rationalIdealSup L C
  ps_pow := dominanceLocus_rationalIdealPow L C
  ps_loc := mem_dominanceLocus_of_logNorm_eq_on_level_set L C
  up h := pullbackModel Fm Y h
  idl_up _ _ := rfl
  ps_up h s J := preimage_restrictPoint_dominanceLocus_subset L Fm C Y h s J
  Princ _ _ _ _ := False
  Ext _ _ _ _ _ := False
  Rho t W z := (Y.A _).BallRadiusIsMonomialRoot t.1 W.1 z.1

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogNorm
