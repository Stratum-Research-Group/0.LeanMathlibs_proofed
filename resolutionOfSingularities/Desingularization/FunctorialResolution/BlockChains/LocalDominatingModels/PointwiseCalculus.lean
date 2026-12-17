import Desingularization.SemistableReduction.LocalDominatingModels.PointwiseCalculus
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.RestrictPoint
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Submodule
open Desingularization.Patching (Variable)
namespace Desingularization.SemistableReduction.Cubes.LogNorm
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.idealNorm_principalIdeal (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {f : A.K} (hf : ∀ R ∈ A.space, f ∈ Desingularization.LogRegularModels.monomials A.F.π R) {w : A.Point}
    (hw : w ∈ A.F.tube A.space) : A.idealNorm (principalIdeal f) w = w.v f := by
  obtain ⟨R, hR, c⟩ := hw.2.2
  obtain ⟨⟨g, hg, e⟩, -⟩ := L.valuation_point.norm (J := principalIdeal f) A.F.var hR c (Set.finite_singleton f)
    (Set.singleton_nonempty f) (Set.singleton_subset_iff.2 (hf R hR).1) rfl
  rw [Set.mem_singleton_iff.1 hg] at e
  exact e

def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.pullQIdeal (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (Y : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystem k) {S T : Finset Desingularization.Patching.Variable} (h : S ⊆ T) (J : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableQIdeal (Y.A S)) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableQIdeal (Y.A T) :=
  ⟨(pullAlong (Y.i h) (Y.A S).space J.1.1, J.1.2), (Fm.cubeProperties _ _ _ _ _ _ (Y.cube h)).2.2.2.1 J.1.1 J.2.1, J.2.2⟩
def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.pullModel (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (Y : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystem k) {S T : Finset Desingularization.Patching.Variable} (h : S ⊆ T) (s : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableModel (Y.A S)) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableModel (Y.A T) :=
  ⟨pullAlong (Y.i h) (Y.A S).space s.1, (Fm.cubeProperties _ _ _ _ _ _ (Y.cube h)).2.2.2.1 s.1 s.2⟩

variable (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (Y : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystem k)
include L Fm C

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isStable_principalIdeal_var_and_mem_monomials {S : Finset Desingularization.Patching.Variable} (v : Desingularization.Patching.Variable) (hv : v ∈ S) :
    (Y.A S).IsStable (principalIdeal (Y.μ v hv)) ∧ ∀ R ∈ (Y.A S).space, Y.μ v hv ∈ Desingularization.LogRegularModels.monomials (Y.A S).F.π R :=
  (Fm.cubeProperties _ _ _ _ _ _ (Y.cube (Finset.empty_subset S))).2.2.2.2.2.1
    ⟨v, Finset.mem_sdiff.2 ⟨hv, Finset.notMem_empty v⟩⟩

def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.muQIdeal (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (Y : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystem k) {S : Finset Desingularization.Patching.Variable} (v : Desingularization.Patching.Variable) (hv : v ∈ S) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableQIdeal (Y.A S) :=
  ⟨(principalIdeal (Y.μ v hv), 1), (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isStable_principalIdeal_var_and_mem_monomials L Fm C Y v hv).1, one_pos⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm_muQIdeal {S : Finset Desingularization.Patching.Variable} (v : Desingularization.Patching.Variable) (hv : v ∈ S) (w : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint (Y.A S)) :
    _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.muQIdeal L Fm C Y v hv) w = Real.log (w.1.v (Y.μ v hv)) := by
  show Real.log ((Y.A S).idealNorm (principalIdeal (Y.μ v hv)) w.1) / ((1 : ℕ) : ℝ) = _
  rw [_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.idealNorm_principalIdeal L (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isStable_principalIdeal_var_and_mem_monomials L Fm C Y v hv).2 w.2.1]; simp

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm_pullQIdeal {S T : Finset Desingularization.Patching.Variable} (h : S ⊆ T) (a : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableQIdeal (Y.A S)) (w : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint (Y.A T)) :
    _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.pullQIdeal Fm Y h a) w = _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm a (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.restrictPoint Fm Y h w) := by
  show Real.log ((Y.A T).idealNorm (pullAlong (Y.i h) (Y.A S).space a.1.1) w.1) / _ = Real.log ((Y.A S).idealNorm a.1.1 _) / _
  rw [_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.idealNorm_pullAlong_eq_restrictPoint Fm Y h a.1.1 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isAdmissibleIdeal_stableQIdeal a).1 w]; rfl

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm_muQIdeal_eq_restrictPoint {S T : Finset Desingularization.Patching.Variable} (h : S ⊆ T) (v : Desingularization.Patching.Variable) (hv : v ∈ S) (w : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint (Y.A T)) :
    _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.muQIdeal L Fm C Y v (h hv)) w = _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.muQIdeal L Fm C Y v hv) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.restrictPoint Fm Y h w) := by
  rw [_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm_muQIdeal L Fm C, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm_muQIdeal L Fm C, ← Y.i_μ h v hv, (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isRestriction_restrictPoint Fm Y h w).2]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.dominatedLocus_oneQIdeal_subset_muQIdeal {S : Finset Desingularization.Patching.Variable} (s : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableModel (Y.A S)) (v : Desingularization.Patching.Variable) (hv : v ∈ S) :
    _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.dominatedLocus s (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.oneQIdeal C) ⊆ _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.dominatedLocus s (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.muQIdeal L Fm C Y v hv) := by
  intro w hw
  have gd := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isGoodAtCenter_of_mem_dominatedLocus_oneQIdeal L C hw
  obtain ⟨R, c, -⟩ := id gd
  obtain ⟨R₀, X⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.exists_hasUniqueCenter L.resolutionHypotheses_of_logRegularChartProperties w.2.1
  refine C.cn.pr_see (Y.A S).pp (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isAdmissibleIdeal_stableModel s) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isStable_principalIdeal_var_and_mem_monomials L Fm C Y v hv).1.1 w.2.1 gd ⟨R, c, Y.μ v hv, ?_⟩
  rw [IsUniqueCenterInTube.pullback_eq_span X c.2 (X.le_of_isCenterInBlowup c)]
  show ((span R (Desingularization.LogRegularModels.spanIn R₀ {Y.μ v hv}) : Submodule R _) : Set _) = Desingularization.LogRegularModels.spanIn R {Y.μ v hv}
  unfold Desingularization.LogRegularModels.spanIn
  rw [span_coe_span_of_le (X.le_of_isCenterInBlowup c)]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.preimage_restrictPoint_dominatedLocus_subset {S T : Finset Desingularization.Patching.Variable} (h : S ⊆ T) (s : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableModel (Y.A S)) (J : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableQIdeal (Y.A S)) :
    _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.restrictPoint Fm Y h ⁻¹' _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.dominatedLocus s J ⊆ _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.dominatedLocus (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.pullModel Fm Y h s) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.pullQIdeal Fm Y h J) := fun u hu =>
  (C.see.up _ _ _ _ _ _ (Y.cube h) s.1 J.1.1 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isAdmissibleIdeal_stableModel s) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isAdmissibleIdeal_stableQIdeal J) u.1 u.2.1 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.restrictPoint Fm Y h u).1
    (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isRestriction_restrictPoint Fm Y h u) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isGoodAtCenter_of_mem_dominatedLocus L C hu)).2 hu

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.continuous_logNorm {S : Finset Desingularization.Patching.Variable} (J : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableQIdeal (Y.A S)) : Continuous (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm J) :=
  ((_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.continuous_idealNorm J.1.1 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isCoherentIdeal_and_isCosupportedIn (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isAdmissibleIdeal_stableQIdeal J))).log fun u => (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.idealNorm_pos L (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isAdmissibleIdeal_stableQIdeal J) u.2.1).ne').div_const _

omit L Fm C in
noncomputable def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.pointwiseCalculus (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (Y : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystem k) : Desingularization.Patching.PointwiseModelSystem.{u} where
  L S := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint (Y.A S)
  top _ := inferInstance
  cpt _ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.compactSpace_locusPoint L
  t2 _ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.hausdorffSpace_locusPoint L
  pr h := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.restrictPoint Fm Y h
  pr_cont h := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.continuous_restrictPoint Fm Y h
  pr_refl h z := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.restrictPoint_self Fm Y h z
  pr_pr h h' z := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.restrictPoint_restrictPoint Fm Y h h' z
  LogFunctionIndex S := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableQIdeal (Y.A S)
  lg := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm
  lg_cont J := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.continuous_logNorm L Fm C Y J
  lg_nonpos := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm_nonpos L C
  one _ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.oneQIdeal C
  pi _ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.uniformizerQIdeal C
  mul := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.mulQIdeal C
  sup := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.supQIdeal C
  pow := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.ratPowQIdeal C
  mu v hv := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.muQIdeal L Fm C Y v hv
  pull h := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.pullQIdeal Fm Y h
  lg_one _ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm_oneQIdeal L C
  lg_pi _ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm_uniformizerQIdeal L C
  lg_mul := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm_mulQIdeal L C
  lg_sup := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm_supQIdeal L C
  lg_pow := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm_ratPowQIdeal L C
  lg_pull h a w := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm_pullQIdeal L Fm C Y h a w
  lg_mu h v hv w := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm_muQIdeal_eq_restrictPoint L Fm C Y h v hv w
  Mod S := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableModel (Y.A S)
  mod_ne _ := ⟨_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.trivialModel C⟩
  idl := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.qIdealOfModel
  PS := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.dominatedLocus
  ps_sub := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.dominatedLocus_subset_oneQIdeal L C
  ps_idl := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.dominatedLocus_oneQIdeal_subset_qIdealOfModel L C
  ps_pi := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.dominatedLocus_oneQIdeal_subset_uniformizerQIdeal L C
  ps_mu s v hv := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.dominatedLocus_oneQIdeal_subset_muQIdeal L Fm C Y s v hv
  ps_trans := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.dominatedLocus_trans L C
  ps_mul := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.dominatedLocus_mulQIdeal L C
  ps_sup := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.inter_dominatedLocus_subset_supQIdeal L C
  ps_pow := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.dominatedLocus_ratPowQIdeal L C
  ps_loc := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.mem_dominatedLocus_of_logNorm_sub_eq L C
  up h := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.pullModel Fm Y h
  idl_up _ _ := rfl
  ps_up h s J := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.preimage_restrictPoint_dominatedLocus_subset L Fm C Y h s J
  Princ _ _ _ _ := False
  Ext _ _ _ _ _ := False
  Rho t W z := (Y.A _).HasTaylorRadiusFormula t.1 W.1 z.1

end Desingularization.SemistableReduction.Cubes.LogNorm
