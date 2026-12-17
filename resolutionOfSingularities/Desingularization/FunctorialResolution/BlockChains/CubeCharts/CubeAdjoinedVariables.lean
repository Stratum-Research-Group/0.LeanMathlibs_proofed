import Desingularization.SemistableReduction.CubeCharts.CubeAdjoinedVariables
import Desingularization.FunctorialResolution.BlockChains.CubeCharts.CubeGaussPoints
open scoped BigOperators
namespace Desingularization.SemistableReduction.CubeTranslations.AdjoinedVariables
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.AdjoinedVariables.cubeHypotheses_of_forall_modelBoundsTaylorNorm_near (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hFL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (hFC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (hG : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints k)
    (hGaussPointUnique : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.GaussPointUnique k) (hGaussPointSeparation : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.GaussPointSeparation k) (Y : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystem k) (i : ℕ) (w : (Y.A ∅).Point)
    (Ξ : Desingularization.LogRegularModels.IdealSheaf k (Y.A (Desingularization.Patching.cubeVariables i)).K) (J₀ : Desingularization.LogRegularModels.IdealSheaf k (Y.A ∅).K) (Q : Set (↥(Desingularization.Patching.cubeVariables i) → ℝ))
    (hw : w ∈ (Y.A ∅).F.link) (hΞ : (Y.A _).IsStable Ξ) (hJ : (Y.A _).IsStable J₀) (hQc : IsCompact Q) (hQn : Q.Nonempty)
    (hQr : ∀ r ∈ Q, ∀ v, -1 < r v ∧ r v < 0)
    (hyp : ∀ z : (Y.A (Desingularization.Patching.cubeVariables i)).Point, Y.LiesOverClass w z → (fun v : ↥(Desingularization.Patching.cubeVariables i) => Y.logNormCoord v.1 v.2 z) ∈ Q →
      HasNeighborhoodOnLink (Y.A _).F ((Y.A _).ModelBoundsTaylorNorm Ξ (Y.A _).unitIdeal) z)
    (η : (Y.A ∅).Point) (hη : (Y.A ∅).c.IsGaussPoint w η) :
    _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeHypotheses (Y.A ∅) (Y.A (Desingularization.Patching.cubeVariables i)) (Y.i (Finset.empty_subset _)) (fun b : ↥(Desingularization.Patching.cubeVariables i) => Y.μ b.1 b.2) η Ξ J₀
      ((fun q : ↥(Desingularization.Patching.cubeVariables i) → ℝ => fun b => Real.exp (q b)) '' Q) := by
  have E := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.AdjoinedVariables.mem_link_and_isGaussPoint_of_isGaussPoint hL hFC hGaussPointUnique hGaussPointSeparation _ w hw η hη
  refine ⟨_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.AdjoinedVariables.isCube_incl_empty_cubeVariables Y i, E.1, E.2.1, hΞ, hJ, ?_, hQn.image _, ?_, ?_⟩
  · exact hQc.image (continuous_pi fun b => Real.continuous_exp.comp (continuous_apply b))
  · rintro r ⟨q, hq, rfl⟩ b
    exact ⟨Real.exp_lt_exp.2 (hQr q hq b).1, Real.exp_lt_one_iff.2 (hQr q hq b).2⟩
  · rintro r ⟨q, hq, rfl⟩ ζ hζ
    have hnm : (Y.A ∅).idealNorm (Y.A ∅).F.π η = Real.exp (-1) := E.1.2
    have hζt := ((hG _ _ _ _ _ _ (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.AdjoinedVariables.isCube_incl_empty_cubeVariables Y i)).2 η ζ _ E.1.1 (fun b => ⟨by
      simp only [pow_one, hnm]; exact (Real.exp_lt_exp.2 (hQr q hq b).1).le,
      (Real.exp_lt_one_iff.2 (hQr q hq b).2).le⟩) hζ).1
    obtain ⟨w₂, -, hr₂, hnm₂, -⟩ := (hFL.cubeProperties _ _ _ _ _ _ (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.AdjoinedVariables.isCube_incl_empty_cubeVariables Y i)).2.2.2.2.2.2.1 ζ hζt
    obtain rfl := isRestriction_unique hr₂ hζ.1
    have hζL : ζ ∈ (Y.A (Desingularization.Patching.cubeVariables i)).F.link := ⟨hζt, hnm₂.trans hnm⟩
    have hover : Y.LiesOverClass w ζ := ⟨hζL, w₂, E.2.2.1, hζ.1⟩
    have hlq : (fun v : ↥(Desingularization.Patching.cubeVariables i) => Y.logNormCoord v.1 v.2 ζ) = q := funext fun b => by
      show Real.log (ζ.v (Y.μ b.1 b.2)) = q b
      rw [hζ.2.2.1 b]
      exact Real.log_exp _
    obtain ⟨N, -, hN, hP⟩ := hyp ζ hover (hlq ▸ hq)
    have hsee := hP ζ ⟨hN, hζL⟩
    have hst := hC.see.st (Y.A (Desingularization.Patching.cubeVariables i))
    exact ((hC.see.ops _ Ξ _ _ hΞ.1 hst.1.1 hst.1.1 ζ hζt).2.2.2.1).1 hsee

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.AdjoinedVariables.incl_comp_incl (Y : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystem k) {R S T : Finset Desingularization.Patching.Variable} (h : R ⊆ S) (h' : S ⊆ T) (h'' : R ⊆ T) :
    (Y.i h').comp (Y.i h) = Y.i h'' :=
  AlgHom.ext fun f => Y.i_i h h' f

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.AdjoinedVariables.cubeSquare_cubeVariables_adjoinedVarSet (Y : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystem k) (i : ℕ) {υ : Type} [Fintype υ] (N : υ → ℕ) (hN : ∀ a, 0 < N a) :
    _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeSquare (Y.A ∅) (Y.A (Desingularization.Patching.cubeVariables i)) (Y.A (adjoinedVarSet N)) (Y.A (Desingularization.Patching.cubeVariables i ∪ adjoinedVarSet N)) (Y.i (Finset.empty_subset _))
      (fun b : ↥(Desingularization.Patching.cubeVariables i) => Y.μ b.1 b.2) (Y.i (Finset.empty_subset _)) (fun a => Y.μ (adjoinedVar N a) (adjoinedVar_mem_adjoinedVarSet N a)) N
      (Y.i Finset.subset_union_left) (Y.i Finset.subset_union_right) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.AdjoinedVariables.isCube_incl_of_bijOn_sdiff Y (Finset.empty_subset _) (adjoinedVar N) (adjoinedVar_mem_adjoinedVarSet N) (fun a => Finset.notMem_empty _) (adjoinedVar_injective N)
      (fun y hy _ => exists_adjoinedVar_eq_of_mem_adjoinedVarSet N y hy) _ _ (fun _ => rfl) (fun a => (varExponent_adjoinedVar N hN a).symm)
  · exact _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.AdjoinedVariables.isCube_incl_of_bijOn_sdiff Y Finset.subset_union_left (adjoinedVar N) (fun a => Finset.mem_union_right _ (adjoinedVar_mem_adjoinedVarSet N a))
      (adjoinedVar_not_mem_cubeVariables N i) (adjoinedVar_injective N)
      (fun y hy hy' => exists_adjoinedVar_eq_of_mem_adjoinedVarSet N y ((Finset.mem_union.1 hy).resolve_left hy')) _ _
      (fun a => Y.i_μ _ _ _) (fun a => (varExponent_adjoinedVar N hN a).symm)
  · exact _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.AdjoinedVariables.isCube_incl_of_bijOn_sdiff Y Finset.subset_union_right (Subtype.val : ↥(Desingularization.Patching.cubeVariables i) → Desingularization.Patching.Variable)
      (fun b => Finset.mem_union_left _ b.2) (fun b => not_mem_adjoinedVarSet_of_mem_cubeVariables N i b.1 b.2) Subtype.val_injective
      (fun y hy hy' => ⟨⟨y, (Finset.mem_union.1 hy).resolve_right hy'⟩, rfl⟩) _ _
      (fun b => Y.i_μ _ _ _) (fun b => (varExponent_eq_one_of_mem_cubeVariables i b.1 b.2).symm)
  · rw [_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.AdjoinedVariables.incl_comp_incl Y (Finset.empty_subset _) Finset.subset_union_left (Finset.empty_subset _)]
    refine _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.AdjoinedVariables.isCube_incl_of_bijOn_sdiff Y (Finset.empty_subset _) (Sum.elim (Subtype.val : ↥(Desingularization.Patching.cubeVariables i) → Desingularization.Patching.Variable) (adjoinedVar N))
      (fun x => ?_) (fun x => Finset.notMem_empty _) ?_ ?_ _ _ (fun x => ?_) (fun x => ?_)
    · rcases x with b | a
      · exact Finset.mem_union_left _ b.2
      · exact Finset.mem_union_right _ (adjoinedVar_mem_adjoinedVarSet N a)
    · rintro (b | a) (b' | a') h
      · exact congrArg Sum.inl (Subtype.val_injective h)
      · have h' : b.1 = adjoinedVar N a' := h
        exact absurd (h' ▸ b.2) (adjoinedVar_not_mem_cubeVariables N i a')
      · have h' : adjoinedVar N a = b'.1 := h
        exact absurd (h' ▸ b'.2) (adjoinedVar_not_mem_cubeVariables N i a)
      · exact congrArg Sum.inr (adjoinedVar_injective N h)
    · intro y hy _
      rcases Finset.mem_union.1 hy with hy | hy
      · exact ⟨Sum.inl ⟨y, hy⟩, rfl⟩
      · obtain ⟨a, rfl⟩ := exists_adjoinedVar_eq_of_mem_adjoinedVarSet N y hy
        exact ⟨Sum.inr a, rfl⟩
    · rcases x with b | a
      · exact Y.i_μ _ _ _
      · exact Y.i_μ _ _ _
    · rcases x with b | a
      · exact (varExponent_eq_one_of_mem_cubeVariables i b.1 b.2).symm
      · exact (varExponent_adjoinedVar N hN a).symm
  · intro f
    rw [Y.i_i, Y.i_i]

end Desingularization.SemistableReduction.CubeTranslations.AdjoinedVariables
