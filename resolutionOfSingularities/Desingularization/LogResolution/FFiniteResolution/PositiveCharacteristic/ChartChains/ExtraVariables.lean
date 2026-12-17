import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.CubeInclusion
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeExtraVariables
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem localHypotheses_of_isDominatedAt_near (hL : BallAppending.CommutativeAlgebraHypotheses k) (hFL : BallAppending.FamilyProperties k) (hFC : BallAppending.FamilyHypotheses k) (hC : BallAppending.OrderCalculus k) (hG : GaussPointsOfCubes k)
    (hGaussPointExistsUnique : GlobalPresentations.GaussPointExistsUnique k) (hGaussPointSeparation : GlobalPresentations.GaussPointSeparation k) (Y : CubeSystem k) (i : ℕ) (w : (Y.A ∅).Point)
    (Ξ : IdealSheaf k (Y.A (CubeVariables.cubeVariables i)).K) (J₀ : IdealSheaf k (Y.A ∅).K) (Q : Set (↥(CubeVariables.cubeVariables i) → ℝ))
    (hw : w ∈ (Y.A ∅).F.normalizedTube) (hΞ : (Y.A _).IsStable Ξ) (hJ : (Y.A _).IsStable J₀) (hQc : IsCompact Q) (hQn : Q.Nonempty)
    (hQr : ∀ r ∈ Q, ∀ v, -1 < r v ∧ r v < 0)
    (hyp : ∀ z : (Y.A (CubeVariables.cubeVariables i)).Point, Y.LiesOverClass w z → (fun v : ↥(CubeVariables.cubeVariables i) => Y.logCoord v.1 v.2 z) ∈ Q →
      IsEventuallyOnNormalizedTube (Y.A _).F ((Y.A _).IsDominatedAt Ξ (Y.A _).oneIdeal) z)
    (η : (Y.A ∅).Point) (hη : (Y.A ∅).c.IsGaussPoint w η) (hA : (Y.A ∅).IsAdmissible) :
    LocalHypotheses (Y.A ∅) (Y.A (CubeVariables.cubeVariables i)) (Y.i (Finset.empty_subset _)) (fun b : ↥(CubeVariables.cubeVariables i) => Y.μ b.1 b.2) η Ξ J₀
      ((fun q : ↥(CubeVariables.cubeVariables i) → ℝ => fun b => Real.exp (q b)) '' Q) := by
  have E := isGaussPoint_mem_normalizedTube_and_levelSet hL hFC hGaussPointExistsUnique hGaussPointSeparation _ w hw η hη
  refine ⟨isCube_inclusion_empty_cubeVariables Y i, E.1, E.2.1, hΞ, hJ, ?_, hQn.image _, ?_, ?_, hA w hw.1 η hη⟩
  · exact hQc.image (continuous_pi fun b => Real.continuous_exp.comp (continuous_apply b))
  · rintro r ⟨q, hq, rfl⟩ b
    exact ⟨Real.exp_lt_exp.2 (hQr q hq b).1, Real.exp_lt_one_iff.2 (hQr q hq b).2⟩
  · rintro r ⟨q, hq, rfl⟩ ζ hζ
    have hnm : (Y.A ∅).idealNorm (Y.A ∅).F.π η = Real.exp (-1) := E.1.2
    have hζt := ((hG _ _ _ _ _ _ (isCube_inclusion_empty_cubeVariables Y i)).2 η ζ _ E.1.1 (fun b => ⟨by
      simp only [pow_one, hnm]; exact (Real.exp_lt_exp.2 (hQr q hq b).1).le,
      (Real.exp_lt_one_iff.2 (hQr q hq b).2).le⟩) hζ).1
    obtain ⟨w₂, -, hr₂, hnm₂, -⟩ := (hFL.cubeProperties _ _ _ _ _ _ (isCube_inclusion_empty_cubeVariables Y i)).2.2.2.2.2.2.1 ζ hζt
    obtain rfl := isRestriction_unique hr₂ hζ.1
    have hζL : ζ ∈ (Y.A (CubeVariables.cubeVariables i)).F.normalizedTube := ⟨hζt, hnm₂.trans hnm⟩
    have hover : Y.LiesOverClass w ζ := ⟨hζL, w₂, E.2.2.1, hζ.1⟩
    have hlq : (fun v : ↥(CubeVariables.cubeVariables i) => Y.logCoord v.1 v.2 ζ) = q := funext fun b => by
      show Real.log (ζ.v (Y.μ b.1 b.2)) = q b
      rw [hζ.2.2.1 b]
      exact Real.log_exp _
    obtain ⟨N, -, hN, hP⟩ := hyp ζ hover (hlq ▸ hq)
    have hsee := hP ζ ⟨hN, hζL⟩
    have hst := hC.see.st (Y.A (CubeVariables.cubeVariables i))
    exact ((hC.see.ops _ Ξ _ _ hΞ.1 hst.1.1 hst.1.1 ζ hζt).2.2.2.1).1 hsee

noncomputable def extraVar {υ : Type} [Fintype υ] (N : υ → ℕ) (a : υ) : CubeVariables.Variable :=
  Sum.inr (((Fintype.equivFin υ a : Fin _) : ℕ), N a - 1)
noncomputable def extraVars {υ : Type} [Fintype υ] (N : υ → ℕ) : Finset CubeVariables.Variable :=
  Finset.univ.image (extraVar N)

theorem extraVar_mem_extraVars {υ : Type} [Fintype υ] (N : υ → ℕ) (a : υ) : extraVar N a ∈ extraVars N :=
  Finset.mem_image_of_mem _ (Finset.mem_univ a)
theorem extraVar_injective {υ : Type} [Fintype υ] (N : υ → ℕ) : Function.Injective (extraVar N) := by
  intro a b h
  simp only [extraVar, Sum.inr.injEq, Prod.mk.injEq] at h
  exact (Fintype.equivFin υ).injective (Fin.ext h.1)
theorem exists_extraVar_eq_of_mem_extraVars {υ : Type} [Fintype υ] (N : υ → ℕ) (x : CubeVariables.Variable) (hx : x ∈ extraVars N) : ∃ a, extraVar N a = x := by
  obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hx
  exact ⟨a, ha⟩
theorem extraVar_notMem_cubeVariables {υ : Type} [Fintype υ] (N : υ → ℕ) (i : ℕ) (a : υ) : extraVar N a ∉ CubeVariables.cubeVariables i := by
  intro h
  obtain ⟨l, hl⟩ := exists_eq_inl_of_mem_cubeVariables i _ h
  simp [extraVar] at hl
theorem notMem_extraVars_of_mem_cubeVariables {υ : Type} [Fintype υ] (N : υ → ℕ) (i : ℕ) (x : CubeVariables.Variable) (hx : x ∈ CubeVariables.cubeVariables i) :
    x ∉ extraVars N := by
  intro h
  obtain ⟨a, rfl⟩ := exists_extraVar_eq_of_mem_extraVars N x h
  exact extraVar_notMem_cubeVariables N i a hx
theorem variableExponent_extraVar {υ : Type} [Fintype υ] (N : υ → ℕ) (hN : ∀ a, 0 < N a) (a : υ) : variableExponent (extraVar N a) = N a := by
  simp only [extraVar, variableExponent]
  exact Nat.sub_add_cancel (hN a)
theorem variableExponent_eq_one_of_mem_cubeVariables (i : ℕ) (x : CubeVariables.Variable) (hx : x ∈ CubeVariables.cubeVariables i) : variableExponent x = 1 := by
  obtain ⟨l, rfl⟩ := exists_eq_inl_of_mem_cubeVariables i x hx
  rfl

theorem inclusion_comp_inclusion (Y : CubeSystem k) {R S T : Finset CubeVariables.Variable} (h : R ⊆ S) (h' : S ⊆ T) (h'' : R ⊆ T) :
    (Y.i h').comp (Y.i h) = Y.i h'' :=
  AlgHom.ext fun f => Y.i_i h h' f

theorem cubeSquare_cubeVariables_extraVars (Y : CubeSystem k) (i : ℕ) {υ : Type} [Fintype υ] (N : υ → ℕ) (hN : ∀ a, 0 < N a) :
    CubeSquare (Y.A ∅) (Y.A (CubeVariables.cubeVariables i)) (Y.A (extraVars N)) (Y.A (CubeVariables.cubeVariables i ∪ extraVars N)) (Y.i (Finset.empty_subset _))
      (fun b : ↥(CubeVariables.cubeVariables i) => Y.μ b.1 b.2) (Y.i (Finset.empty_subset _)) (fun a => Y.μ (extraVar N a) (extraVar_mem_extraVars N a)) N
      (Y.i Finset.subset_union_left) (Y.i Finset.subset_union_right) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact isCube_inclusion_of_relabel Y (Finset.empty_subset _) (extraVar N) (extraVar_mem_extraVars N) (fun a => Finset.notMem_empty _) (extraVar_injective N)
      (fun y hy _ => exists_extraVar_eq_of_mem_extraVars N y hy) _ _ (fun _ => rfl) (fun a => (variableExponent_extraVar N hN a).symm)
  · exact isCube_inclusion_of_relabel Y Finset.subset_union_left (extraVar N) (fun a => Finset.mem_union_right _ (extraVar_mem_extraVars N a))
      (extraVar_notMem_cubeVariables N i) (extraVar_injective N)
      (fun y hy hy' => exists_extraVar_eq_of_mem_extraVars N y ((Finset.mem_union.1 hy).resolve_left hy')) _ _
      (fun a => Y.i_μ _ _ _) (fun a => (variableExponent_extraVar N hN a).symm)
  · exact isCube_inclusion_of_relabel Y Finset.subset_union_right (Subtype.val : ↥(CubeVariables.cubeVariables i) → CubeVariables.Variable)
      (fun b => Finset.mem_union_left _ b.2) (fun b => notMem_extraVars_of_mem_cubeVariables N i b.1 b.2) Subtype.val_injective
      (fun y hy hy' => ⟨⟨y, (Finset.mem_union.1 hy).resolve_right hy'⟩, rfl⟩) _ _
      (fun b => Y.i_μ _ _ _) (fun b => (variableExponent_eq_one_of_mem_cubeVariables i b.1 b.2).symm)
  · rw [inclusion_comp_inclusion Y (Finset.empty_subset _) Finset.subset_union_left (Finset.empty_subset _)]
    refine isCube_inclusion_of_relabel Y (Finset.empty_subset _) (Sum.elim (Subtype.val : ↥(CubeVariables.cubeVariables i) → CubeVariables.Variable) (extraVar N))
      (fun x => ?_) (fun x => Finset.notMem_empty _) ?_ ?_ _ _ (fun x => ?_) (fun x => ?_)
    · rcases x with b | a
      · exact Finset.mem_union_left _ b.2
      · exact Finset.mem_union_right _ (extraVar_mem_extraVars N a)
    · rintro (b | a) (b' | a') h
      · exact congrArg Sum.inl (Subtype.val_injective h)
      · have h' : b.1 = extraVar N a' := h
        exact absurd (h' ▸ b.2) (extraVar_notMem_cubeVariables N i a')
      · have h' : extraVar N a = b'.1 := h
        exact absurd (h' ▸ b'.2) (extraVar_notMem_cubeVariables N i a)
      · exact congrArg Sum.inr (extraVar_injective N h)
    · intro y hy _
      rcases Finset.mem_union.1 hy with hy | hy
      · exact ⟨Sum.inl ⟨y, hy⟩, rfl⟩
      · obtain ⟨a, rfl⟩ := exists_extraVar_eq_of_mem_extraVars N y hy
        exact ⟨Sum.inr a, rfl⟩
    · rcases x with b | a
      · exact Y.i_μ _ _ _
      · exact Y.i_μ _ _ _
    · rcases x with b | a
      · exact (variableExponent_eq_one_of_mem_cubeVariables i b.1 b.2).symm
      · exact (variableExponent_extraVar N hN a).symm
  · intro f
    rw [Y.i_i, Y.i_i]

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeExtraVariables
