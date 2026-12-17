import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.GaussPointCubeHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PresentationChainMapsCoeffsIntoCellAdjoin
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isUnitIn_comap_iff (i : K →ₐ[k] K') (R : Subalgebra vk.integer K') (f : K) :
    IsUnitIn (R.comap (i.restrictScalars vk.integer)) f ↔ IsUnitIn R (i f) := by
  unfold IsUnitIn
  rw [Subalgebra.mem_comap, Subalgebra.mem_comap, map_inv₀]
  constructor
  · rintro ⟨a, b, c⟩
    exact ⟨a, (map_ne_zero i).2 b, c⟩
  · rintro ⟨a, b, c⟩
    exact ⟨a, (map_ne_zero i).1 b, c⟩

theorem hasCenter_comap (i : K →ₐ[k] K') {w' : SeminormPoint vk K'} {w : SeminormPoint vk K} (h : IsRestriction i w' w) {R' : Subalgebra vk.integer K'}
    (hc : w'.HasCenter R') : w.HasCenter (R'.comap (i.restrictScalars vk.integer)) := by
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩
  · rw [h.1]
    exact hc.1 hf
  · rw [h.2 f, isUnitIn_comap_iff]
    exact hc.2 (i f) hf

theorem hasCenter_of_dominates {w : SeminormPoint vk K} {R R₀ : Subalgebra vk.integer K} (hc : w.HasCenter R) (hd : Dominates R R₀) : w.HasCenter R₀ := by
  refine ⟨hd.1.trans hc.1, fun f hf => ?_⟩
  obtain ⟨h1, h2⟩ := hc.2 f (hd.1 hf)
  refine ⟨h1, h2.trans ?_⟩
  constructor
  · intro hnu hu
    exact hnu ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩
  · intro hnu
    exact (hd.2 ⟨hf, hnu⟩).2

theorem dominates_refl (R : Subalgebra vk.integer K) : Dominates R R := ⟨le_rfl, fun _ h => h⟩

theorem dominates_trans {a b c : Subalgebra vk.integer K} (h1 : Dominates a b) (h2 : Dominates b c) : Dominates a c :=
  ⟨h2.1.trans h1.1, fun _ hx => h1.2 (h2.2 hx)⟩

theorem dominates_comap_of_dominates_map (i : K →ₐ[k] K') {R : Subalgebra vk.integer K} {R' : Subalgebra vk.integer K'}
    (h : Dominates R' (R.map (i.restrictScalars vk.integer))) : Dominates (R'.comap (i.restrictScalars vk.integer)) R := by
  refine ⟨fun f hf => h.1 (Subalgebra.mem_map.2 ⟨f, hf, rfl⟩), fun f hf => ⟨h.1 (Subalgebra.mem_map.2 ⟨f, hf.1, rfl⟩), ?_⟩⟩
  rw [isUnitIn_comap_iff]
  have hN : i f ∈ nonunitsIn (R.map (i.restrictScalars vk.integer)) := by
    refine ⟨Subalgebra.mem_map.2 ⟨f, hf.1, rfl⟩, fun hu => hf.2 ⟨hf.1, ?_, ?_⟩⟩
    · intro h0
      exact hu.2.1 (by rw [h0, map_zero])
    · obtain ⟨g, hg, hgi⟩ := Subalgebra.mem_map.1 hu.2.2
      have : g = f⁻¹ := (i : K →+* K').injective (by show i g = i f⁻¹; rw [map_inv₀]; exact hgi)
      exact this ▸ hg
  exact (h.2 hN).2

theorem exists_dominates_comap_of_mem_cubeModelSpace (i : K →ₐ[k] K') {ι : Type} {V : ModelSpace vk K} {π : IdealSheaf vk K} {v : ι → K'} {N : ι → ℕ}
    {R' : Subalgebra vk.integer K'} (h : R' ∈ cubeModelSpace i V π v N) : ∃ R ∈ V, Dominates (R'.comap (i.restrictScalars vk.integer)) R := by
  obtain ⟨R, hR, hd, -⟩ := h
  exact ⟨R, hR, dominates_comap_of_dominates_map i hd⟩

theorem span_subset {R : Subalgebra vk.integer K} {S : Set K} (h : S ⊆ R) : span R S ⊆ R := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul r x _ hx =>
    rw [Subalgebra.smul_def]
    exact R.mul_mem r.2 hx

theorem boundaryIdeal_subset {j : ℕ} (F : EquivariantVarietyWithBoundary vk K j) {R : Subalgebra vk.integer K} (hR : R ∈ F.X) : F.π R ⊆ R := by
  obtain ⟨⟨s, -, -, hs, hX⟩, -⟩ := F.var
  have hR' := hR
  rw [hX] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨A, hA, hRA⟩ := hR'
  have hAX : spec A ⊆ F.X := by
    rw [hX]
    exact Set.subset_biUnion_of_mem (u := fun A => spec A) hA
  obtain ⟨S, -, hSA, -, hS⟩ := F.idl A (hs A hA) hAX
  rw [hS R hRA]
  obtain ⟨p, -, rfl⟩ := hRA
  exact span_subset fun x hx => Algebra.subset_adjoin (Or.inl (hSA hx))

theorem pullback_boundaryIdeal_subset {j : ℕ} (F : EquivariantVarietyWithBoundary vk K j) (R : Subalgebra vk.integer K) : pullback F.X F.π R ⊆ R := by
  apply span_subset
  rintro f ⟨R₀, hR₀, hdom, hf⟩
  exact hdom.1 (boundaryIdeal_subset F hR₀ hf)

theorem isOpenSubspace_self {j : ℕ} (F : EquivariantVarietyWithBoundary vk K j) : IsOpenSubspace F.X F.X :=
  ⟨subset_rfl, fun R hR => by
    obtain ⟨A, hA, -, hRA, hAX⟩ := F.inv R hR
    exact ⟨A, hA, hRA, hAX⟩⟩

theorem boundaryCoord_mem_monomials {η : SeminormPoint vk K} (C : FramedSemistableRing η) (π : IdealSheaf vk K) (hπ : π C.R ⊆ C.R)
    (hrad : C.s = 0 ∧ radical C.R (π C.R) = radical C.R {algebraMap k K C.ϖ * ∏ j, C.x' j}) (i : Fin C.r) : C.x i ∈ monomials π C.R := by
  have hx : ∀ j, C.x j ∈ C.R := fun j => by
    have : C.x j ∈ nonunitsIn C.R := by
      rw [C.maxl]
      exact Submodule.subset_span (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
    exact this.1
  have hx' : ∀ j, C.x' j ∈ C.R := fun j => by
    have : C.x' j ∈ nonunitsIn C.R := by
      rw [C.maxl]
      exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
    exact this.1
  obtain ⟨x0, hx0R, hx0⟩ : ∃ x0 ∈ C.R, algebraMap k K C.ϖ = x0 * ∏ j, C.x j :=
    ⟨_, C.x0, (div_mul_cancel₀ _ (Finset.prod_ne_zero_iff.2 fun j _ => C.x_ne j)).symm⟩
  refine ⟨hx i, C.x_ne i, fun f hf => ?_⟩
  have hf' : f ∈ radical C.R (π C.R) := ⟨hπ hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  rw [hrad.2] at hf'
  obtain ⟨hfR, n, hn⟩ := hf'
  refine ⟨hfR, n, ?_⟩
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hn
  show f ^ n ∈ Submodule.span C.R {C.x i}
  rw [← hr, hx0, ← Finset.mul_prod_erase Finset.univ C.x (Finset.mem_univ i)]
  apply Submodule.mem_span_singleton.2
  refine ⟨r * ⟨x0, hx0R⟩ * ⟨∏ j ∈ Finset.univ.erase i, C.x j, prod_mem fun j _ => hx j⟩ *
    ⟨∏ j, C.x' j, prod_mem fun j _ => hx' j⟩, ?_⟩
  simp only [Subalgebra.smul_def, Subalgebra.coe_mul]
  ring
end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PresentationChainMapsCoeffsIntoCellAdjoin
