import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.ComponentIdealStable
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.StableIdealHomogeneousComponents
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Submodule
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem le_of_dominates_of_le (L : AlgebraicLemmas vk) {K : Type u} [Field K] [Algebra k K] {X : ModelSpace vk K} (hX : IsSeparatedVariety X)
    {R R1 S : Subalgebra vk.integer K} (hR : R ∈ X) (hR1 : R1 ∈ X) (hS : CommutativeAlgebra.IsLocalSubalgebra S) (hRS : R ≤ S) (hd : Dominates S R1) :
    R ≤ R1 := by
  obtain ⟨A1, -, hRA1, hA1X⟩ := L.var.pt hX hR
  obtain ⟨R3, ⟨hCentreMem, hd3⟩, -⟩ := L.base.centre hS ((le_of_mem_spec L hRA1).trans hRS)
  have e := L.var.dom_eq hX hR1 (hA1X hCentreMem) hS hd hd3
  subst e
  intro x hx
  obtain ⟨-, hfr⟩ := (L.base.spec_iff.1 hRA1).2
  obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hfr x hx
  have hbR1 : b ∈ R1 := le_of_mem_spec L hCentreMem hb
  have hbU1 : IsUnitIn R1 b := by
    by_contra hn
    exact (hd.2 ⟨hbR1, hn⟩).2 ⟨hRS hbU.1, hbU.2.1, hRS hbU.2.2⟩
  rw [div_eq_mul_inv]
  exact R1.mul_mem (le_of_mem_spec L hCentreMem ha) hbU1.2.2

variable {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K} {N : ι → ℕ}

theorem exists_eq_mul_prod_zpow_of_isHomogeneous (hCubeGradingDetermined : BallFamilies.CubeGradingDetermined vk) (hc : IsCube A B i v N) {x : B.K} (hx : CommutativeAlgebra.IsHomogeneous B.F.G x) :
    ∃ f : A.K, ∃ e : ι → ℤ, x = i f * ∏ t, v t ^ e t := by
  obtain ⟨σ, hσ⟩ := hc.wt
  obtain ⟨w, hw⟩ := hx
  have h1 := (hCubeGradingDetermined i ι v N A.F.G B.F.G σ ⟨hc.pos, hc.indep, hc.gen⟩ hσ).1 (fun a => w (σ.symm (Sum.inl a)))
    (fun t => w (σ.symm (Sum.inr t)))
  have hw' : (fun b => Sum.elim (fun a => w (σ.symm (Sum.inl a))) (fun t => w (σ.symm (Sum.inr t))) (σ b)) = w := by
    funext b
    rcases h : σ b with a | t
    · simp only [Sum.elim_inl]
      rw [← h, Equiv.symm_apply_apply]
    · simp only [Sum.elim_inr]
      rw [← h, Equiv.symm_apply_apply]
  rw [hw'] at h1
  have hxw : x ∈ (B.F.G.pc w : Set B.K) := hw
  rw [h1] at hxw
  obtain ⟨f, -, rfl⟩ := hxw
  exact ⟨f, _, rfl⟩

theorem coordinate_ne_zero (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (hc : IsCube A B i v N) (a : ι) : v a ≠ 0 :=
  (((Fm.cube_properties A B i ι v N hc).2.2.2.2.2.1 a).2 ⊤ (L.var.top B.F.var)).2.1

def integralClosureProdPowIdeal (B : LocalizedFrame vk) {ι : Type} [Fintype ι] (Ξ : IdealSheaf vk B.K) (v : ι → B.K) (n : ℕ) : IdealSheaf vk B.K :=
  CommutativeAlgebra.integralClosureIdeal (idealMul Ξ (principalIdeal ((∏ t, v t) ^ n)))

theorem integralClosureProdPowIdeal_isCoherent_and_homogeneous (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (FC : FamilyLemmas vk) (C : LogTaylorCalculus vk) (hc : IsCube A B i v N) {Ξ : IdealSheaf vk B.K}
    (hΞ : B.IsStableIdeal Ξ) (n : ℕ) : IsCoherentIdealSheaf B.variety (integralClosureProdPowIdeal B Ξ v n) ∧ B.F.G.IsHomogeneousIdeal B.variety (integralClosureProdPowIdeal B Ξ v n) ∧
      ∀ R'' ∈ B.variety, ∀ p', BallFamilies.IsMember B.c R'' p' → BallFamilies.MapsCoeffsInto p'.τ (integralClosureProdPowIdeal B Ξ v n R'') := by
  have hP : B.IsStableIdeal (principalIdeal ((∏ t, v t) ^ n)) := by
    rw [← Finset.prod_pow]
    exact isStableIdeal_principalIdeal_prod_pow Fm C hc (fun _ => n)
  have hM : B.IsStableIdeal (idealMul Ξ (principalIdeal ((∏ t, v t) ^ n))) := ((C.see.st B).2.2 _ _ hΞ hP).1
  have hInv : BallFamilies.IsStable B.c B.variety (idealMul Ξ (principalIdeal ((∏ t, v t) ^ n))) := ⟨hM.1.1, hM.1.2.1, hM.2⟩
  have hEqv := (FC.chainProperties.isEquivariant_and_isEquivariant_blowup B.c B.F.var B.F.inv hInv).1
  have hS := (FC.stability.icl_rad B.c B.F.var B.F.inv hEqv hInv).1
  exact ⟨hS.1, L.iclInv hM.1.1 hM.1.2.1, hS.2⟩

theorem exists_pow_mul_prod_mem_integralClosureProdPowIdeal (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (hc : IsCube A B i v N) {Ξ : IdealSheaf vk B.K} (hΞ : B.IsStableIdeal Ξ) (n : ℕ) :
    ∃ K : ℕ, ∀ R ∈ A.variety, ∀ p ∈ A.F.π R, ∀ R'' ∈ B.variety, R.map (i.restrictScalars vk.integer) ≤ R'' → ∀ d : ι → ℕ,
      i (p ^ K) * ∏ t, v t ^ d t ∈ integralClosureProdPowIdeal B Ξ v n R'' := by
  have hπB : IsCoherentIdealSheaf B.variety B.boundaryIdeal := (L.model.var (L.model.self B.F).1).2.2.2.1.1
  obtain ⟨M₀, hM₀⟩ := L.idls.pow_le B.F.var hΞ.1.1 hπB hΞ.1.2.2
  refine ⟨M₀ + n * ∑ a, N a, ?_⟩
  intro R hR p hp R'' hR'' hle d
  have h'' : R'' ∈ B.F.X := hR''
  rw [hc.X_eq] at h''
  obtain ⟨R1, hR1, hd1, hspec⟩ := h''
  have hl := isLocalSubalgebra_of_mem L B.F.var hR''
  have hRR1 : R ≤ R1 :=
    le_of_dominates_of_le L A.F.var hR hR1 (isLocalSubalgebra_comap i hl) (fun x hx => hle ⟨x, hx, rfl⟩) (dominates_comap_of_dominates_map i hd1)
  have hpR1 : p ∈ A.F.π R1 := by
    rw [L.idls.gen A.F.var A.F.idl hR hR1 hRR1]
    exact mem_span_of_mem hp
  have hR''le := le_of_mem_spec L hspec
  have hv0 : ∀ a, v a ≠ 0 := coordinate_ne_zero L Fm hc
  have hv : ∀ a, v a ∈ R'' := fun a =>
    hR''le (le_normalization _ (Algebra.subset_adjoin (Or.inl (Or.inr ⟨a, rfl⟩))))
  have hq : ∀ a, i p ^ N a / v a ∈ R'' := by
    intro a
    apply hR''le
    apply le_normalization
    apply Algebra.subset_adjoin
    refine Or.inr (Set.mem_iUnion.2 ⟨a, p ^ N a, ?_, by show i (p ^ N a) / v a = _; rw [map_pow]⟩)
    show p ^ N a ∈ ((Submodule.span R1 (A.F.π R1) ^ N a : Submodule R1 A.K) : Set A.K)
    exact Submodule.pow_mem_pow _ (subset_span hpR1) _
  have hip : i p ∈ B.boundaryIdeal R'' := by
    show i p ∈ pullback B.F.X B.F.π R''
    rw [L.idls.pull_self B.F.var B.F.idl hR'', hc.π_eq R'' hR'', pullbackIdeal_apply_of_dominates i L.var A.F.var hR1 hl hd1]
    exact mem_span_of_mem ⟨p, hpR1, rfl⟩
  have hpow : i p ^ M₀ ∈ Ξ R'' := by
    apply hM₀ M₀ le_rfl R'' hR''
    show i p ^ M₀ ∈ ((Submodule.span R'' (B.boundaryIdeal R'') ^ M₀ : Submodule R'' B.K) : Set B.K)
    exact Submodule.pow_mem_pow _ (subset_span hip) _
  set y := ∏ a, (i p ^ N a / v a) ^ n
  have hy : y ∈ R'' := Subalgebra.prod_mem _ (fun a _ => Subalgebra.pow_mem _ (hq a) _)
  have hvd : ∏ t, v t ^ d t ∈ R'' := Subalgebra.prod_mem _ (fun a _ => Subalgebra.pow_mem _ (hv a) _)
  have hy' : y * (∏ t, v t) ^ n = i p ^ (n * ∑ a, N a) := by
    simp only [y]
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    rw [Finset.prod_congr rfl (fun a _ => show (i p ^ N a / v a) ^ n * v a ^ n = i p ^ (n * N a) by
      rw [← mul_pow, div_mul_cancel₀ _ (hv0 a), ← pow_mul, mul_comm])]
    rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
  have e : i (p ^ (M₀ + n * ∑ a, N a)) * ∏ t, v t ^ d t
      = (i p ^ M₀ * (y * ∏ t, v t ^ d t)) * (∏ t, v t) ^ n := by
    rw [map_pow, pow_add, ← hy']
    ring
  rw [e]
  apply L.icl.span.2.2.1
  apply mem_span_of_mem
  apply mem_span_of_mem
  exact ⟨_, mul_mem_of_isCoherentIdealSheaf L hΞ.1.1 hR'' (R''.mul_mem hy hvd) hpow, _, mem_span_singleton_self _ _, by ring⟩

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.StableIdealHomogeneousComponents
