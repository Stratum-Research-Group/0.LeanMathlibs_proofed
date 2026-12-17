import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.PrincipalPullbackIdeal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.PrincipalPullbacks
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma span_image_span_eq_span_image (i : K →ₐ[k] K') {R : Subalgebra vk.integer K} {R'' : Subalgebra vk.integer K'} {S : Set K}
    (hR : R ≤ R''.comap (i.restrictScalars vk.integer)) : span R'' (i '' span R S) = span R'' (i '' S) := by
  unfold span
  congr 1
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    change x ∈ Submodule.span R S at hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      have ha : i (a : K) ∈ R'' := hR a.2
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
      have := Submodule.smul_mem (Submodule.span R'' (i '' S)) (⟨i a, ha⟩ : R'') hx
      rwa [Subalgebra.smul_def, smul_eq_mul] at this
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    exact Submodule.subset_span ⟨x, Submodule.subset_span hx, rfl⟩

lemma pullbackIdeal_eq_span_image_of_chart (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (i : K →ₐ[k] K') {X : ModelSpace vk K} (hX : IsSeparatedVariety X)
    {D : Subalgebra vk.integer K} (hDX : spec D ⊆ X) {J : IdealSheaf vk K} {S : Set K} (hJ : ∀ R ∈ spec D, J R = span R S)
    {R'' : Subalgebra vk.integer K'} (hl : CommutativeAlgebra.IsLocalSubalgebra R'') (hD : D ≤ R''.comap (i.restrictScalars vk.integer)) :
    pullbackIdeal i X J R'' = span R'' (i '' S) := by
  have hS0 : CommutativeAlgebra.IsLocalSubalgebra (R''.comap (i.restrictScalars vk.integer)) := isLocalSubalgebra_comap i hl
  obtain ⟨R3, ⟨hCentreMem, hdom⟩, -⟩ := hB.centre hS0 hD
  have hset : {g | ∃ R ∈ X, Dominates R'' (R.map (i.restrictScalars vk.integer)) ∧ ∃ f ∈ J R, g = i f} = i '' (J R3) := by
    ext g
    constructor
    · rintro ⟨R, hR, hd, f, hf, rfl⟩
      have := hV.dom_eq hX hR (hDX hCentreMem) hS0 (dominates_comap i hd) hdom
      subst this
      exact ⟨f, hf, rfl⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨R3, hDX hCentreMem, dominates_map i hdom, f, hf, rfl⟩
  unfold pullbackIdeal
  rw [hset, hJ R3 hCentreMem]
  exact span_image_span_eq_span_image i hdom.1

lemma span_image_eq_span_singleton_of_div_mem (i : K →ₐ[k] K') {R'' : Subalgebra vk.integer K'} {S : Set K} {s : K} (hs : s ∈ S)
    (h : ∀ x ∈ S, i x / i s ∈ R'') (h0 : i s ≠ 0) : span R'' (i '' S) = span R'' {i s} := by
  refine span_eq_span_singleton ⟨s, hs, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact mem_span_singleton.mpr ⟨_, h x hx, (div_mul_cancel₀ _ h0).symm⟩

lemma div_mem_of_mem_span_singleton {R'' : Subalgebra vk.integer K'} {x f : K'} (hf : f ≠ 0) (h : x ∈ span R'' {f}) : x / f ∈ R'' := by
  obtain ⟨r, hr, rfl⟩ := mem_span_singleton.mp h
  rwa [mul_div_cancel_right₀ r hf]
end

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading vk K j)

lemma isHomogeneous_mul {x y : K} (hx : CommutativeAlgebra.IsHomogeneous G x) (hy : CommutativeAlgebra.IsHomogeneous G y) : CommutativeAlgebra.IsHomogeneous G (x * y) := by
  obtain ⟨l, hl⟩ := hx
  obtain ⟨l', hl'⟩ := hy
  exact ⟨l + l', G.mul l l' x y hl hl'⟩

lemma isHomogeneous_inv {x : K} (hx : CommutativeAlgebra.IsHomogeneous G x) : CommutativeAlgebra.IsHomogeneous G x⁻¹ := by
  obtain ⟨l, hl⟩ := hx
  exact ⟨-l, G.inv l x hl⟩

lemma isHomogeneous_div {x y : K} (hx : CommutativeAlgebra.IsHomogeneous G x) (hy : CommutativeAlgebra.IsHomogeneous G y) : CommutativeAlgebra.IsHomogeneous G (x / y) := by
  rw [div_eq_mul_inv]
  exact isHomogeneous_mul G hx (isHomogeneous_inv G hy)

lemma isHomogeneous_pow {x : K} (hx : CommutativeAlgebra.IsHomogeneous G x) (n : ℕ) : CommutativeAlgebra.IsHomogeneous G (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact ⟨0, G.one⟩
  | succ n ih => rw [pow_succ]; exact isHomogeneous_mul G ih hx

lemma isHomogeneousSubalgebra_bot : G.IsHomogeneousSubalgebra (⊥ : Subalgebra vk.integer K) := by
  intro x hx
  have hx' : x ∈ (⊥ : Subalgebra vk.integer K) := hx
  obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp hx'
  apply Submodule.mem_iSup_of_mem 0
  refine ⟨?_, hx⟩
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ c G.one
end

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

lemma isHomogeneous_algHom {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {μ : B.K} {N : ℕ} (hc : IsCubeInOneVariable A B i μ N) {x : A.K}
    (hx : CommutativeAlgebra.IsHomogeneous A.F.G x) : CommutativeAlgebra.IsHomogeneous B.F.G (i x) := by
  obtain ⟨σ, hσ⟩ := hc.wt
  obtain ⟨l, hl⟩ := hx
  have := hσ l (fun _ => 0) x hl
  simp only [zpow_zero, Finset.prod_const_one, mul_one] at this
  exact ⟨_, this⟩

lemma isHomogeneous_mu {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {μ : B.K} {N : ℕ} (hc : IsCubeInOneVariable A B i μ N) :
    CommutativeAlgebra.IsHomogeneous B.F.G μ := by
  obtain ⟨σ, hσ⟩ := hc.wt
  have := hσ 0 (fun _ => 1) 1 A.F.G.one
  simp only [zpow_one, map_one, one_mul, Finset.univ_unique, Finset.prod_singleton] at this
  exact ⟨_, this⟩
end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.PrincipalPullbacks
