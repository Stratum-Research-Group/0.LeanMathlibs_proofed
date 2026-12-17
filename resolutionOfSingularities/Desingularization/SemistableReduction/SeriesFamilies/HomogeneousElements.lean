import Desingularization.SemistableReduction.SeriesFamilies.PullAlongGenerators
namespace Desingularization.SemistableReduction.BallFamilies.HomogeneousCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma spanIn_image_spanIn (i : K →ₐ[k] K') {R : Subalgebra k K} {R'' : Subalgebra k K'} {S : Set K}
    (hR : R ≤ R''.comap i) : Desingularization.LogRegularModels.spanIn R'' (i '' Desingularization.LogRegularModels.spanIn R S) = Desingularization.LogRegularModels.spanIn R'' (i '' S) := by
  unfold Desingularization.LogRegularModels.spanIn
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

lemma pullAlong_eq_spanIn_image_of_chart (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (i : K →ₐ[k] K') {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X)
    {D : Subalgebra k K} (hDX : Desingularization.LogRegularModels.spec D ⊆ X) {J : Desingularization.LogRegularModels.IdealSheaf k K} {S : Set K} (hJ : ∀ R ∈ Desingularization.LogRegularModels.spec D, J R = Desingularization.LogRegularModels.spanIn R S)
    {R'' : Subalgebra k K'} (hl : BirationalAlgebra.IsLocalSubalgebra R'') (hD : D ≤ R''.comap i) :
    pullAlong i X J R'' = Desingularization.LogRegularModels.spanIn R'' (i '' S) := by
  have hS0 : BirationalAlgebra.IsLocalSubalgebra (R''.comap i) := isLocalSubalgebra_comap i hl
  obtain ⟨R3, ⟨hCentreMem, hdom⟩, -⟩ := hB.centre hS0 hD
  have hset : {g | ∃ R ∈ X, Desingularization.LogRegularModels.Dominates R'' (R.map i) ∧ ∃ f ∈ J R, g = i f} = i '' (J R3) := by
    ext g
    constructor
    · rintro ⟨R, hR, hd, f, hf, rfl⟩
      have := hV.dom_eq hX hR (hDX hCentreMem) hS0 (dominates_comap i hd) hdom
      subst this
      exact ⟨f, hf, rfl⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨R3, hDX hCentreMem, dominates_map_of_comap i hdom, f, hf, rfl⟩
  unfold pullAlong
  rw [hset, hJ R3 hCentreMem]
  exact spanIn_image_spanIn i hdom.1

lemma spanIn_image_eq_spanIn_singleton (i : K →ₐ[k] K') {R'' : Subalgebra k K'} {S : Set K} {s : K} (hs : s ∈ S)
    (h : ∀ x ∈ S, i x / i s ∈ R'') (h0 : i s ≠ 0) : Desingularization.LogRegularModels.spanIn R'' (i '' S) = Desingularization.LogRegularModels.spanIn R'' {i s} := by
  refine spanIn_eq_singleton_of_mem ⟨s, hs, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact mem_spanIn_singleton.mpr ⟨_, h x hx, (div_mul_cancel₀ _ h0).symm⟩

lemma div_mem_of_mem_spanIn_singleton {R'' : Subalgebra k K'} {x f : K'} (hf : f ≠ 0) (h : x ∈ Desingularization.LogRegularModels.spanIn R'' {f}) : x / f ∈ R'' := by
  obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton.mp h
  rwa [mul_div_cancel_right₀ r hf]
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ} (G : Desingularization.LogRegularModels.TorusGrading k K j)

lemma isHomogeneous_mul {x y : K} (hx : BirationalAlgebra.IsHomogeneous G x) (hy : BirationalAlgebra.IsHomogeneous G y) : BirationalAlgebra.IsHomogeneous G (x * y) := by
  obtain ⟨l, hl⟩ := hx; obtain ⟨l', hl'⟩ := hy; exact ⟨l + l', G.mul l l' x y hl hl'⟩
lemma isHomogeneous_inv {x : K} (hx : BirationalAlgebra.IsHomogeneous G x) : BirationalAlgebra.IsHomogeneous G x⁻¹ := by
  obtain ⟨l, hl⟩ := hx; exact ⟨-l, G.inv l x hl⟩
lemma isHomogeneous_div {x y : K} (hx : BirationalAlgebra.IsHomogeneous G x) (hy : BirationalAlgebra.IsHomogeneous G y) : BirationalAlgebra.IsHomogeneous G (x / y) := by
  rw [div_eq_mul_inv]; exact isHomogeneous_mul G hx (isHomogeneous_inv G hy)
lemma isHomogeneous_pow {x : K} (hx : BirationalAlgebra.IsHomogeneous G x) (n : ℕ) : BirationalAlgebra.IsHomogeneous G (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact ⟨0, G.one⟩
  | succ n ih => rw [pow_succ]; exact isHomogeneous_mul G ih hx

lemma invariant_bot : G.IsInvariant (⊥ : Subalgebra k K) := by
  intro x hx
  have hx' : x ∈ (⊥ : Subalgebra k K) := hx
  obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp hx'
  apply Submodule.mem_iSup_of_mem 0
  refine ⟨?_, hx⟩
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ c G.one
end

section
variable {k : Type u} [Field k]

lemma isHomogeneous_map {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N : ℕ} (hc : IsOneVariableCube A B i μ N) {x : A.K}
    (hx : BirationalAlgebra.IsHomogeneous A.F.G x) : BirationalAlgebra.IsHomogeneous B.F.G (i x) := by
  obtain ⟨σ, hσ⟩ := hc.wt
  obtain ⟨l, hl⟩ := hx
  have := hσ l (fun _ => 0) x hl
  simp only [zpow_zero, Finset.prod_const_one, mul_one] at this
  exact ⟨_, this⟩

lemma isHomogeneous_mu {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N : ℕ} (hc : IsOneVariableCube A B i μ N) :
    BirationalAlgebra.IsHomogeneous B.F.G μ := by
  obtain ⟨σ, hσ⟩ := hc.wt
  have := hσ 0 (fun _ => 1) 1 A.F.G.one
  simp only [zpow_one, map_one, one_mul, Finset.univ_unique, Finset.prod_singleton] at this
  exact ⟨_, this⟩
end
end Desingularization.SemistableReduction.BallFamilies.HomogeneousCharts
