import Desingularization.SemistableReduction.SeriesFamilies.DominationComap
import Desingularization.SemistableReduction.LocalDominatingModels.LocalizedFrames
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.CubeCodimension
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ Desingularization.LogRegularModels.spec A) : A ≤ R := by
  obtain ⟨p, _, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

theorem le_normalize (A : Subalgebra k K) : A ≤ Desingularization.LogRegularModels.normalization A := by
  intro x hx
  exact Algebra.subset_adjoin (isIntegral_algebraMap (R := A) (A := K) (x := (⟨x, hx⟩ : A)))

theorem frame_ideal_subset (hV : BirationalAlgebra.NormalVarietyProperties k) {j : ℕ} (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) {R : Subalgebra k K} (hR : R ∈ F.X) :
    F.π R ⊆ R := by
  obtain ⟨A, hA, hRA, hAX⟩ := hV.pt F.var hR
  obtain ⟨S, _, hSA, _, hS⟩ := F.idl A hA hAX
  rw [hS R hRA]
  exact spanIn_subset_of_le R R le_rfl S (hSA.trans (le_of_mem_spec hRA))
end

section
variable {k : Type u} [Field k]

theorem exists_dominated_point_of_isCube (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K}
    {N : ι → ℕ} (hc : IsCube A B i v N) {z' : Subalgebra k B.K} (hz : z' ∈ B.F.X) :
    ∃ R ∈ A.F.X, Desingularization.LogRegularModels.Dominates z' (R.map i) ∧ IsLocalSubalgebra z' ∧ (∀ a, v a ∈ z') ∧
      ∀ a, ∀ g ∈ powIdeal A.F.π (N a) R, i g / v a ∈ z' := by
  rw [hc.X_eq] at hz
  obtain ⟨R, hR, hd, hspec⟩ := hz
  have hle := (le_normalize _).trans (le_of_mem_spec hspec)
  refine ⟨R, hR, hd, (hB.spec_iff.1 hspec).1, fun a => hle (Algebra.subset_adjoin (Or.inl (Or.inr ⟨a, rfl⟩))),
    fun a g hg => hle (Algebra.subset_adjoin (Or.inr (Set.mem_iUnion.2 ⟨a, ⟨g, hg, rfl⟩⟩)))⟩

theorem one_mem_mono_pull (hV : BirationalAlgebra.NormalVarietyProperties k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K}
    {N : ι → ℕ} (hc : IsCube A B i v N) (z' : Subalgebra k B.K) :
    (1 : B.K) ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback B.F.X B.F.π) z' := by
  apply mem_mono_pull_of_forall_mem_rad i A.F.X A.F.π B.F.X B.F.π hc.π_eq z' z'.one_mem one_ne_zero
  intro R hR hd f hf
  have hfz : i f ∈ z' := hd.1 ⟨f, frame_ideal_subset hV A.F hR hf, rfl⟩
  exact ⟨hfz, 1, (mem_spanIn_singleton_iff z' 1 _).2 ⟨i f, hfz, by simp⟩⟩

theorem eq_of_dominates_map (hV : BirationalAlgebra.NormalVarietyProperties k) {A B : LocalizedFrame k} (i : A.K →ₐ[k] B.K) {z' : Subalgebra k B.K} (hloc : IsLocalSubalgebra z')
    {R R'' : Subalgebra k A.K} (hR : R ∈ A.F.X) (hR'' : R'' ∈ A.F.X) (hd : Desingularization.LogRegularModels.Dominates z' (R.map i))
    (hd'' : Desingularization.LogRegularModels.Dominates z' (R''.map i)) : R'' = R :=
  hV.dom_eq A.F.var hR'' hR (isLocalSubalgebra_comap i z' hloc) (dominates_comap i R'' z' hd'') (dominates_comap i R z' hd)

theorem mem_pull_of_mem {K : Type u} [Field K] [Algebra k K] (W : Desingularization.LogRegularModels.Model k K) (J : Desingularization.LogRegularModels.IdealSheaf k K) {R : Subalgebra k K}
    (hR : R ∈ W) {f : K} (hf : f ∈ J R) : f ∈ Desingularization.LogRegularModels.pullback W J R :=
  Submodule.subset_span ⟨R, hR, dominates_refl R, hf⟩

theorem map_mem_mono_pull_of_isCube (hV : BirationalAlgebra.NormalVarietyProperties k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K}
    {N : ι → ℕ} (hc : IsCube A B i v N) {z' : Subalgebra k B.K} {R : Subalgebra k A.K} (hR : R ∈ A.F.X)
    (hd : Desingularization.LogRegularModels.Dominates z' (R.map i)) (hloc : IsLocalSubalgebra z') {n : A.K} (hn : n ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback A.F.X A.F.π) R) :
    i n ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback B.F.X B.F.π) z' := by
  apply mem_mono_pull_of_forall_mem_rad i A.F.X A.F.π B.F.X B.F.π hc.π_eq z' (hd.1 ⟨n, hn.1, rfl⟩) ((map_ne_zero i).2 hn.2.1)
  intro R'' hR'' hd'' f hf
  obtain rfl := eq_of_dominates_map hV i hloc hR hR'' hd hd''
  exact map_mem_rad i R'' z' hd.1 (hn.2.2 (mem_pull_of_mem _ _ hR hf))

theorem cubeCoord_mem_mono_pull (hV : BirationalAlgebra.NormalVarietyProperties k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K}
    {N : ι → ℕ} (hc : IsCube A B i v N) {z' : Subalgebra k B.K} {R : Subalgebra k A.K} (hR : R ∈ A.F.X)
    (hd : Desingularization.LogRegularModels.Dominates z' (R.map i)) (hloc : IsLocalSubalgebra z') (a : ι) (hv : v a ∈ z')
    (hpow : ∀ g ∈ powIdeal A.F.π (N a) R, i g / v a ∈ z') : v a ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback B.F.X B.F.π) z' := by
  have hv0 : v a ≠ 0 := hc.indep.ne_zero a
  apply mem_mono_pull_of_forall_mem_rad i A.F.X A.F.π B.F.X B.F.π hc.π_eq z' hv hv0
  intro R'' hR'' hd'' f hf
  obtain rfl := eq_of_dominates_map hV i hloc hR hR'' hd hd''
  have hfz : i f ∈ z' := hd.1 ⟨f, frame_ideal_subset hV A.F hR hf, rfl⟩
  have hp : f ^ N a ∈ powIdeal A.F.π (N a) R'' := by
    show f ^ N a ∈ ((Submodule.span R'' (A.F.π R'')) ^ N a : Submodule R'' A.K)
    exact Submodule.pow_mem_pow _ (Submodule.subset_span hf) _
  refine ⟨hfz, N a, (mem_spanIn_singleton_iff z' _ _).2 ⟨i (f ^ N a) / v a, hpow _ hp, ?_⟩⟩
  rw [div_mul_cancel₀ _ hv0, map_pow]
end
end Desingularization.SemistableReduction.BallFamilies.CubeCodimension
