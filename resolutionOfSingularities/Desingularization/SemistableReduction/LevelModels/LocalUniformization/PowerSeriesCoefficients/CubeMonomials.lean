import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.DominationComap
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.FramesAndCubes
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeMonomials
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem le_of_mem_spec {A R : Subalgebra vk.integer K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨p, _, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

theorem le_normalization (A : Subalgebra vk.integer K) : A ≤ GlobalPrincipalization.normalization A := by
  intro x hx
  exact Algebra.subset_adjoin (isIntegral_algebraMap (R := A) (A := K) (x := (⟨x, hx⟩ : A)))

theorem boundaryIdeal_subset (hV : CommutativeAlgebra.VarietyProperties vk) {j : ℕ} (F : EquivariantVarietyWithBoundary vk K j) {R : Subalgebra vk.integer K} (hR : R ∈ F.X) :
    F.π R ⊆ R := by
  obtain ⟨A, hA, hRA, hAX⟩ := hV.pt F.var hR
  obtain ⟨S, _, hSA, _, hS⟩ := F.idl A hA hAX
  rw [hS R hRA]
  exact span_subset_of_subset R R le_rfl S (hSA.trans (le_of_mem_spec hRA))
end

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem exists_dominated_point_of_isCube (hB : CommutativeAlgebra.SpecLocalizationProperties vk) {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K}
    {N : ι → ℕ} (hc : IsCube A B i v N) {z' : Subalgebra vk.integer B.K} (hz : z' ∈ B.F.X) :
    ∃ R ∈ A.F.X, Dominates z' (R.map (i.restrictScalars vk.integer)) ∧ IsLocalSubalgebra z' ∧ (∀ a, v a ∈ z') ∧
      ∀ a, ∀ g ∈ idealPow A.F.π (N a) R, i g / v a ∈ z' := by
  rw [hc.X_eq] at hz
  obtain ⟨R, hR, hd, hspec⟩ := hz
  have hle := (le_normalization _).trans (le_of_mem_spec hspec)
  refine ⟨R, hR, hd, (hB.spec_iff.1 hspec).1, fun a => hle (Algebra.subset_adjoin (Or.inl (Or.inr ⟨a, rfl⟩))),
    fun a g hg => hle (Algebra.subset_adjoin (Or.inr (Set.mem_iUnion.2 ⟨a, ⟨g, hg, rfl⟩⟩)))⟩

theorem one_mem_monomials_of_isCube (hV : CommutativeAlgebra.VarietyProperties vk) {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K}
    {N : ι → ℕ} (hc : IsCube A B i v N) (z' : Subalgebra vk.integer B.K) :
    (1 : B.K) ∈ monomials (pullback B.F.X B.F.π) z' := by
  apply mem_monomials_pullback_of_pullbackIdeal i A.F.X A.F.π B.F.X B.F.π hc.π_eq z' z'.one_mem one_ne_zero
  intro R hR hd f hf
  have hfz : i f ∈ z' := hd.1 ⟨f, boundaryIdeal_subset hV A.F hR hf, rfl⟩
  exact ⟨hfz, 1, (mem_span_singleton_iff z' 1 _).2 ⟨i f, hfz, by simp⟩⟩

theorem eq_of_dominates_map (hV : CommutativeAlgebra.VarietyProperties vk) {A B : LocalizedFrame vk} (i : A.K →ₐ[k] B.K) {z' : Subalgebra vk.integer B.K} (hloc : IsLocalSubalgebra z')
    {R R'' : Subalgebra vk.integer A.K} (hR : R ∈ A.F.X) (hR'' : R'' ∈ A.F.X) (hd : Dominates z' (R.map (i.restrictScalars vk.integer)))
    (hd'' : Dominates z' (R''.map (i.restrictScalars vk.integer))) : R'' = R :=
  hV.dom_eq A.F.var hR'' hR (isLocalSubalgebra_comap i z' hloc) (dominates_comap i R'' z' hd'') (dominates_comap i R z' hd)

theorem mem_pullback_of_mem {K : Type u} [Field K] [Algebra k K] (W : ModelSpace vk K) (J : IdealSheaf vk K) {R : Subalgebra vk.integer K}
    (hR : R ∈ W) {f : K} (hf : f ∈ J R) : f ∈ pullback W J R :=
  Submodule.subset_span ⟨R, hR, dominates_refl R, hf⟩

theorem map_mem_monomials_of_isCube (hV : CommutativeAlgebra.VarietyProperties vk) {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K}
    {N : ι → ℕ} (hc : IsCube A B i v N) {z' : Subalgebra vk.integer B.K} {R : Subalgebra vk.integer A.K} (hR : R ∈ A.F.X)
    (hd : Dominates z' (R.map (i.restrictScalars vk.integer))) (hloc : IsLocalSubalgebra z') {n : A.K} (hn : n ∈ monomials (pullback A.F.X A.F.π) R) :
    i n ∈ monomials (pullback B.F.X B.F.π) z' := by
  apply mem_monomials_pullback_of_pullbackIdeal i A.F.X A.F.π B.F.X B.F.π hc.π_eq z' (hd.1 ⟨n, hn.1, rfl⟩) ((map_ne_zero i).2 hn.2.1)
  intro R'' hR'' hd'' f hf
  obtain rfl := eq_of_dominates_map hV i hloc hR hR'' hd hd''
  exact map_mem_radical_singleton i R'' z' hd.1 (hn.2.2 (mem_pullback_of_mem _ _ hR hf))

theorem variable_mem_monomials_of_isCube (hV : CommutativeAlgebra.VarietyProperties vk) {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K}
    {N : ι → ℕ} (hc : IsCube A B i v N) {z' : Subalgebra vk.integer B.K} {R : Subalgebra vk.integer A.K} (hR : R ∈ A.F.X)
    (hd : Dominates z' (R.map (i.restrictScalars vk.integer))) (hloc : IsLocalSubalgebra z') (a : ι) (hv : v a ∈ z')
    (hpow : ∀ g ∈ idealPow A.F.π (N a) R, i g / v a ∈ z') : v a ∈ monomials (pullback B.F.X B.F.π) z' := by
  have hv0 : v a ≠ 0 := hc.indep.ne_zero a
  apply mem_monomials_pullback_of_pullbackIdeal i A.F.X A.F.π B.F.X B.F.π hc.π_eq z' hv hv0
  intro R'' hR'' hd'' f hf
  obtain rfl := eq_of_dominates_map hV i hloc hR hR'' hd hd''
  have hfz : i f ∈ z' := hd.1 ⟨f, boundaryIdeal_subset hV A.F hR hf, rfl⟩
  have hp : f ^ N a ∈ idealPow A.F.π (N a) R'' := by
    show f ^ N a ∈ ((Submodule.span R'' (A.F.π R'')) ^ N a : Submodule R'' A.K)
    exact Submodule.pow_mem_pow _ (Submodule.subset_span hf) _
  refine ⟨hfz, N a, (mem_span_singleton_iff z' _ _).2 ⟨i (f ^ N a) / v a, hpow _ hp, ?_⟩⟩
  rw [div_mul_cancel₀ _ hv0, map_pow]
end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeMonomials
