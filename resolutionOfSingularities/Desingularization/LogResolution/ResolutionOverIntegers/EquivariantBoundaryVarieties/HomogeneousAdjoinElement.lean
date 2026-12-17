import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ProductAffineLine
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeVariety
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension
open scoped Pointwise
universe u

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L]

theorem mem_pow_iff_exists_prod {S : Set L} {n : ℕ} {x : L} :
    x ∈ S ^ n ↔ ∃ s : Fin n → L, (∀ i, s i ∈ S) ∧ x = ∏ i, s i := by
  rw [Set.mem_pow]
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨fun i => f i, fun i => (f i).2, by rw [List.prod_ofFn]⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨fun i => ⟨s i, hs i⟩, by rw [List.prod_ofFn]⟩

theorem prod_mem_piece_zero {j : ℕ} (G : TorusGrading k L j) :
    ∀ (n : ℕ) (s : Fin n → L), (∀ i, s i ∈ G.pc 0) → ∏ i, s i ∈ G.pc 0
  | 0, s, _ => by simpa using G.one
  | n + 1, s, h => by
    rw [Fin.prod_univ_succ]
    have := G.mul 0 0 _ _ (h 0) (prod_mem_piece_zero G n (fun i => s i.succ) (fun i => h i.succ))
    simpa using this

theorem forall_mem_pow_mem_piece_zero {j : ℕ} (G : TorusGrading k L j) {S : Set L} (h : ∀ f ∈ S, f ∈ G.pc 0) (n : ℕ) :
    ∀ f ∈ S ^ n, f ∈ G.pc 0 := by
  intro f hf
  obtain ⟨s, hs, rfl⟩ := mem_pow_iff_exists_prod.1 hf
  exact prod_mem_piece_zero G n s (fun i => h _ (hs i))

theorem pow_subset_of_subset {A : Subalgebra k L} {S : Set L} (h : S ⊆ A) (n : ℕ) : S ^ n ⊆ A := by
  intro f hf
  obtain ⟨s, hs, rfl⟩ := mem_pow_iff_exists_prod.1 hf
  exact prod_mem (fun i _ => h (hs i))

theorem idealPow_eq_spanIn_pow {π : IdealSheaf k L} {R : Subalgebra k L} {S : Set L} (h : π R = spanIn R S) (n : ℕ) :
    idealPow π n R = spanIn R (S ^ n) := by
  unfold idealPow
  rw [h]
  unfold spanIn
  rw [Submodule.span_eq, Submodule.span_pow]

theorem spanIn_subset_spanIn_of_le {A R : Subalgebra k L} (h : A ≤ R) {S : Set L} : spanIn A S ⊆ spanIn R S := by
  intro x hx
  have hx' : x ∈ Submodule.span A S := hx
  show x ∈ Submodule.span R S
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul r a _ ha =>
    have : r • a = (⟨(r : L), h r.2⟩ : R) • a := rfl
    rw [this]; exact Submodule.smul_mem _ _ ha

theorem spanIn_spanIn_of_le {A R : Subalgebra k L} (h : A ≤ R) (S : Set L) : spanIn R (spanIn A S) = spanIn R S := by
  unfold spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]; exact spanIn_subset_spanIn_of_le h
  · exact Submodule.span_mono Submodule.subset_span

theorem pow_subset_spanIn_pow {A : Subalgebra k L} {S T : Set L} (h : S ⊆ spanIn A T) (n : ℕ) :
    S ^ n ⊆ spanIn A (T ^ n) := by
  unfold spanIn
  rw [← Submodule.span_pow]
  exact (Set.pow_subset_pow_left h).trans (Submodule.pow_subset_pow _)

theorem exists_ne_zero_of_mem_spanIn {R : Subalgebra k L} {S : Set L} {f : L} (hf : f ∈ spanIn R S) (h0 : f ≠ 0) :
    ∃ s ∈ S, s ≠ 0 := by
  by_contra hc
  push_neg at hc
  have : Submodule.span R S = ⊥ := Submodule.span_eq_bot.2 hc
  have hf' : f ∈ Submodule.span R S := hf
  rw [this, Submodule.mem_bot] at hf'
  exact h0 hf'

theorem isHomogeneous_bot {j : ℕ} (G : TorusGrading k L j) : G.IsHomogeneous (⊥ : Subalgebra k L) := by
  intro x hx
  have hx' : x ∈ (⊥ : Subalgebra k L) := hx
  obtain ⟨r, rfl⟩ := Algebra.mem_bot.1 hx'
  have h0 : algebraMap k L r ∈ G.pc 0 ⊓ Subalgebra.toSubmodule ⊥ := by
    refine Submodule.mem_inf.2 ⟨?_, Subalgebra.algebraMap_mem _ r⟩
    rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ r G.one
  exact Submodule.mem_iSup_of_mem 0 h0
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

theorem algebraMap_mem_piece_snoc_zero {j : ℕ} {G : TorusGrading k K j} {G' : TorusGrading k K' (j + 1)} {μ : K'} (hG' : G'.pc = extendedGradingPiece G μ)
    {l : Fin j → ℤ} {f : K} (hf : f ∈ G.pc l) : algebraMap K K' f ∈ G'.pc (Fin.snoc l 0) := by
  rw [hG']
  refine ⟨algebraMap K K' f, ⟨f, ?_, rfl⟩, ?_⟩
  · simpa [extendedGradingPiece] using hf
  · simp

theorem mem_piece_snoc_zero_one {j : ℕ} {G : TorusGrading k K j} {G' : TorusGrading k K' (j + 1)} {μ : K'} (hG' : G'.pc = extendedGradingPiece G μ) :
    μ ∈ G'.pc (Fin.snoc 0 1) := by
  rw [hG']
  refine ⟨1, ⟨1, ?_, by simp⟩, ?_⟩
  · have : Fin.init (Fin.snoc (0 : Fin j → ℤ) (1 : ℤ) : Fin (j + 1) → ℤ) = 0 := Fin.init_snoc _ _
    rw [this]; exact G.one
  · simp

theorem isHomogeneous_adjoinElement [FaithfulSMul k K] (hG : GradingProperties k) {j : ℕ} {G : TorusGrading k K j} {G' : TorusGrading k K' (j + 1)}
    {μ : K'} (hG' : G'.pc = extendedGradingPiece G μ) {A : Subalgebra k K} (hA : G.IsHomogeneous A) (hAfg : A.FG) :
    G'.IsHomogeneous (adjoinElement A μ) := by
  have : FaithfulSMul k K' := faithfulSMul_extensionField (K := K)
  obtain ⟨T, -, hT, rfl⟩ := hG.gens hA hAfg
  have heq : adjoinElement (Algebra.adjoin k T) μ =
      Algebra.adjoin k (((⊥ : Subalgebra k K') : Set K') ∪ (algebraMap K K' '' T ∪ {μ})) := by
    apply le_antisymm
    · apply Algebra.adjoin_le
      rintro _ (⟨a, ha, rfl⟩ | hx)
      · have h1 : (IsScalarTower.toAlgHom k K K') a ∈
            (Algebra.adjoin k T).map (IsScalarTower.toAlgHom k K K') := ⟨a, ha, rfl⟩
        rw [AlgHom.map_adjoin] at h1
        exact Algebra.adjoin_mono (fun y hy => Or.inr (Or.inl hy)) h1
      · rw [Set.mem_singleton_iff.1 hx]; exact Algebra.subset_adjoin (Or.inr (Or.inr rfl))
    · apply Algebra.adjoin_le
      rintro _ (hx | ⟨t, ht, rfl⟩ | hx)
      · obtain ⟨r, rfl⟩ := Algebra.mem_bot.1 hx; exact Subalgebra.algebraMap_mem _ r
      · exact mapToExtensionField_le_adjoinElement _ μ (algebraMap_mem_mapToExtensionField (Algebra.subset_adjoin ht))
      · rw [Set.mem_singleton_iff.1 hx]; exact mem_adjoinElement_self _ μ
  rw [heq]
  refine hG.adjoin (isHomogeneous_bot G') ?_
  rintro _ (⟨t, ht, rfl⟩ | hx)
  · obtain ⟨l, hl⟩ := hT t ht
    exact ⟨_, algebraMap_mem_piece_snoc_zero hG' hl⟩
  · rw [Set.mem_singleton_iff.1 hx]; exact ⟨_, mem_piece_snoc_zero_one hG'⟩
end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeVariety
