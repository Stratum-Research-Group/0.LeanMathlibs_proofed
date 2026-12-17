import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.GermBaseDefs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.TrivialNormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.StarIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ProductAffineLine
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FramePointsOverBase
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem comapBase_self (R : Subalgebra k K) : comapBase (K' := K) R = R := by
  ext x
  change (IsScalarTower.toAlgHom k K K) x ∈ R ↔ _
  rw [IsScalarTower.coe_toAlgHom']; rfl

theorem mapToExtensionField_self (A : Subalgebra k K) : mapToExtensionField (K' := K) A = A := by
  ext x
  unfold mapToExtensionField
  rw [Subalgebra.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩; rw [IsScalarTower.coe_toAlgHom']; exact hy
  · intro hx; exact ⟨x, hx, by rw [IsScalarTower.coe_toAlgHom']; rfl⟩

theorem pullToExtension_self (X : PointSpace k K) (J : IdealSheaf k K) (R' : Subalgebra k K) :
    pullToExtension (K' := K) X J R' = pullback X J R' := by
  unfold pullToExtension pullback
  rw [comapBase_self]
  congr 1
  ext f
  simp

theorem mem_piece_zero (G : TorusGrading k K 0) (f : K) : f ∈ G.pc 0 := by
  obtain ⟨a, ha, b, hb, -, rfl⟩ := G.frac f
  have hs : (⨆ l, G.pc l) = G.pc 0 :=
    le_antisymm (iSup_le fun l => by rw [Subsingleton.elim l 0]) (le_iSup _ 0)
  rw [hs] at ha hb
  have := G.mul 0 (-0) a b⁻¹ ha (G.inv 0 b hb)
  simpa [div_eq_mul_inv] using this

variable [FaithfulSMul k K]

theorem isHomogeneousIdeal_unitIdeal {j : ℕ} (G : TorusGrading k K j) (V : PointSpace k K) : G.IsHomogeneousIdeal V unitIdeal :=
  fun A _ _ _ => ⟨{1}, Set.singleton_subset_iff.2 A.one_mem,
    fun f hf => ⟨0, by rw [Set.mem_singleton_iff.1 hf]; exact G.one⟩,
    fun R _ => (ToricResolution.SimplicialReduction.spanIn_singleton_one R).symm⟩

theorem prodAffineSpace_fin_zero (X : PointSpace k K) (hX : IsNormalVariety X) (v : Fin 0 → K) : prodAffineSpace (K' := K) X v = X := by
  have key : ∀ A : Subalgebra k K,
      Algebra.adjoin k (((mapToExtensionField (K' := K) A : Subalgebra k K) : Set K) ∪ Set.range v) = A := fun A => by
    rw [Set.range_eq_empty, Set.union_empty, mapToExtensionField_self, Algebra.adjoin_eq]
  ext R
  constructor
  · rintro ⟨A, -, hAX, hR⟩
    rw [key] at hR; exact hAX hR
  · intro hR
    obtain ⟨A, hA, hRA, hAX⟩ := ToricResolution.SimplicialReduction.exists_isNormalAffineChart_mem_spec_subset hX hR
    exact ⟨A, hA, hAX, by rw [key]; exact hRA⟩

theorem isMonomialIdealAt_unitIdeal_of_fin_zero (X : PointSpace k K) (hX : IsNormalVariety X) (π : IdealSheaf k K) (hπ : IsCoherentIdeal X π) (v : Fin 0 → K)
    (R' : Subalgebra k K) : IsMonomialIdealAt (productBoundaryIdeal (K' := K) X π v) unitIdeal R' := by
  have hsub : productBoundaryIdeal (K' := K) X π v R' ⊆ R' := by
    apply ToricResolution.SimplicialReduction.spanIn_subset_of_subset
    rintro _ ⟨g, hg, rfl⟩
    rw [pullToExtension_self] at hg
    simpa using ToricResolution.SimplicialReduction.pullback_apply_subset hX hπ R' hg
  have h1 : (1 : K) ∈ boundaryMonoid (productBoundaryIdeal (K' := K) X π v) R' :=
    ⟨R'.one_mem, one_ne_zero, fun f hf => (⟨hsub hf, 1, by
      rw [pow_one, ToricResolution.SimplicialReduction.spanIn_singleton_one]; exact hsub hf⟩ : f ∈ R' ∧ ∃ n : ℕ, f ^ n ∈ spanIn R' {(1 : K)})⟩
  show (R' : Set K) = spanIn R' ((R' : Set K) ∩ boundaryMonoid _ R')
  apply Set.Subset.antisymm
  · intro x hx
    rw [← ToricResolution.SimplicialReduction.spanIn_singleton_one R'] at hx
    have hs : ({(1 : K)} : Set K) ⊆ (R' : Set K) ∩ boundaryMonoid (productBoundaryIdeal (K' := K) X π v) R' :=
      Set.singleton_subset_iff.2 ⟨R'.one_mem, h1⟩
    exact Submodule.span_mono hs hx
  · exact ToricResolution.SimplicialReduction.spanIn_subset_of_subset Set.inter_subset_left
end

section
variable {k : Type u} [CommRing k] [IsDomain k] [IsDiscreteValuationRing k] [CharZero k]
  {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]

noncomputable def levelZero (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K) : FrameOverBase B.F 0 K where
  F := B.F
  v := Fin.elim0
  indep := algebraicIndependent_empty_type
  gen := by
    rw [eq_top_iff]; intro x _
    simpa using IntermediateField.algebraMap_mem
      (IntermediateField.adjoin K (Set.range (Fin.elim0 : Fin 0 → K))) x
  deg0 f := mem_piece_zero _ _
  degv i := i.elim0
  piEq R' h := by rw [pullToExtension_self, (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionHypotheses.idealSheafProperties k).pull_self B.F.var B.F.idl h]
  pEq := rfl
  cond _ _ := True
  tube w' := by
    constructor
    · intro h; exact ⟨h.1, w', ⟨(comapBase_self _).symm, fun f => rfl⟩, h, trivial⟩
    · rintro ⟨-, w, ⟨hR, hv⟩, hw, -⟩
      rw [comapBase_self] at hR
      have hv' : w.v = w'.v := funext fun f => hv f
      have : w = w' := by
        cases w; cases w'; simp only at hR hv'; subst hR; subst hv'; rfl
      rwa [← this]
  vpos _ _ _ _ i := i.elim0
  good R h := by obtain ⟨C, -⟩ := (B.snc R h).1; exact ⟨C⟩
  exists_isOpenSubspace_normalizedBlowup := ⟨unitIdeal, ToricResolution.SimplicialReduction.isCoherentIdeal_unitIdeal _, isHomogeneousIdeal_unitIdeal _ _,
    fun R' _ => isMonomialIdealAt_unitIdeal_of_fin_zero B.F.X B.F.var B.F.π B.F.idl _ R', by
      rw [prodAffineSpace_fin_zero B.F.X B.F.var, ToricResolution.SimplicialReduction.normalizedBlowup_unitIdeal (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionHypotheses.normalizedBlowupProperties k) (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionHypotheses.chartAxioms k) B.F.var]
      exact ToricResolution.StarShape.isOpenSubspace_self B.F.var⟩

theorem levelZero_frame (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K) : (levelZero B).F = B.F := rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower
