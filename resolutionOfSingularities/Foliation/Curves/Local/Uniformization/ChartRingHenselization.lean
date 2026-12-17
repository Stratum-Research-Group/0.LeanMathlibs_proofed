import Foliation.Curves.Local.Uniformization.ChartLocalRings
import Foliation.Curves.Local.Uniformization.EnlargeResidueField
import Foliation.Curves.Local.Uniformization.SubalgebraInterField
import Foliation.Curves.Local.Derivations.ChartCoordinates
import Foliation.Curves.Local.Derivations.HenselianSubringsOfUnitBall

universe u

namespace Foliation.Curves.Local.Uniformization

open Derivations Uniformization

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

theorem R_le_of_isDominatedHenselianSubring (c : TowerChart F T) {H : Subalgebra k Ω} (hH : IsDominatedHenselianSubring H)
    (hA : (chartResiduePolyRing c : Set Ω) ⊆ H) : ∀ j, c.stageRing j ≤ H := by
  have hkap : (c.residueField : Set Ω) ⊆ H := fun x hx =>
    hA (Algebra.subset_adjoin (Or.inl (Or.inl hx)))
  have hxp : ∀ i, c.monomial i ∈ H := fun i => hA (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩)))
  have hu : ∀ p, c.normalizedCoord p ∈ H := fun p => hA (Algebra.subset_adjoin (Or.inr ⟨p, rfl⟩))
  intro j
  induction j with
  | zero =>
    rw [ring_zero_eq]
    exact henselizationIn_le (Set.union_subset hkap (by rintro _ ⟨i, rfl⟩; exact hxp i)) hH
  | succ j ih =>
    rw [ring_succ_eq]
    split_ifs with h
    · exact henselizationIn_le (Set.union_subset ih (by rintro _ ⟨t, rfl⟩; exact hu _)) hH
    · exact ih

theorem chartResiduePolyRing_le_R (hC7 : ChartRingsRegularHenselisation K F) (hT : T.IsBlockTower F) {c : TowerChart F T} (hc : c.IsTowerChart) :
    chartResiduePolyRing c ≤ c.stageRing T.numBlocks := by
  have hkap := ((hC7 T hT c hc).2 T.numBlocks le_rfl).2.2.2.2.2.2.2.2.2.1
  refine Algebra.adjoin_le ?_
  rintro x ((hx | ⟨i, rfl⟩) | ⟨p, rfl⟩)
  · exact hkap hx
  · exact chartParam_mem_ring c i _
  · exact uParam_mem_ring c p p.1.2

theorem R_eq_henselizationIn_chartResiduePolyRing (hC7 : ChartRingsRegularHenselisation K F) (hT : T.IsBlockTower F) {c : TowerChart F T} (hc : c.IsTowerChart) :
    c.stageRing T.numBlocks = henselizationIn k (chartResiduePolyRing c : Set Ω) := by
  have hH : IsDominatedHenselianSubring (c.stageRing T.numBlocks) := ((hC7 T hT c hc).2 T.numBlocks le_rfl).2.1
  refine le_antisymm (le_sInf fun H hH' => R_le_of_isDominatedHenselianSubring c hH'.2 hH'.1 T.numBlocks) ?_
  exact henselizationIn_le (chartResiduePolyRing_le_R hC7 hT hc) hH

theorem norm_le_one_of_mem_chartResiduePolyRing (hC7 : ChartRingsRegularHenselisation K F) (hT : T.IsBlockTower F) {c : TowerChart F T} (hc : c.IsTowerChart) :
    ∀ s ∈ chartResiduePolyRing c, ‖s‖ ≤ 1 := fun s hs =>
  (((hC7 T hT c hc).2 T.numBlocks le_rfl).1 (chartResiduePolyRing_le_R hC7 hT hc hs)).2

section IntClosed

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

def ringEquivOfCarrierEq {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] [Algebra R₁ Ω] [Algebra R₂ Ω]
    (A : Subalgebra R₁ Ω) (B : Subalgebra R₂ Ω) (h : (A : Set Ω) = (B : Set Ω)) : A ≃+* B where
  toFun x := ⟨x, by rw [← SetLike.mem_coe, ← h]; exact x.2⟩
  invFun x := ⟨x, by rw [← SetLike.mem_coe, h]; exact x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem coe_chartResiduePolyRing_eq (hc : TowerChart F T) :
    (chartResiduePolyRing hc : Set Ω) = (Algebra.adjoin hc.residueField (Set.range (hc.coordinates T.numBlocks)) : Set Ω) := by
  set c := hc
  have hr : Set.range (c.coordinates T.numBlocks) = Set.range c.monomial ∪ Set.range c.normalizedCoord := by
    rw [TowerChart.range_coordinates]
    congr 1
    ext v
    exact ⟨fun ⟨p, _, hp⟩ => ⟨p, hp⟩, fun ⟨p, hp⟩ => ⟨p, p.1.2, hp⟩⟩
  have h1 : chartResiduePolyRing c ≤ (Algebra.adjoin c.residueField (Set.range (c.coordinates T.numBlocks))).restrictScalars k := by
    refine Algebra.adjoin_le ?_
    rintro x ((hx | hx) | hx)
    · rw [SetLike.mem_coe, Subalgebra.mem_restrictScalars]
      exact (Algebra.adjoin c.residueField (Set.range (c.coordinates T.numBlocks))).algebraMap_mem (⟨x, hx⟩ : c.residueField)
    · rw [SetLike.mem_coe, Subalgebra.mem_restrictScalars]
      exact Algebra.subset_adjoin (by rw [hr]; exact Or.inl hx)
    · rw [SetLike.mem_coe, Subalgebra.mem_restrictScalars]
      exact Algebra.subset_adjoin (by rw [hr]; exact Or.inr hx)
  refine Set.Subset.antisymm (fun x hx => ?_) (fun x hx => ?_)
  · have := h1 hx
    rwa [Subalgebra.mem_restrictScalars] at this
  · rw [SetLike.mem_coe] at hx ⊢
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rw [hr] at hx
      rcases hx with hx | hx
      · exact Algebra.subset_adjoin (Or.inl (Or.inr hx))
      · exact Algebra.subset_adjoin (Or.inr hx)
    | algebraMap r => exact Algebra.subset_adjoin (Or.inl (Or.inl r.2))
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy

theorem isIntegrallyClosed_chartResiduePolyRing (hstd : IsStandardFramedSetup K F) (hL1 : MonomialExpansionFacts K F) (hT : T.IsBlockTower F) {c : TowerChart F T}
    (hc : c.IsTowerChart) : IsIntegrallyClosed (chartResiduePolyRing c) := by
  have hind := c.algebraicIndependent_coordinates hstd hL1 hT hc T.numBlocks le_rfl
  let e1 : MvPolynomial (ChartCoordIndex F T T.numBlocks) c.residueField ≃+*
      Algebra.adjoin c.residueField (Set.range (c.coordinates T.numBlocks)) := (hind.aevalEquiv).toRingEquiv
  let e2 : chartResiduePolyRing c ≃+* Algebra.adjoin c.residueField (Set.range (c.coordinates T.numBlocks)) :=
    ringEquivOfCarrierEq (chartResiduePolyRing c) (Algebra.adjoin c.residueField (Set.range (c.coordinates T.numBlocks))) (coe_chartResiduePolyRing_eq c)
  have : UniqueFactorizationMonoid (MvPolynomial (ChartCoordIndex F T T.numBlocks) c.residueField) :=
    MvPolynomial.uniqueFactorizationMonoid (ChartCoordIndex F T T.numBlocks)
  have : IsIntegrallyClosed (MvPolynomial (ChartCoordIndex F T T.numBlocks) c.residueField) :=
    UniqueFactorizationMonoid.instIsIntegrallyClosed
  exact IsIntegrallyClosed.of_equiv (e1.trans e2.symm)

end IntClosed

end Foliation.Curves.Local.Uniformization
