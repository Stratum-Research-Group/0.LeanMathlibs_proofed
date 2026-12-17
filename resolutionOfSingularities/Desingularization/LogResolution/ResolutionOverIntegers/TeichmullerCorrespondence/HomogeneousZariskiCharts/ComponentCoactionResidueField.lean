import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.TorusCoaction
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.IdempotentComponentsModP
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.EtaleChartConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ComponentModPIsGraded
open AddMonoidAlgebra MvPolynomial Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {Λ : Type u} [CommRing Λ] {r N c n : ℕ} (w : Fin r ⊕ Fin N → (Fin n → ℤ)) (f : Fin c → PresentationRing Λ r N)
  (δ : PresentationRing Λ r N) (hf : ∀ i, ∃ e, IsWeightedHomogeneous w (f i) e) (hδ : IsWeightedHomogeneous w δ 0)
  (p : ℕ) (ε : LocalizedQuotientRing f δ) (hε : ε ^ 2 - ε ∈ Ideal.span {((p : ℕ) : LocalizedQuotientRing f δ)})

theorem componentCoaction_of_isWeightedHomogeneous {a : PresentationRing Λ r N} {e : Fin n → ℤ} (ha : IsWeightedHomogeneous w a e) :
    componentCoaction w f δ hf hδ p ε hε (idempotentComponentMk f δ p ε (toLocalizedQuotient f δ a)) = single e (idempotentComponentMk f δ p ε (toLocalizedQuotient f δ a)) := by
  rw [componentCoaction_idempotentComponentMk, torusCoaction_of_isWeightedHomogeneous w f δ hf hδ ha, mapRingHom_single]
end

theorem exists_isWeightedHomogeneous_of_mem_piece {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K] {n r N : ℕ} (G : TorusGrading Λ K n)
    (AA : Subalgebra Λ K) (w : Fin r ⊕ Fin N → (Fin n → ℤ)) (ψ : PresentationRing Λ r N →ₐ[Λ] AA)
    (hψ : Function.Surjective ψ) (hX : ∀ v, ((ψ (MvPolynomial.X v) : AA) : K) ∈ G.pc (w v)) (y : AA)
    (e : Fin n → ℤ) (hy : (y : K) ∈ G.pc e) :
    ∃ x : PresentationRing Λ r N, IsWeightedHomogeneous w x e ∧ ψ x = y := by
  classical
  obtain ⟨x, rfl⟩ := hψ y
  let χ : PresentationRing Λ r N →+* K := (AA.val : AA →ₐ[Λ] K).toRingHom.comp (ψ : PresentationRing Λ r N →+* AA)
  have hχ : ∀ z, χ z = ((ψ z : AA) : K) := fun _ => rfl
  have hC : ∀ a, χ (C a) ∈ G.pc 0 := fun a => by
    rw [hχ, MvPolynomial.algHom_C, Subalgebra.coe_algebraMap, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ G.one
  have hXχ : ∀ v, χ (X v) ∈ G.pc (w v) := fun v => by rw [hχ]; exact hX v
  have hcomp : ∀ d, χ (weightedHomogeneousComponent w d x) ∈ G.pc d := fun d =>
    EtaleGradedChartConstruction.map_mem_piece_of_isWeightedHomogeneous G w χ hC hXχ (weightedHomogeneousComponent_isWeightedHomogeneous d x)
  have hfin : (Function.support fun d => weightedHomogeneousComponent w d x).Finite :=
    weightedHomogeneousComponent_finsupp x
  have hsum : x = ∑ d ∈ insert e hfin.toFinset, weightedHomogeneousComponent w d x := by
    conv_lhs => rw [← sum_weightedHomogeneousComponent (w := w) x]
    refine finsum_eq_sum_of_support_subset _ ?_
    intro d hd
    simp only [Finset.coe_insert, Set.Finite.coe_toFinset]
    exact Set.mem_insert_of_mem _ hd
  refine ⟨weightedHomogeneousComponent w e x, weightedHomogeneousComponent_isWeightedHomogeneous e x, ?_⟩
  apply Subtype.ext
  show χ (weightedHomogeneousComponent w e x) = χ x
  have hsplit : χ x = χ (weightedHomogeneousComponent w e x) +
      ∑ d ∈ (insert e hfin.toFinset).erase e, χ (weightedHomogeneousComponent w d x) := by
    conv_lhs => rw [hsum]
    rw [map_sum]
    exact (Finset.add_sum_erase (insert e hfin.toFinset) (fun d => χ (weightedHomogeneousComponent w d x))
      (Finset.mem_insert_self _ _)).symm
  have hrest_mem : ∑ d ∈ (insert e hfin.toFinset).erase e, χ (weightedHomogeneousComponent w d x) ∈
      ⨆ j, ⨆ (_ : j ≠ e), G.pc j :=
    Submodule.sum_mem _ fun d hd =>
      Submodule.mem_iSup_of_mem d (Submodule.mem_iSup_of_mem (Finset.ne_of_mem_erase hd) (hcomp d))
  have hrest_e : ∑ d ∈ (insert e hfin.toFinset).erase e, χ (weightedHomogeneousComponent w d x) ∈ G.pc e := by
    have : ∑ d ∈ (insert e hfin.toFinset).erase e, χ (weightedHomogeneousComponent w d x) =
        χ x - χ (weightedHomogeneousComponent w e x) := by rw [hsplit]; ring
    rw [this]; exact Submodule.sub_mem _ hy (hcomp e)
  have h0 := (Submodule.disjoint_def.1 (G.indep e)) _ hrest_e hrest_mem
  rw [hsplit, h0, add_zero]

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ComponentModPIsGraded
