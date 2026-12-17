import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.MonicQuotients
namespace Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.ShearSubstitutions
universe u

section

open MvPolynomial

variable {C : Type u} [CommRing C] {r : ℕ} (l : Fin r → C) (Sset : Finset (Fin r))

noncomputable abbrev _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexRelation : Fin r → MvPolynomial (Fin r ⊕ Fin r) C := fun D =>
  if D ∈ Sset then MvPolynomial.C (l D) - MvPolynomial.X (Sum.inl D) ^ 2 * MvPolynomial.X (Sum.inr D)
  else MvPolynomial.X (Sum.inr D)

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.shearSubst : Fin r ⊕ Fin r → MvPolynomial (Fin r ⊕ Fin r) C :=
  Sum.elim (fun D => X (Sum.inl D))
    (fun D => if D ∈ Sset then X (Sum.inr D) - X (Sum.inl D) else X (Sum.inl D) - X (Sum.inr D))

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.shearSubstInv : Fin r ⊕ Fin r → MvPolynomial (Fin r ⊕ Fin r) C :=
  Sum.elim (fun D => X (Sum.inl D))
    (fun D => if D ∈ Sset then X (Sum.inr D) + X (Sum.inl D) else X (Sum.inl D) - X (Sum.inr D))

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.aeval_shearSubst_comp_aeval_shearSubstInv : (aeval (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.shearSubst (C := C) Sset)).comp (aeval (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.shearSubstInv Sset)) = AlgHom.id C _ := by
  apply MvPolynomial.algHom_ext
  intro i
  cases i with
  | inl D => simp [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.shearSubst, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.shearSubstInv]
  | inr D =>
    simp only [AlgHom.comp_apply, aeval_X, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.shearSubstInv, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.shearSubst, Sum.elim_inr, AlgHom.id_apply]
    split_ifs with h
    · simp [h]
    · simp [h]

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.aeval_shearSubstInv_comp_aeval_shearSubst : (aeval (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.shearSubstInv (C := C) Sset)).comp (aeval (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.shearSubst Sset)) = AlgHom.id C _ := by
  apply MvPolynomial.algHom_ext
  intro i
  cases i with
  | inl D => simp [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.shearSubst, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.shearSubstInv]
  | inr D =>
    simp only [AlgHom.comp_apply, aeval_X, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.shearSubstInv, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.shearSubst, Sum.elim_inr, AlgHom.id_apply]
    split_ifs with h
    · simp [h]
    · simp [h]

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexVariableEquiv : MvPolynomial (Fin r ⊕ Fin r) C ≃ₐ[C] MvPolynomial (Fin r) (MvPolynomial (Fin r) C) :=
  (AlgEquiv.ofAlgHom (aeval (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.shearSubst Sset)) (aeval (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.shearSubstInv Sset)) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.aeval_shearSubst_comp_aeval_shearSubstInv Sset) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.aeval_shearSubstInv_comp_aeval_shearSubst Sset)).trans
    (sumAlgEquiv C (Fin r) (Fin r))

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexPolynomial : Fin r → Polynomial (MvPolynomial (Fin r) C) := fun D =>
  if D ∈ Sset then Polynomial.X ^ 3 - Polynomial.C (X D) * Polynomial.X ^ 2 + Polynomial.C (MvPolynomial.C (l D))
  else Polynomial.X - Polynomial.C (X D)

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexPolynomial_monic (D : Fin r) : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexPolynomial l Sset D).Monic := by
  unfold _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexPolynomial
  split_ifs
  · monicity!
  · exact Polynomial.monic_X_sub_C _

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexVariableEquiv_vertexRelation (D : Fin r) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexVariableEquiv Sset (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexRelation l Sset D) = Polynomial.aeval (X D) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexPolynomial l Sset D) := by
  simp only [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexRelation, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexPolynomial]
  split_ifs with h
  · simp [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexVariableEquiv, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.shearSubst, h, sumAlgEquiv_X_inl, sumAlgEquiv_X_inr, sumAlgEquiv_C_inl]
    ring
  · simp [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexVariableEquiv, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.shearSubst, h, sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.monicIdeal_vertexPolynomial_eq_map :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.monicIdeal (MvPolynomial (Fin r) C) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexPolynomial l Sset) =
      (Ideal.span (Set.range (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexRelation l Sset))).map ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexVariableEquiv (C := C) Sset : MvPolynomial (Fin r ⊕ Fin r) C ≃ₐ[C] _) : MvPolynomial (Fin r ⊕ Fin r) C →+* _) := by
  rw [Ideal.map_span, ← Set.range_comp]
  refine congrArg Ideal.span (congrArg Set.range (funext fun D => ?_))
  exact (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexVariableEquiv_vertexRelation l Sset D).symm

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexRing_flat : Module.Flat C (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRing l Sset) := by
  haveI : Module.Flat (MvPolynomial (Fin r) C) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.MonicQuotient (MvPolynomial (Fin r) C) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexPolynomial l Sset)) :=
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.monicQuotient_flat _ _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexPolynomial_monic l Sset)
  haveI : Module.Flat C (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.MonicQuotient (MvPolynomial (Fin r) C) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexPolynomial l Sset)) :=
    Module.Flat.trans C (MvPolynomial (Fin r) C) _
  exact Module.Flat.of_linearEquiv
    (Ideal.quotientEquivAlg (Ideal.span (Set.range (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexRelation l Sset))) _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexVariableEquiv Sset)
      (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.monicIdeal_vertexPolynomial_eq_map l Sset)).toLinearEquiv

end

end Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.ShearSubstitutions
