import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.JacobianDefinitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.DifferentialModulo
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.FibreIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogPartialDerivative
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.JacobianUnit
section

open AlgebraicGeometry CategoryTheory

universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.isUnit_det_of_single_mem_span {R : Type*} [CommRing R] {m : ℕ} (M : Matrix (Fin m) (Fin m) R)
    (h : ∀ l, Pi.single l 1 ∈ Submodule.span R (Set.range M)) : IsUnit M.det := by
  choose c hc using fun l => (Submodule.mem_span_range_iff_exists_fun R).1 (h l)
  apply Matrix.isUnit_det_of_left_inverse (B := Matrix.of c)
  ext l k
  have := congrFun (hc l) k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
  simp only [Matrix.mul_apply, Matrix.of_apply] at this ⊢
  rw [this, Pi.single_apply, Matrix.one_apply]
  rcases eq_or_ne k l with rfl | hk
  · simp
  · simp [hk, hk.symm]

variable {n n' : ℕ} {S S' : Type u} [CommRing S] [CommRing S']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.jacobian_isUnit_of_formallyUnramified {p : ℕ} (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C')
    (φq : (S ⧸ Ideal.span {C.equation p}) →+* (S' ⧸ Ideal.span {C'.equation p}))
    (hφ : φq.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp L.Φ) (hU : φq.FormallyUnramified)
    (hn : n = n') :
    IsUnit (Ideal.Quotient.mk (Ideal.span {C'.equation p})
      (Matrix.det (Matrix.of fun i k : Fin n => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.logJacobian L i (Fin.cast hn k)))) := by
  subst hn
  simp only [Fin.cast_eq_self]
  rw [RingHom.map_det]
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.isUnit_det_of_single_mem_span
  set R := S' ⧸ Ideal.span {C'.equation p}
  let N : Submodule R (Fin n → R) := Submodule.span R (Set.range ((Ideal.Quotient.mk _).mapMatrix
    (Matrix.of fun i k : Fin n => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.logJacobian L i k)))
  have hrow : ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.differentialModulo C' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.fibreIdeal p C') N (L.Φ (C.coord i)) = 0 := by
    intro i
    refine (Submodule.Quotient.mk_eq_zero N).2 (Submodule.subset_span ⟨i, ?_⟩)
    funext k
    simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.logJacobian]
  intro l
  have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.differentialModulo_coord_eq_zero C C' L φq hφ hU N hrow l
  have h' := (Submodule.Quotient.mk_eq_zero N).1 h
  convert h' using 1
  funext k
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.partialDeriv_coord, Pi.single_apply]
  rcases eq_or_ne k l with rfl | hk
  · simp
  · simp [hk, hk.symm]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.quotientMap_formallyUnramified {p : ℕ} [Fact p.Prime] {V : Scheme.{u}} (χ χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p)
    (φq : (χ.S ⧸ Ideal.span {χ.C.equation p}) →+* (χ'.S ⧸ Ideal.span {χ'.C.equation p}))
    (hc : χ'.c ≫ 𝟙 V = Spec.map (CommRingCat.ofHom φq) ≫ χ.c) : φq.FormallyUnramified := by
  have : Etale (Spec.map (CommRingCat.ofHom φq) ≫ χ.c) := by
    rw [← hc, Category.comp_id]
    exact χ'.et
  have : FormallyUnramified (Spec.map (CommRingCat.ofHom φq)) :=
    FormallyUnramified.of_comp _ χ.c
  exact HasRingHomProperty.Spec_iff.1 this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.jacobian_isUnit_mod_prime (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.JacobianUnitModEquation.{u} p := by
  intro s X χ L γ _ χ' L' γ' _ Φ φq φb hO hn
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.jacobian_isUnit_of_formallyUnramified χ.C χ'.C Φ φq hO.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.quotientMap_formallyUnramified χ χ' φq hO.2.2.1) hn

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.JacobianUnit
