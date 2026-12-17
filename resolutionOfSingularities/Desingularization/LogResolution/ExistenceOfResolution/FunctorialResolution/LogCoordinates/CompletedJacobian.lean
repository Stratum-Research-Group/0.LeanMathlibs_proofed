import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.DualDerivations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.IndependentRows
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.PartialDerivatives
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.ReductionAtCoordinates
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.JacobianDeterminant
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.CompletedJacobian
open KaehlerDifferential MvPolynomial

universe u w

section

variable {n n' : ℕ} {S S' : Type w} [CommRing S] [CommRing S']

open Classical in
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedCoordinates (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S') (Φ : S →+* S') (e : Fin n → Fin n') (k : Fin n') : S' :=
  if h : ∃ a, e a = k then Φ (C.coord h.choose) else C'.coord k

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedCoordinates_apply_embedding (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S') (Φ : S →+* S') {e : Fin n → Fin n'} (he : Function.Injective e)
    (a : Fin n) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedCoordinates C C' Φ e (e a) = Φ (C.coord a) := by
  have h : ∃ a', e a' = e a := ⟨a, rfl⟩
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedCoordinates
  rw [dif_pos h]
  exact congrArg (fun b => Φ (C.coord b)) (he h.choose_spec)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedCoordinates_of_not_mem_range (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S') (Φ : S →+* S') (e : Fin n → Fin n') (k : Fin n')
    (hk : k ∉ Set.range e) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedCoordinates C C' Φ e k = C'.coord k := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedCoordinates
  rw [dif_neg (by simpa using hk)]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedJacobian (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S') (Φ : S →+* S') (e : Fin n → Fin n') :
    Matrix (Fin n') (Fin n') S' := fun k l => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.partialDeriv C' l (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedCoordinates C C' Φ e k)

variable {p : ℕ} {K : Type w} [Field K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.exists_embedding_det_ne_zero (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S') (Φ : S →+* S') (r : S' →+* K) (hr : r (p : S') = 0)
    (φb : (S ⧸ Ideal.span {((p : ℕ) : S)}) →+* (S' ⧸ Ideal.span {((p : ℕ) : S')}))
    (hφb : φb.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp Φ) (hsm : φb.FormallySmooth) :
    ∃ e : Fin n → Fin n', Function.Injective e ∧ r (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedJacobian C C' Φ e).det ≠ 0 := by
  classical
  have hE := fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.exists_dual_derivation (p := p) C Φ r hr φb hφb hsm i
  choose E hadd hmul hval using hE
  let N : Matrix (Fin n') (Fin n) K := Matrix.of fun l j => r (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.partialDeriv C' l (Φ (C.coord j)))
  let Cm : Matrix (Fin n) (Fin n') K := Matrix.of fun i l => E i (C'.coord l)
  have hCN : Cm * N = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, show (if i = j then (1 : K) else 0) = if j = i then 1 else 0 by
      simp [eq_comm], ← hval i j, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.derivation_expand r (E i) (hadd i) (hmul i) C' (Φ (C.coord j))]
    exact Finset.sum_congr rfl fun l _ => by simp [Cm, N, mul_comm]
  obtain ⟨e, he, hli⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.exists_linearIndependent_rows N Cm hCN
  refine ⟨e, he, ?_⟩
  rw [RingHom.map_det]
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.det_completed_ne_zero N e he hli _ (fun k hk l => ?_) (fun a l => ?_)
  · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedJacobian, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedCoordinates_of_not_mem_range C C' Φ e k hk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.partialDeriv_coordinate]
    split_ifs <;> simp
  · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedJacobian, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedCoordinates_apply_embedding C C' Φ he, N, Matrix.of_apply]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.det_smul_kaehlerD_mem_span (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S') (Φ : S →+* S') (e : Fin n → Fin n') (i : Fin n') :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedJacobian C C' Φ e).det • D ℤ S' (C'.coord i) ∈
      Submodule.span S' (Set.range fun k => D ℤ S' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedCoordinates C C' Φ e k)) := by
  classical
  set M := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedJacobian C C' Φ e
  have h : (M.det • D ℤ S' (C'.coord i)) = ∑ k, M.adjugate i k • D ℤ S' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedCoordinates C C' Φ e k) := by
    simp_rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.kaehlerD_eq_sum C' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedCoordinates C C' Φ e _), Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have hadj := congrFun (congrFun (Matrix.adjugate_mul M) i)
    simp_rw [← Finset.sum_smul]
    have : ∀ l, ∑ k, M.adjugate i k * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.partialDeriv C' l (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedCoordinates C C' Φ e k) =
        (M.det • (1 : Matrix (Fin n') (Fin n') S')) i l := by
      intro l
      rw [← hadj l, Matrix.mul_apply]
      rfl
    simp_rw [this, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_smul,
      zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [h]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.CompletedJacobian
