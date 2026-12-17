import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.TorusPointEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ClosedPolydisc
open AddMonoidAlgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

theorem units_map_unitMonomial {M N : Type*} [CommMonoid M] [CommMonoid N] (f : M →* N) {l : ℕ} (t : Fin l → Mˣ)
    (d : Fin l →₀ ℤ) : Units.map f (unitMonomial t d) = unitMonomial (fun i => Units.map f (t i)) d := by
  simp [unitMonomial, map_prod, map_zpow]

theorem unitMonomial_mul {M : Type*} [CommMonoid M] {l : ℕ} (t t' : Fin l → Mˣ) (d : Fin l →₀ ℤ) :
    unitMonomial (t * t') d = unitMonomial t d * unitMonomial t' d := by
  simp [unitMonomial, mul_zpow, Finset.prod_mul_distrib]

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} {π : IdealSheaf k K} {U : PointSpace k K} (c : BoundaryZariskiChart p π U) {l : ℕ} (v : Fin l → K')

variable {v} (hv : ∀ i, v i ≠ 0)

noncomputable def coordinateUnits : Fin l → K'ˣ := fun i => Units.mk0 (v i) (hv i)

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} {π : IdealSheaf k K} {U : PointSpace k K} (c : BoundaryZariskiChart p π U) {l : ℕ} {v : Fin l → K'} (hv : ∀ i, v i ≠ 0)
variable (G : TorusGrading k K' l)

omit [IsScalarTower k K K'] in
include hv in
theorem zpow_mem_piece (hdegv : ∀ i, v i ∈ G.pc (Pi.single i 1)) (i : Fin l) (n : ℤ) :
    v i ^ n ∈ G.pc (n • Pi.single i 1) := by
  induction n using Int.induction_on with
  | zero => simpa using G.one
  | succ n ih =>
    rw [zpow_add_one₀ (hv i), add_smul, one_smul]
    exact G.mul _ _ _ _ ih (hdegv i)
  | pred n ih =>
    rw [zpow_sub_one₀ (hv i), sub_smul, one_smul, sub_eq_add_neg]
    exact G.mul _ _ _ _ ih (G.inv _ _ (hdegv i))

omit [IsScalarTower k K K'] in
theorem unitMonomial_mem_piece (hdegv : ∀ i, v i ∈ G.pc (Pi.single i 1)) (J : Fin l →₀ ℤ) :
    ((unitMonomial (coordinateUnits hv) J : K'ˣ) : K') ∈ G.pc ⇑J := by
  have h : ∀ s : Finset (Fin l), ∏ i ∈ s, v i ^ J i ∈ G.pc (∑ i ∈ s, J i • Pi.single i 1) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using G.one
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact G.mul _ _ _ _ (zpow_mem_piece hv G hdegv a (J a)) ih
  have hJ : (∑ i, J i • Pi.single i (1 : ℤ) : Fin l → ℤ) = ⇑J := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have := h Finset.univ
  rw [hJ] at this
  simpa [unitMonomial, coordinateUnits] using this

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin
