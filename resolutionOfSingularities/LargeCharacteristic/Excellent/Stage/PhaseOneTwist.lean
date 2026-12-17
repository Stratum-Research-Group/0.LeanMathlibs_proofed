import LargeCharacteristic.Stage.PhaseOneTwist
import LargeCharacteristic.Excellent.Defs
import LargeCharacteristic.Excellent.FiniteTypeStable

noncomputable section

universe u

open Polynomial IsLocalRing LaurentPolynomial

namespace LargeCharacteristic.Excellent

section Main

variable {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R] {r : ℕ}
  {S : Subalgebra R (Laurent R r)} (q : Ideal S) [q.IsPrime]

theorem phaseOneTwist_eftLocal [Fact (ExcellentFiniteTypeStable k)] {d : ℕ}
    (hE : ExcLocal k d (Localization.AtPrime q)) :
    ExcLocal k d (phaseOneTwist_ring q) where
  isLocalRing := inferInstance
  isDomain := by
    have := hE.isDomain
    infer_instance
  excellent := by
    have hpoly : IsExcellentRing (Localization.AtPrime q)[X] :=
      (Fact.out : ExcellentFiniteTypeStable k) (Localization.AtPrime q) (Localization.AtPrime q)[X]
        hE.excellent
    exact isExcellentRing_localization (phaseOneTwist_prime q).primeCompl _ hpoly
  dim_le := by
    have : IsNoetherianRing (Localization.AtPrime q) := hE.excellent.1
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height (phaseOneTwist_prime q) (phaseOneTwist_ring q),
      phaseOneTwist_prime, Polynomial.height_map_C, IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
    exact hE.dim_le
  infinite_field := by
    obtain ⟨s, hs⟩ := hE.infinite_field
    have : IsScalarTower k (Localization.AtPrime q) (phaseOneTwist_ring q) :=
      IsScalarTower.of_algebraMap_eq fun c => rfl
    refine ⟨algebraMap (Localization.AtPrime q) (phaseOneTwist_ring q) s, fun g hg => ?_⟩
    rw [Polynomial.aeval_algebraMap_apply]
    exact (hs g hg).map _

end Main

section Final

variable {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R] {r : ℕ}

set_option maxHeartbeats 3000000 in

theorem phaseOneTwist_isHomogeneous_comap_ideal_of_graded [Fact (ExcellentFiniteTypeStable k)] {d : ℕ}
    (I : ExcStageInvariant k d)
    {S : Subalgebra R (Laurent R r)} (hS : IsGradedSubalgebra S) (q : Ideal S) [q.IsPrime]
    (hq : IsHomogeneousIdealOf q) (hE : ExcLocal k d (Localization.AtPrime q)) {a : ℝ} (ha : 0 < a)
    (ha' : a ≤ 1) :
    IsHomogeneousIdealOf
      ((I.ideal (Localization.AtPrime q) a).comap (algebraMap S (Localization.AtPrime q))) := by
  apply phaseOneTwist_isHomogeneous_of_forall_coeff hS
  intro x hx j c
  have hE' := phaseOneTwist_eftLocal q hE
  have hsep := (I.sep (Localization.AtPrime q) hE (phaseOneTwist_prime q) rfl).2 a ha ha'
  have hmap := (I.map_algEquiv (phaseOneTwist_ring q) (phaseOneTwist_ring q)
    (phaseOneTwist_algEquiv (k := k) hS q hq (Pi.evalAddMonoidHom (fun _ => ℤ) j)) hE').2.2.1 a ha ha'
  have hsep' : I.ideal (phaseOneTwist_ring q) a = (I.ideal (Localization.AtPrime q) a).map
      (algebraMap (Localization.AtPrime q) (phaseOneTwist_ring q)) := hsep
  rw [Ideal.mem_comap]
  apply phaseOneTwist_descent q (I.ideal (Localization.AtPrime q) a)
  rw [← hsep']
  have h1 : algebraMap (Localization.AtPrime q) (phaseOneTwist_ring q)
      (algebraMap S (Localization.AtPrime q) x) ∈ I.ideal (phaseOneTwist_ring q) a := by
    rw [hsep']
    exact Ideal.mem_map_of_mem _ hx
  have h2 := Ideal.mem_map_of_mem
    (phaseOneTwist_algEquiv (k := k) hS q hq (Pi.evalAddMonoidHom (fun _ => ℤ) j)) h1
  rw [← hmap, phaseOneTwist_algEquiv_apply, ← phaseOneTwist_toRing_eq,
    phaseOneTwist_psiRing_toRing] at h2
  exact h2

variable {d : ℕ} (I : ExcStageInvariant k d) (st : AffineStage R r)

theorem phaseOneTwist_isHomogeneous_comap_ideal [Fact (ExcellentFiniteTypeStable k)]
    (q : Ideal st.algebra) [q.IsPrime]
    (hq : IsHomogeneousIdealOf q) (hE : ExcLocal k d (Localization.AtPrime q)) {a : ℝ} (ha : 0 < a)
    (ha' : a ≤ 1) :
    IsHomogeneousIdealOf ((I.ideal (Localization.AtPrime q) a).comap
      (algebraMap st.algebra (Localization.AtPrime q))) :=
  phaseOneTwist_isHomogeneous_comap_ideal_of_graded I st.algebra_isGraded q hq hE ha ha'

end Final

end LargeCharacteristic.Excellent

end
