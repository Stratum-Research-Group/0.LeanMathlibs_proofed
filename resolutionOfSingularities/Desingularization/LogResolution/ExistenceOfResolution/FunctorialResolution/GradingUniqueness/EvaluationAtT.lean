import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.GradedDecomposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.Coaction
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.LocalSections
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.EvaluationAtT
universe u

section

open DirectSum

section
variable {B M N : Type*} [CommRing B] [CommRing M] [CommRing N]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.tCharacter (θ : AddMonoidAlgebra B ℤ →+* M) : Multiplicative ℤ →* M where
  toFun n := θ (AddMonoidAlgebra.single (Multiplicative.toAdd n) 1)
  map_one' := by
    simp only [toAdd_one]
    rw [← AddMonoidAlgebra.one_def, map_one]
  map_mul' x y := by
    rw [← map_mul, AddMonoidAlgebra.single_mul_single, toAdd_mul, mul_one]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.evalAtT (θ : AddMonoidAlgebra B ℤ →+* M) : AddMonoidAlgebra M ℤ →+* M :=
  (AddMonoidAlgebra.lift M M ℤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.tCharacter θ)).toRingHom

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.evalAtT_single (θ : AddMonoidAlgebra B ℤ →+* M) (i : ℤ) (c : M) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.evalAtT θ (AddMonoidAlgebra.single i c) = c * θ (AddMonoidAlgebra.single i 1) := by
  show AddMonoidAlgebra.lift M M ℤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.tCharacter θ) (AddMonoidAlgebra.single i c) = _
  rw [AddMonoidAlgebra.lift_single, smul_eq_mul]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.eq_evalAtT_comp (θ : AddMonoidAlgebra B ℤ →+* M) :
    θ = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.evalAtT θ).comp (AddMonoidAlgebra.mapRingHom ℤ (θ.comp AddMonoidAlgebra.singleZeroRingHom)) := by
  apply AddMonoidAlgebra.ringHom_ext
  · intro b
    show θ _ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.evalAtT θ (AddMonoidAlgebra.mapRingHom ℤ _ (AddMonoidAlgebra.single 0 b))
    rw [AddMonoidAlgebra.mapRingHom_single, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.evalAtT_single]
    change θ _ = θ (AddMonoidAlgebra.single 0 b) * θ (AddMonoidAlgebra.single 0 1)
    rw [← map_mul, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  · intro m
    show θ _ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.evalAtT θ (AddMonoidAlgebra.mapRingHom ℤ _ (AddMonoidAlgebra.single m 1))
    rw [AddMonoidAlgebra.mapRingHom_single, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.evalAtT_single, map_one, one_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.comp_evalAtT (θ : AddMonoidAlgebra B ℤ →+* M) (j : M →+* N) :
    j.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.evalAtT θ) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.evalAtT (j.comp θ)).comp (AddMonoidAlgebra.mapRingHom ℤ j) := by
  apply AddMonoidAlgebra.ringHom_ext
  · intro b
    show j (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.evalAtT θ _) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.evalAtT (j.comp θ) (AddMonoidAlgebra.mapRingHom ℤ j _)
    rw [AddMonoidAlgebra.mapRingHom_single, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.evalAtT_single, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.evalAtT_single, map_mul]
    rfl
  · intro m
    show j (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.evalAtT θ _) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.evalAtT (j.comp θ) (AddMonoidAlgebra.mapRingHom ℤ j _)
    rw [AddMonoidAlgebra.mapRingHom_single, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.evalAtT_single, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.evalAtT_single, map_mul]
    rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.isUnit_single_one (θ : AddMonoidAlgebra B ℤ →+* M) (i : ℤ) : IsUnit (θ (AddMonoidAlgebra.single i 1)) := by
  refine IsUnit.of_mul_eq_one (θ (AddMonoidAlgebra.single (-i) 1)) ?_
  rw [← map_mul, AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one, ← AddMonoidAlgebra.one_def, map_one]

end

section
variable {B B' M : Type*} [CommRing B] [CommRing B'] [CommRing M] (𝒜 : ℤ → AddSubgroup B) (𝒜' : ℤ → AddSubgroup B')
  [GradedRing 𝒜] [GradedRing 𝒜'] [Algebra B B'] (g : B) [IsLocalization.Away g B']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.awayLift_eq_comp_coaction (hgr : ∀ m b, b ∈ 𝒜 m → algebraMap B B' b ∈ 𝒜' m) (E : AddMonoidAlgebra M ℤ →+* M) (ν : B →+* M)
    (hν : IsUnit (ν g)) (hμ : IsUnit ((E.comp ((AddMonoidAlgebra.mapRingHom ℤ ν).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction 𝒜))) g)) :
    IsLocalization.Away.lift g hμ =
      E.comp ((AddMonoidAlgebra.mapRingHom ℤ (IsLocalization.Away.lift g hν)).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction 𝒜')) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers g)
  rw [IsLocalization.Away.lift, IsLocalization.lift_comp]
  ext b
  show _ = E (AddMonoidAlgebra.mapRingHom ℤ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction 𝒜' (algebraMap B B' b)))
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction_map 𝒜 𝒜' (algebraMap B B') hgr b, ← RingHom.comp_apply (AddMonoidAlgebra.mapRingHom ℤ _),
    ← AddMonoidAlgebra.mapRingHom_comp, IsLocalization.Away.lift, IsLocalization.lift_comp]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.awayLift_of_mem (hgr : ∀ m b, b ∈ 𝒜 m → algebraMap B B' b ∈ 𝒜' m) (E : AddMonoidAlgebra M ℤ →+* M)
    (ν : B →+* M) (hν : IsUnit (ν g)) (hμ : IsUnit ((E.comp ((AddMonoidAlgebra.mapRingHom ℤ ν).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction 𝒜))) g))
    {k : ℤ} {v : B'} (hv : v ∈ 𝒜' k) :
    IsLocalization.Away.lift g hμ v = E (AddMonoidAlgebra.single k (IsLocalization.Away.lift g hν v)) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.awayLift_eq_comp_coaction 𝒜 𝒜' g hgr E ν hν hμ]
  show E (AddMonoidAlgebra.mapRingHom ℤ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction 𝒜' v)) = _
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction_of_mem 𝒜' hv, AddMonoidAlgebra.mapRingHom_single]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.awayLift_of_mem_of_isInternal {B B' M : Type*} [CommRing B] [CommRing B'] [CommRing M] (𝒜 : ℤ → AddSubgroup B)
    (𝒜' : ℤ → AddSubgroup B') [GradedRing 𝒜] (h1 : DirectSum.IsInternal 𝒜') (h2 : SetLike.GradedMonoid 𝒜')
    [Algebra B B'] (g : B) [IsLocalization.Away g B']
    (hgr : ∀ m b, b ∈ 𝒜 m → algebraMap B B' b ∈ 𝒜' m) (E : AddMonoidAlgebra M ℤ →+* M)
    (ν : B →+* M) (hν : IsUnit (ν g)) (hμ : IsUnit ((E.comp ((AddMonoidAlgebra.mapRingHom ℤ ν).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction 𝒜))) g))
    {k : ℤ} {v : B'} (hv : v ∈ 𝒜' k) :
    IsLocalization.Away.lift g hμ v = E (AddMonoidAlgebra.single k (IsLocalization.Away.lift g hν v)) := by
  letI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.gradedRingOfIsInternal 𝒜' h1 h2
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.awayLift_of_mem 𝒜 𝒜' g hgr E ν hν hμ hv

end

section
variable {B : Type u} [CommRing B] (𝒜 : ℤ → AddSubgroup B) [GradedRing 𝒜]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.orbitMap (P : Ideal B) : AddMonoidAlgebra B ℤ →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitField P :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.evalOrbit P).comp (AddMonoidAlgebra.mapRingHom ℤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.orbitMap 𝒜 P))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.constantMap (P : Ideal B) : B →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitField P :=
  (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitDomain P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitField P)).comp (AddMonoidAlgebra.singleZeroRingHom.comp (Ideal.Quotient.mk P))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.orbitMap_coaction (P : Ideal B) (x : B) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.orbitMap 𝒜 P (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction 𝒜 x) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.constantMap P x := by
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | homogeneous x =>
    obtain ⟨x, hx⟩ := x
    rename_i i
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.evalOrbit P (AddMonoidAlgebra.mapRingHom ℤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.orbitMap 𝒜 P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction 𝒜 x)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.constantMap P x
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction_of_mem 𝒜 hx, AddMonoidAlgebra.mapRingHom_single, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.evalOrbit_single]
    show algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitDomain P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitField P) (AddMonoidAlgebra.mapRingHom ℤ (Ideal.Quotient.mk P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction 𝒜 x)) * _ = _
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction_of_mem 𝒜 hx, AddMonoidAlgebra.mapRingHom_single, ← map_mul, AddMonoidAlgebra.single_mul_single,
      add_neg_cancel, mul_one]
    rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.orbitMap_single_zero (P : Ideal B) (f : B) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.orbitMap 𝒜 P (AddMonoidAlgebra.single 0 f) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.orbitMap 𝒜 P f := by
  show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.evalOrbit P (AddMonoidAlgebra.mapRingHom ℤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.orbitMap 𝒜 P) (AddMonoidAlgebra.single 0 f)) = _
  rw [AddMonoidAlgebra.mapRingHom_single, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.evalOrbit_single, neg_zero, ← AddMonoidAlgebra.one_def, map_one, mul_one]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.exists_prime_over_of_coaction (P : Ideal B) [hP : P.IsPrime] :
    ∃ Q : Ideal (AddMonoidAlgebra B ℤ), Q.IsPrime ∧ Q.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction 𝒜) = P ∧
      ∀ f : B, f ∉ (P.homogeneousCore 𝒜).toIdeal → AddMonoidAlgebra.single 0 f ∉ Q := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.orbitDomain_isDomain P
  refine ⟨RingHom.ker (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.orbitMap 𝒜 P), RingHom.ker_isPrime _, ?_, fun f hf h => ?_⟩
  · ext x
    rw [Ideal.mem_comap, RingHom.mem_ker, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.orbitMap_coaction]
    show algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitDomain P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitField P) (AddMonoidAlgebra.single 0 (Ideal.Quotient.mk P x)) = 0 ↔ _
    rw [← map_zero (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitDomain P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitField P)), (IsFractionRing.injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitDomain P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitField P)).eq_iff,
      AddMonoidAlgebra.single_eq_zero, Ideal.Quotient.eq_zero_iff_mem]
  · rw [RingHom.mem_ker, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.orbitMap_single_zero] at h
    exact hf ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.orbitMap_eq_zero_iff 𝒜 P f).mp h)

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.EvaluationAtT
