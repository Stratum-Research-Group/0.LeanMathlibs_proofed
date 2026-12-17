import LargeCharacteristic.CharZero.ExcStageInvariant
import LargeCharacteristic.Excellent.Principalisation
import LargeCharacteristic.Excellent.FiniteTypeStable
import LargeCharacteristic.Mixed.GRingMixed
import LargeCharacteristic.StatementCharZero

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Topology

namespace LargeCharacteristic.CharZero

theorem exists_toSpecRationals (X : Scheme.{u}) (hQ : RationalsInGlobalSections X) :
    Nonempty (X ⟶ Spec (CommRingCat.of (ULift.{u} ℚ))) := by
  obtain ⟨φ⟩ := (rationalsInGlobalSections_iff X).1 hQ
  exact ⟨X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (φ.comp (ULift.ringEquiv : ULift.{u} ℚ ≃+* ℚ).toRingHom))⟩

theorem excellentFiniteTypeStable : Excellent.ExcellentFiniteTypeStable (ULift.{u} ℚ) := by
  intro R S _ _ _ _ _ h
  have := h.1
  obtain ⟨n, f, hf⟩ :=
    Algebra.FiniteType.iff_quotient_mvPolynomial''.1 (inferInstance : Algebra.FiniteType R S)
  exact ⟨Algebra.FiniteType.isNoetherianRing R S,
    Excellent.gRingStable_ringEquiv (RingHom.quotientKerEquivOfSurjective hf)
      (Excellent.gRingStable_quotient _ (Mixed.gRingMixed_mvPolynomial h.2.1 n)),
    Excellent.finiteTypeStable_jTwo h.2.2.1, Excellent.finiteTypeStable_universallyCatenary h.2.2.2⟩

theorem nonempty_excStageInvariant (d : ℕ) (k : Type u) [Field k] [CharZero k] :
    Nonempty (Excellent.ExcStageInvariant k d) :=
  nonempty_excStageInvariant_of_gauge d k

end LargeCharacteristic.CharZero

end
