import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentFields.FieldCompletionRegular
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.FiberLocalizationQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.FiberLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.GeometricallyRegularCharZeroFiber
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.QuotientFormalFiber
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.JacobianFormalFiber
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.RegularLocalDomain
open IsLocalRing TensorProduct

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GenericRegularityOfFields

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers

variable (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem isDomain_completion : IsDomain (CohenStructureAndGRings.LocalCompletion O) := by
  have : IsNoetherianRing (CohenStructureAndGRings.LocalCompletion O) := (completionIsNoetherianComplete O).1
  exact LogRegularToricCharts.RegularLocalDomain.isDomainOfRegularLocal _ (DerivationExtension.isRegularLocalRing_localCompletion O)

theorem isDedekindDomain_completion : @IsDedekindDomain (CohenStructureAndGRings.LocalCompletion O) _ := by
  have : IsNoetherianRing (CohenStructureAndGRings.LocalCompletion O) := (completionIsNoetherianComplete O).1
  have : IsDomain (CohenStructureAndGRings.LocalCompletion O) := isDomain_completion O
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hm : maximalIdeal O = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ
  have hM : maximalIdeal (CohenStructureAndGRings.LocalCompletion O) = Ideal.span {algebraMap O (CohenStructureAndGRings.LocalCompletion O) ϖ} := by
    rw [AdicCompletion.maximalIdeal_eq_map, congrArg (Ideal.map (algebraMap O (CohenStructureAndGRings.LocalCompletion O))) hm,
      Ideal.map_span, Set.image_singleton]
  have : Module.FaithfullyFlat O (CohenStructureAndGRings.LocalCompletion O) := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hinj : Function.Injective (algebraMap O (CohenStructureAndGRings.LocalCompletion O)) :=
    FaithfulSMul.algebraMap_injective O (CohenStructureAndGRings.LocalCompletion O)
  have hnf : ¬ IsField (CohenStructureAndGRings.LocalCompletion O) := by
    rw [isField_iff_maximalIdeal_eq, hM, Ideal.span_singleton_eq_bot]
    intro h
    exact hϖ.ne_zero (hinj (h.trans (map_zero _).symm))
  have key := (IsDiscreteValuationRing.TFAE (CohenStructureAndGRings.LocalCompletion O) hnf).out 5 3
  exact key.1 (by rw [hM]; exact ⟨⟨_, rfl⟩⟩)

theorem isRegularRing_completion : IsRegularRing (CohenStructureAndGRings.LocalCompletion O) := by
  have : IsNoetherianRing (CohenStructureAndGRings.LocalCompletion O) := (completionIsNoetherianComplete O).1
  have : IsDomain (CohenStructureAndGRings.LocalCompletion O) := isDomain_completion O
  have : IsDedekindDomain (CohenStructureAndGRings.LocalCompletion O) := isDedekindDomain_completion O
  infer_instance

theorem isGeometricallyRegularAt_completion_bot [CharZero O] : IsGeometricallyRegularFiber O (CohenStructureAndGRings.LocalCompletion O) ⊥ := by
  have : IsNoetherianRing (CohenStructureAndGRings.LocalCompletion O) := (completionIsNoetherianComplete O).1
  have := isRegularRing_completion O
  have h0 : CharZero (⊥ : Ideal O).ResidueField :=
    FormalFiber.charZero_residueField_of_comap_eq_bot (RingHom.id O) ⊥ (Ideal.comap_id _)
  refine geometricallyRegularOfRegularFiberCharZero O (CohenStructureAndGRings.LocalCompletion O) ⊥ h0 (regularFiberOfRegularLocalizationQuotients O (CohenStructureAndGRings.LocalCompletion O) ⊥ fun Q' _ _ => ?_)
  rw [Ideal.map_bot]
  exact IsRegularLocalRing.of_ringEquiv (RingEquiv.quotientBot _).symm

theorem isGeometricallyRegularAt_completion_maximalIdeal : IsGeometricallyRegularFiber O (CohenStructureAndGRings.LocalCompletion O) (maximalIdeal O) := by
  let _ := Ideal.Quotient.field (maximalIdeal O)
  have hF : IsField (O ⧸ maximalIdeal O) := Field.toIsField _
  have h := (formalFiberGeometricallyRegularQuotientIff O (maximalIdeal O) (⊥ : Ideal (O ⧸ maximalIdeal O))).1
    ((isRegularAlgebra_localCompletion_of_isField hF).2 ⊥)
  exact FormalFiber.isGeometricallyRegularFiber_of_eq
    (P := (⊥ : Ideal (O ⧸ maximalIdeal O)).comap (Ideal.Quotient.mk (maximalIdeal O)))
    Ideal.mk_ker h

theorem isRegularAlgebra_completion [CharZero O] : IsRegularAlgebra O (CohenStructureAndGRings.LocalCompletion O) := by
  refine ⟨inferInstance, fun P _ => ?_⟩
  rcases FormalFiber.eq_bot_or_maximalIdeal_le P with rfl | h
  · exact isGeometricallyRegularAt_completion_bot O
  · have hP : P = maximalIdeal O :=
      le_antisymm (le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›)) h
    subst hP
    exact isGeometricallyRegularAt_completion_maximalIdeal O

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GenericRegularityOfFields
