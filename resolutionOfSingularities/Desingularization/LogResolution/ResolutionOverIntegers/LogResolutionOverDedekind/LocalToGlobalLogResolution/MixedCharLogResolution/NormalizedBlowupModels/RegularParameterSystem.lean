import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.GeneralizationPrimeOfDVR
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.VanishingIdealSnc
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties

namespace GeneralizationPrimeSnc

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StalkGeneralization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S]

theorem isNoetherian_of_functionFieldModel [IsNoetherianRing k] (M : FunctionFieldModel S k K) : IsNoetherian S := by
  have : IsLocallyNoetherian S := by
    have := M.ft
    exact LocallyOfFiniteType.isLocallyNoetherian M.s
  have : CompactSpace S := by
    have := M.qc
    exact QuasiCompact.compactSpace_of_compactSpace M.s
  exact {}

theorem isNoetherianRing_point [IsNoetherianRing k] (M : FunctionFieldModel S k K) (x : S) : IsNoetherianRing (M.point x) := by
  have := isNoetherian_of_functionFieldModel M
  exact isNoetherianRing_of_ringEquiv _ (stalkEquivPoint M x)

theorem stalkToField_stalkEquivPoint_symm (M : FunctionFieldModel S k K) (w : S) (r : M.point w) : stalkToField M w ((stalkEquivPoint M w).symm r) = (r : K) :=
  congrArg Subtype.val ((stalkEquivPoint M w).apply_symm_apply r)

theorem exists_prod_boundaryEquation_pow_mem_spanIn {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) (hS : IsPositiveOrthant C) :
    ∃ N : ℕ, (∏ i, C.boundaryEquation i) ^ N ∈ spanIn R πR := by
  obtain ⟨a₀, ha₀, -, hrad⟩ := C.bdry
  have hnn : ∀ i, 0 ≤ a₀ i := (hS a₀).1 ha₀
  have hE : ((∏ i, C.e i ^ a₀ i : Kˣ) : K) = ∏ i, C.boundaryEquation i ^ (a₀ i).toNat :=
    Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial.coe_prod_zpow_eq_prod_pow_toNat C.e a₀ hnn
  have hmem : ((∏ i, C.e i ^ a₀ i : Kˣ) : K) ∈ radicalIn R πR := by
    rw [hrad]
    exact ⟨C.mem a₀ ha₀, 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
  obtain ⟨-, n, hn⟩ := hmem
  set b : Fin C.r → ℕ := fun i => (a₀ i).toNat with hb
  set B : ℕ := ∑ i, b i with hBdef
  have hx := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.MonomialPowerIdeal.boundaryEquation_mem_of_isPositiveOrthant C hS
  have hsplit : (∏ i, C.boundaryEquation i) ^ B = (∏ i, C.boundaryEquation i ^ (B - b i)) * ∏ i, C.boundaryEquation i ^ b i := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_add, Nat.sub_add_cancel (Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))]
  refine ⟨B * n, ?_⟩
  rw [pow_mul, hsplit, mul_pow, ← hE]
  have hc : (∏ i, C.boundaryEquation i ^ (B - b i)) ^ n ∈ R :=
    Subalgebra.pow_mem _ (Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (hx i) _) _
  exact Submodule.smul_mem _ (⟨_, hc⟩ : R) hn

theorem exists_regularParameterSystem_of_isSncAt [IsNoetherianRing k] (M : FunctionFieldModel S k K) (π : IdealSheaf k K) (w : S) (hS : IsSncAt π (M.point w)) :
    IsRegularLocalRing (S.presheaf.stalk w) ∧ ∃ (n : ℕ) (r : Fin n → S.presheaf.stalk w),
      Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem (S.presheaf.stalk w) n r ∧ (∀ j, Prime (r j)) ∧ (∀ i j, i ≠ j → ¬ r i ∣ r j) ∧
      ∃ (J : Finset (Fin n)) (N : ℕ), stalkToField M w ((∏ j ∈ J, r j) ^ N) ∈ spanIn (M.point w) (π (M.point w)) := by
  obtain ⟨C, hS⟩ := hS
  have : IsLocalRing (M.point w) := (stalkEquivPoint M w).isLocalRing
  have := isNoetherianRing_point M w
  have hreg : IsRegularLocalRing (M.point w) :=
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.MonomialPowerIdeal.isRegularLocalRing (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.MonomialPowerIdeal.maximalIdealGenerators C (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.MonomialPowerIdeal.boundaryEquation_mem_of_isPositiveOrthant C hS))
      (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.MonomialPowerIdeal.maximalIdealGenerators_mem_maximalIdeal C hS) (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.MonomialPowerIdeal.span_maximalIdealGenerators C hS) C.dim
  have hreg' : IsRegularLocalRing (S.presheaf.stalk w) := IsRegularLocalRing.of_ringEquiv (stalkEquivPoint M w).symm
  set se := stalkEquivPoint M w with hse
  set z := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.MonomialPowerIdeal.maximalIdealGenerators C (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.MonomialPowerIdeal.boundaryEquation_mem_of_isPositiveOrthant C hS) with hz
  let r : Fin (C.r + C.c) → S.presheaf.stalk w := fun i => se.symm (z (finSumFinEquiv.symm i))
  have hspan : Ideal.span (Set.range r) = maximalIdeal (S.presheaf.stalk w) := by
    have hrange : Set.range r = Set.range (fun j => se.symm (z j)) :=
      finSumFinEquiv.symm.surjective.range_comp (fun j => se.symm (z j))
    rw [hrange]
    have h1 : Ideal.map se.symm (Ideal.span (Set.range z)) = Ideal.span (Set.range fun j => se.symm (z j)) := by
      rw [Ideal.map_span, ← Set.range_comp]; rfl
    rw [← h1, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.MonomialPowerIdeal.span_maximalIdealGenerators C hS]
    ext a
    rw [Ideal.map_symm, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff, mem_nonunits_iff, isUnit_map_iff]
  have hdim : ringKrullDim (S.presheaf.stalk w) = ((C.r + C.c : ℕ) : WithBot ℕ∞) := by
    rw [ringKrullDim_eq_of_ringEquiv se, C.dim]
  have hpr := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial.prime_and_not_dvd_of_isPartOfRegularSystemOfParameters r (SncBoundaryTransfer.isPartOfRegularSystemOfParameters_of_span_eq r hspan hdim)
  refine ⟨hreg', C.r + C.c, r, ⟨hspan, hdim.symm⟩, hpr.1, hpr.2, ?_⟩
  obtain ⟨N, hN⟩ := exists_prod_boundaryEquation_pow_mem_spanIn C hS
  refine ⟨Finset.univ.map (Fin.castAddEmb C.c), N, ?_⟩
  have e : stalkToField M w (∏ j ∈ Finset.univ.map (Fin.castAddEmb C.c), r j) = ∏ i, C.boundaryEquation i := by
    rw [Finset.prod_map, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [r, Fin.castAddEmb_apply, finSumFinEquiv_symm_apply_castAdd]
    exact stalkToField_stalkEquivPoint_symm M w _
  rw [map_pow, e]
  exact hN

end GeneralizationPrimeSnc

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties
