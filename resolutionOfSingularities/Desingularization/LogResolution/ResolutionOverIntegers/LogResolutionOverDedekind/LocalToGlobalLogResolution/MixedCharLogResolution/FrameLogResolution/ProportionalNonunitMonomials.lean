import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.NatAddUnitVector
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitToricChart Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ProductOrthantFacets

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

def NonunitMonomialsProportionalAtDVR (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)
    {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α β : Fin r → ℤ),
  Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A Q e α β → ∀ R ∈ spec A, unitMonomial e α ∈ nonUnitsIn R →
  ∀ O ∈ spec A, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDVRSubalgebra O → R ≤ O → IsUnitIn O (unitMonomial e α) →
  ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, unitMonomial e q₁ ∈ nonUnitsIn O → unitMonomial e q₂ ∈ nonUnitsIn O →
  ∃ a c : ℕ, 0 < a ∧ 0 < c ∧ ∃ f₁ ∈ Q, ∃ f₂ ∈ Q, IsUnitIn O (unitMonomial e f₁) ∧ IsUnitIn O (unitMonomial e f₂) ∧
    a • q₁ + f₁ = c • q₂ + f₂

namespace ProductOrthantFacets

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem unitMonomial_mem_nonUnitsIn_of_natAdd_ne_zero {p : ℕ} {A O : Subalgebra k K} {r₁ b : ℕ} {Q : AddSubmonoid (Fin (r₁ + b) → ℤ)}
    {Q₁ : AddSubmonoid (Fin r₁ → ℤ)} {e : Fin (r₁ + b) → Kˣ} {α β : Fin (r₁ + b) → ℤ} (hQ : IsProdNatOrthant Q Q₁)
    (T : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A Q e α β) (hAO : A ≤ O) (j : Fin b) (hj : ((e (Fin.natAdd r₁ j) : Kˣ) : K) ∈ nonUnitsIn O)
    (q : Fin (r₁ + b) → ℤ) (hq : q ∈ Q) (hq0 : q (Fin.natAdd r₁ j) ≠ 0) : unitMonomial e q ∈ nonUnitsIn O := by
  have h0 := ((hQ q).1 hq).2 j
  have hn : 0 < (q (Fin.natAdd r₁ j)).toNat := by omega
  have hq' := sub_toNat_smul_natAddUnitVector_mem hQ j hq
  have hsplit : q = (q (Fin.natAdd r₁ j)).toNat • natAddUnitVector j + (q - (q (Fin.natAdd r₁ j)).toNat • natAddUnitVector j) := by abel
  rw [hsplit, unitMonomial_add, unitMonomial_nsmul, natAddUnitVector, unitMonomial_append_single]
  exact pow_mul_mem_nonUnitsIn hj (hAO (unitMonomial_mem_of_toricAdicChart T hq')) hn

end

theorem isFacetFunctional_evalNatAdd_of_isProdNatOrthant {r₁ b : ℕ} {Q : AddSubmonoid (Fin (r₁ + b) → ℤ)} {Q₁ : AddSubmonoid (Fin r₁ → ℤ)}
    (hQ : IsProdNatOrthant Q Q₁) (hT : IsToric Q) (j : Fin b) :
    Desingularization.LogResolution.BirationalAlgebra.ToricFans.IsFacetFunctional (Q : Set (Fin (r₁ + b) → ℤ)) (Pi.evalAddMonoidHom (fun _ => ℤ) (Fin.natAdd r₁ j)) := by
  refine ⟨fun a ha => ((hQ a).1 ha).2 j, ⟨natAddUnitVector j, natAddUnitVector_mem hQ j, ?_⟩, fun x hx => ?_⟩
  · show natAddUnitVector j (Fin.natAdd r₁ j) = 1
    rw [natAddUnitVector_natAdd, if_pos rfl]
  · have hx' : x (Fin.natAdd r₁ j) = 0 := hx
    have hcl : x ∈ AddSubgroup.closure (Q : Set (Fin (r₁ + b) → ℤ)) := by
      rw [hT.2.2]; exact AddSubgroup.mem_top x
    obtain ⟨a, ha, c, hc, rfl⟩ := exists_sub_eq_of_mem_closure Q hcl
    have hac : a (Fin.natAdd r₁ j) = c (Fin.natAdd r₁ j) := by
      rw [Pi.sub_apply] at hx'; omega
    have ha0 := ((hQ a).1 ha).2 j
    have hc0 := ((hQ c).1 hc).2 j
    refine ⟨a - (a (Fin.natAdd r₁ j)).toNat • natAddUnitVector j, sub_toNat_smul_natAddUnitVector_mem hQ j ha,
      c - (c (Fin.natAdd r₁ j)).toNat • natAddUnitVector j, sub_toNat_smul_natAddUnitVector_mem hQ j hc, ?_, ?_, ?_⟩
    · show (a - (a (Fin.natAdd r₁ j)).toNat • natAddUnitVector j : Fin (r₁ + b) → ℤ) (Fin.natAdd r₁ j) = 0
      rw [Pi.sub_apply, Pi.smul_apply, natAddUnitVector_natAdd, if_pos rfl, nsmul_eq_mul, Int.toNat_of_nonneg ha0, mul_one,
        sub_self]
    · show (c - (c (Fin.natAdd r₁ j)).toNat • natAddUnitVector j : Fin (r₁ + b) → ℤ) (Fin.natAdd r₁ j) = 0
      rw [Pi.sub_apply, Pi.smul_apply, natAddUnitVector_natAdd, if_pos rfl, nsmul_eq_mul, Int.toNat_of_nonneg hc0, mul_one,
        sub_self]
    · rw [hac]; abel

end ProductOrthantFacets

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem monomialNotNonUnitAtOtherFacets_of_proportionalAtDVR (h : NonunitMonomialsProportionalAtDVR.{u} p) : MonomialNotNonUnitAtOtherFacets.{u} p := by
  intro K _ _ _ A r₁ b Q Q₁ e α₁ β₁ hQ T hR O hOs hO hαO hw hu
  obtain ⟨R, hRs, hCS, hαR⟩ := hR
  have hAO := le_of_mem_spec hOs
  obtain ⟨j, hj⟩ : ∃ j : Fin b, ¬ IsUnitIn O ((e (Fin.natAdd r₁ j) : Kˣ) : K) := by
    by_contra hc
    push Not at hc
    exact hw.2 (isUnitIn_prod _ hc)
  have hejA : ((e (Fin.natAdd r₁ j) : Kˣ) : K) ∈ A := by
    have := unitMonomial_mem_of_toricAdicChart T (natAddUnitVector_mem hQ j)
    rwa [natAddUnitVector, unitMonomial_append_single] at this
  have hjN : ((e (Fin.natAdd r₁ j) : Kˣ) : K) ∈ nonUnitsIn O := ⟨hAO hejA, hj⟩
  have hcoord := unitMonomial_mem_nonUnitsIn_of_natAdd_ne_zero hQ T hAO j hjN
  have huv0 : (Pi.evalAddMonoidHom (fun _ => ℤ) (Fin.natAdd r₁ j)) (natAddUnitVector j) ≠ 0 := by
    show natAddUnitVector j (Fin.natAdd r₁ j) ≠ 0
    rw [natAddUnitVector_natAdd, if_pos rfl]; exact one_ne_zero
  obtain ⟨η, _, hOη, hRη, hηN⟩ := hCS.2.2 (Pi.evalAddMonoidHom (fun _ => ℤ) (Fin.natAdd r₁ j))
    (isFacetFunctional_evalNatAdd_of_isProdNatOrthant hQ T.toric j).1 ⟨natAddUnitVector j, natAddUnitVector_mem hQ j, huv0⟩ O hOs (fun q hq hq0 => hcoord q hq hq0)
  have hηO : η ≤ O := by
    refine le_of_isDVRSubalgebra_of_not_isUnitIn hO hOη (hAO hejA) (Units.ne_zero _) (fun hU => ?_)
    have := hηN (natAddUnitVector j) (natAddUnitVector_mem hQ j) huv0
    rw [natAddUnitVector, unitMonomial_append_single] at this
    exact this.2 hU
  have hRO : R ≤ O := hRη.trans hηO
  have hβ0 : Fin.append β₁ (0 : Fin b → ℤ) ∈ Q := by
    rw [hQ]; refine ⟨?_, fun j => by simp⟩
    convert ((hQ _).1 T.βint.1).1 using 1; funext i; simp
  have hjN' : unitMonomial e (natAddUnitVector j) ∈ nonUnitsIn O := by rw [natAddUnitVector, unitMonomial_append_single]; exact hjN
  obtain ⟨a, c, ha, _, f₁, hf₁, f₂, hf₂, hu₁, hu₂, heq⟩ := h K A Q e _ _ T R hRs hαR O hOs hO hRO hαO
    (natAddUnitVector j) (natAddUnitVector_mem hQ j) (Fin.append β₁ 0) hβ0 hjN' (by rw [unitMonomial_append_zero]; exact hu)
  have hf : ∀ f ∈ Q, IsUnitIn O (unitMonomial e f) → f (Fin.natAdd r₁ j) = 0 := fun f hf hU => by
    by_contra h0
    exact (hcoord f hf h0).2 hU
  have hj' := congrFun heq (Fin.natAdd r₁ j)
  rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, natAddUnitVector_natAdd, if_pos rfl, Fin.append_right,
    Pi.zero_apply, hf f₁ hf₁ hu₁, hf f₂ hf₂ hu₂] at hj'
  simp at hj'
  omega

theorem chartRestrictsToSubBoundaryOfCentredNonunit_of_proportionalAtDVR (h : NonunitMonomialsProportionalAtDVR.{u} p) : ChartRestrictsToSubBoundaryOfCentredNonunit.{u} p := chartRestrictsToSubBoundaryOfCentredNonunit_of_monomialNotNonUnitAtOtherFacets p (monomialNotNonUnitAtOtherFacets_of_proportionalAtDVR p h)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
