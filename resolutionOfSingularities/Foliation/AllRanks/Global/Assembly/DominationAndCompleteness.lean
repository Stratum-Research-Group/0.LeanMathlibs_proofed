import Foliation.AllRanks.Global.Assembly.PrincipalizedSpecFirstClauses
import Foliation.Curves.GaloisCharts.CoarseSpaceDominationTransfer
import Foliation.Curves.GaloisCharts.DominatingValuationExtension
import Foliation.Curves.GaloisCharts.NormalModelChartsValuation

open AlgebraicGeometry CategoryTheory Foliation.Statement CompleteModels RationalCharts Desingularization.LogRegularModels Foliation.Compat.Torification Foliation.Curves.GlobalStep

universe u

set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.Assembly

section Aux
variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem coe_mem_integralClosureInField (K : IntermediateField k E) (A : Subalgebra k K) (L : IntermediateField k E)
    (hKL : K ≤ L) (a : A) : (((a : K) : E)) ∈ integralClosureInField K A L := by
  refine ⟨?_, hKL (a : K).2⟩
  show _root_.IsIntegral (mapToExtension K A) (((a : K) : E))
  have h := isIntegral_algebraMap (R := mapToExtension K A) (A := E)
    (x := (⟨((a : K) : E), Subalgebra.mem_map.2 ⟨(a : K), a.2, rfl⟩⟩ : mapToExtension K A))
  exact h

theorem mem_interSubfield {K : IntermediateField k E} {O : Subalgebra k E} {x : K} :
    x ∈ interSubfield K O ↔ (x : E) ∈ O := Iff.rfl

end Aux

theorem interSubfield_dominates_localRing_of_member : KummerQuotientModelDominates.{u} := by
  intro R hR P hP k E _ _ _ _ _ _ K F sX s1 AX π A1 A f L hTC hD hf O hO
  have hf0 : (⟨_, hf⟩ : integralClosureInField K A L) ≠ 0 := fun h =>
    hTC.2.2.2.1 (Subtype.ext (by have h' := congrArg Subtype.val h; exact h'))
  haveI := specResolutionSeq_isIntegral R hR.1 k (integralClosureInField K A L) hD
  haveI := principalizationOfResolvedSpec_isIntegral R hR.1 P k (integralClosureInField K A L) hD ⟨_, hf⟩ hf0 hP
  have hDO := base_le_of_mem_principalizedResolutionLocalRings R hR.1 P k (integralClosureInField K A L) hD ⟨_, hf⟩ hf0 hP O hO
  have : IsLocalRing O := (isRegularLocalRing_of_mem_principalizedResolutionLocalRings R hR.1 P k (integralClosureInField K A L) hD ⟨_, hf⟩ hf0 hP O hO).toIsLocalRing
  have hKL : K ≤ L := hTC.2.2.2.2.2.1
  have hAO : ∀ a : A, (((a : K) : E)) ∈ O := fun a => hDO (coe_mem_integralClosureInField K A L hKL a)
  let φ : A →+* O := (K.val.toRingHom.comp A.val.toRingHom).codRestrict O hAO
  let Pr : Ideal A := (IsLocalRing.maximalIdeal O).comap φ
  have hPr : Pr.IsPrime := Ideal.comap_isPrime φ (IsLocalRing.maximalIdeal O)
  have hc : ∀ a : A, a ∈ Pr ↔ IsNonunitIn (interSubfield K O : Set K) (a : K) := by
    intro a
    show φ a ∈ IsLocalRing.maximalIdeal O ↔ _
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, Curves.GaloisCharts.subalgebra_isUnit_iff]
    show ¬ ((((a : K) : E)) ≠ 0 ∧ (((a : K) : E))⁻¹ ∈ O) ↔ _
    have h1 : ((a : K) : E) = 0 ↔ (a : K) = 0 := by
      constructor
      · intro h; exact Subtype.ext h
      · intro h; rw [h]; rfl
    have h2 : (((a : K) : E))⁻¹ ∈ O ↔ (a : K)⁻¹ ∈ (interSubfield K O : Set K) := by
      rw [SetLike.mem_coe, mem_interSubfield, IntermediateField.coe_inv]
    simp only [IsNonunitIn, ne_eq, h1, h2, not_and]
    tauto
  refine ⟨Desingularization.LogRegularModels.localizationAt A Pr, hTC.2.1 ⟨Pr, hPr, rfl⟩, ?_⟩
  rw [← localizationSet_eq_localizationAt hPr]
  exact Curves.GaloisCharts.ringDominates_localizationSet_of_nonunits_eq A Pr (interSubfield K O) (fun a => hAO a) hc

theorem valuationRing_dominates_interSubfield_member : KummerQuotientModelComplete.{u} := by
  intro R hR P hP k E _ _ _ _ _ _ K F sX s1 AX π A1 A f L hTC hD hf V hV hAV
  have hf0 : (⟨_, hf⟩ : integralClosureInField K A L) ≠ 0 := fun h =>
    hTC.2.2.2.1 (Subtype.ext (by have h' := congrArg Subtype.val h; exact h'))
  haveI := specResolutionSeq_isIntegral R hR.1 k (integralClosureInField K A L) hD
  haveI := principalizationOfResolvedSpec_isIntegral R hR.1 P k (integralClosureInField K A L) hD ⟨_, hf⟩ hf0 hP
  obtain ⟨W, hW⟩ := Curves.GaloisCharts.exists_valuationSubring_comap_algebraMap_eq (K := K) (L := E) V
  have hWk : ∀ c : k, algebraMap k E c ∈ W := by
    intro c
    rw [IsScalarTower.algebraMap_apply k K E, hW]
    exact hV c
  have hDW : ((integralClosureInField K A L : Subalgebra k E) : Set E) ⊆ W := by
    intro x hx
    refine Curves.GaloisCharts.mem_valuationSubring_of_isIntegral (R := mapToExtension K A) W (fun r => ?_) x hx.1
    obtain ⟨a, ha, hae⟩ := Subalgebra.mem_map.1 r.2
    have : algebraMap (mapToExtension K A) E r = algebraMap K E a := by
      show ((r : E)) = ((a : E))
      exact hae.symm
    rw [this, hW]
    exact hAV ha
  obtain ⟨O, hO, hdom⟩ := exists_mem_principalizedResolutionLocalRings_dominates R hR.1 P k (integralClosureInField K A L) hD ⟨_, hf⟩ hf0 hP W hWk hDW
  have hres : ∀ a : K, algebraMap K E a ∈ (O : Set E) ↔ a ∈ (interSubfield K O : Set K) := fun a => Iff.rfl
  refine ⟨O, hO, fun x hx => (hW x).1 (hdom.1 hx), fun z hz => ?_⟩
  rw [Curves.GaloisCharts.isNonunitIn_iff_of_map (algebraMap K E) (O : Set E) (interSubfield K O : Set K) hres z,
    hdom.2 (algebraMap K E z) hz]
  exact (Curves.GaloisCharts.isNonunitIn_iff_of_map (algebraMap K E) (W : Set E) (V : Set K) hW z).symm

end Foliation.AllRanks.Global.Assembly
