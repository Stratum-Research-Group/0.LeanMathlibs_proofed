import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.LiftBoundaryGenerator
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.DoubleChartCorrespondence
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.LiesUnder

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltFieldIsValued untiltNorm UntiltRing UntiltField)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (boundaryTube)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem one_mem_spanIn_singleton_iff {R : Subalgebra k K} {g : K} (hg : g ∈ R) :
    (1 : K) ∈ spanIn R {g} ↔ IsUnitIn R g := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
    have e : (a : K) * g = 1 := by rw [← ha]; rfl
    have hg0 : g ≠ 0 := by rintro rfl; rw [mul_zero] at e; exact zero_ne_one e
    refine ⟨hg, hg0, ?_⟩
    rw [show g⁻¹ = (a : K) from (eq_inv_of_mul_eq_one_left e).symm]
    exact a.2
  · rintro ⟨-, hg0, hinv⟩
    refine Submodule.mem_span_singleton.2 ⟨⟨g⁻¹, hinv⟩, ?_⟩
    show g⁻¹ * g = 1
    exact inv_mul_cancel₀ hg0

theorem pullback_self_subset {jj : ℕ} (F : EquivariantBoundaryVariety k K jj) {R : Subalgebra k K} [IsLocalRing R] (hR : R ∈ F.X) :
    pullback F.X F.π R ⊆ F.π R := by
  intro x hx
  change x ∈ Submodule.span R _ at hx
  obtain ⟨A, hA, hRA, hAX⟩ := exists_isChart_mem_spec F.var hR
  obtain ⟨S, -, -, -, eS⟩ := F.idl A hA hAX
  rw [eS R hRA]
  change x ∈ Submodule.span R S
  refine (Submodule.span_le.2 ?_) hx
  rintro f ⟨R₁, hR₁, hd, hf⟩
  have e : R = R₁ := eq_of_dominates F.var hR hR₁ (dominates_refl R) hd
  subst e
  rw [eS _ hRA] at hf
  exact hf

end

section
variable {Vp : PerfectCompleteValuation p O} {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb]
  [Algebra kb Kb] {mt : ℕ} {tl : Fin mt → Λ}
theorem mem_tube_of_isLift (hC : UntiltFieldIsValued Vp) {jj : ℕ} (F : EquivariantBoundaryVariety Λ K jj) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb)
    (hch : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.R ∧ spec D.R ⊆ F.X ∧ ∀ R ∈ spec D.R, pullback F.X F.π R = spanIn R {((D.πR : D.R) : K)})
    (P : UntiltPoint Vp Λ K tl) (j : D.S →+* WittVector p O) (hL : D.IsChartLift Vp P j) (hsp : P.R ∈ spec D.R) :
    UntiltPointSubalgebra.toLocalSeminorm hC P ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube F F.X := by
  obtain ⟨-, hsub, hpull⟩ := hch
  have hX : P.R ∈ F.X := hsub hsp
  obtain ⟨hne, hlt⟩ := v_ne_zero_and_lt_one_of_isLift hC hL
  have hπP : ((D.πR : D.R) : K) ∈ P.R := hL.1 D.πR
  have hU : IsUnitIn P.R ((D.πR : D.R) : K) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartLiftSeminorm.isUnitIn_of_seminorm_ne_zero hC P hπP hne
  haveI := isLocalRing_R hC P
  refine ⟨hX, ?_, ?_⟩
  · have h1 : (1 : K) ∈ pullback F.X F.π P.R := by
      rw [hpull _ hsp, one_mem_spanIn_singleton_iff hπP]; exact hU
    exact pullback_self_subset F hX h1
  · have hc := PointLtOneIdeal.isCenter_localizationAt_pointLtOneIdeal hC P D.R (mem_and_v_le_one_of_isLift hC hL)
    obtain ⟨R₀, hR₀, hc⟩ : ∃ R₀ ∈ spec D.R, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R₀ := ⟨_, ⟨_, PointLtOneIdeal.pointLtOneIdeal_isPrime hC P D.R _, rfl⟩, hc⟩
    refine ⟨R₀, ⟨hsub hR₀, ?_⟩, hc⟩
    have hπ0 : ((D.πR : D.R) : K) ∈ R₀ := le_of_mem_spec hR₀ D.πR.2
    rw [hpull R₀ hR₀, one_mem_spanIn_singleton_iff hπ0]
    exact (hc.2 _ hπ0).2.1 hlt

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.LiesUnder
