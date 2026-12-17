import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.TwistedUntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.TubePointLifts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdjoinInverse
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogBlowupProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MoveLiftExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.AdditiveReduction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase)

universe u

namespace TwistedMoveLift

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {tt : Fin mt → k}

theorem untiltNorm_map_prod_coord_pow {ξ : WittVector p O} (hξ : IsDistinguished Vp ξ) {n : ℕ} {S : Type*} [CommRing S]
    (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) {j : S →+* WittVector p O}
    {τ : Fin n → O} (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp C j τ) :
    untiltNorm Vp ξ (j (∏ i, C.coord i ^ C.α i)) = Vp.v (∏ i, τ i ^ C.α i) := by
  obtain ⟨W, hW⟩ := MoveLiftExists.exists_unit_map_monomial_pow_eq_teichmuller_mul Vp C 1 j τ hj
  simp only [one_mul, pow_one] at hW
  rw [hW]
  exact SimilarityReduction.untiltNorm_teichmuller_mul_unit Vp hξ _ W.isUnit

theorem exists_mem_spec_isCenter_of_isChartLift (hC : UntiltFieldIsValued Vp) {π : IdealSheaf k K'} {U : PointSpace k K'} (c : ZariskiChart p π U)
    {P : UntiltPoint Vp k K' tt}
    {j : c.S →+* WittVector p O} {τ : Fin c.n → O} (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id k K') P j τ) :
    ∃ R ∈ spec c.A, IsCenter P R :=
  LiftSpecialization.exists_isCenter_mem_spec_of_isChartLift hC c hL

theorem untiltIdealNorm_le_of_isChartLift (hC : UntiltFieldIsValued Vp) {l : ℕ} (F : EquivariantBoundaryVariety k K' l) {V : PointSpace k K'} {J : IdealSheaf k K'}
    (hVW : V ⊆ normalizedBlowup F.X J) (c : ZariskiChart p (pullback F.X F.π) V) {P : UntiltPoint Vp k K' tt}
    {j : c.S →+* WittVector p O} {τ : Fin c.n → O}
    (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id k K') P j τ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P ≤ (Vp.v (∏ i, τ i ^ c.C.α i) : ℝ) := by
  obtain ⟨R₁, hR₁, hc₁⟩ := exists_mem_spec_isCenter_of_isChartLift hC c hL
  obtain ⟨R₀, hR₀, hd⟩ := LiftSpecialization.exists_dominates_of_mem_normalizedBlowup (hVW (c.sub hR₁))
  have hc₀ := LiftSpecialization.isCenter_of_dominates P hc₁ hd
  have hm : ((∏ i, c.xA i ^ c.C.α i : c.A) : K') ∈ P.R := (hL.1 _ (Subtype.property _)).1
  have hmv : P.seminorm ((∏ i, c.xA i ^ c.C.α i : c.A) : K') = (Vp.v (∏ i, τ i ^ c.C.α i) : ℝ) :=
    LiftSpecialization.seminorm_coordinate_monomial_eq hC hL
  refine Real.sSup_le ?_ (NNReal.coe_nonneg _)
  rintro t ⟨R, hR, hcR, f, hf, rfl⟩
  have e : R = R₀ := LiftSpecialization.eq_of_isCenter_of_isCenter hC F.var P hR hR₀ hcR hc₀
  subst e
  have hf' : f ∈ pullback F.X F.π R₁ := Submodule.subset_span ⟨R, hR, hd, hf⟩
  rw [c.pi R₁ hR₁] at hf'
  exact LiftSpecialization.seminorm_le_of_mem_spanIn hC P hc₁.1 (fun f hf => (hc₁.2 f hf).1) (by rintro x rfl; exact hm)
    (NNReal.coe_nonneg _) (by rintro x rfl; exact hmv.le) f hf'

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {tt : Fin mt → k}

theorem mem_untiltTube_and_exists_isChartLift_of_isMove (hC : UntiltFieldIsValued Vp) (hAC : MonicPolynomialsHaveRoots Vp) {F₀ : InvertibleBoundaryVariety k K 0 p tt} {N l : ℕ}
    {X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'}
    {V : PointSpace k K'} (hStd : StandingHypotheses p F₀ X' V Vp N) {W : PointSpace k K'} (hW : IsNormalVariety W) (hVW : V ⊆ W)
    (c : ZariskiChart p (pullback X'.F.X X'.F.π) V) {P Q : UntiltPoint Vp k K' tt} {j : c.S →+* WittVector p O}
    {τ : Fin c.n → O}
    (hP : P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube X'.F V) (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id k K') P j τ) (hM : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove (some N) X' P Q true) :
    Q ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube X'.F V ∧ ∃ (jQ : c.S →+* WittVector p O) (τQ : Fin c.n → O),
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id k K') Q jQ τQ ∧
      Vp.v (∏ i, τQ i ^ c.C.α i) = Vp.v (∏ i, τ i ^ c.C.α i) := by
  obtain ⟨R, hRV, hsg, hmono⟩ := hStd.2.2.1.2 P hP Q hM
  obtain ⟨hQX, hQ1, -, hQlt⟩ := hM.2.1
  have hQV : Q ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube X'.F V := ⟨hQX, hQ1, ⟨R, hRV, hsg.2.1⟩, hQlt⟩
  refine ⟨hQV, ?_⟩
  obtain ⟨R₁, hR₁, hc₁⟩ := exists_mem_spec_isCenter_of_isChartLift hC c hL
  have e1 : R = R₁ := LiftSpecialization.eq_of_isCenter_of_isCenter hC hW P (hVW hRV) (hVW (c.sub hR₁)) hsg.1 hc₁
  subst e1
  obtain ⟨RQ, hRQ, hcQ, -, hlift⟩ := LiftSpecialization.exists_isCenter_isChartLift_of_mem_untiltTube hAC X'.F V hStd.2.2.2 Q hQV
  have e2 : RQ = R := LiftSpecialization.eq_of_isCenter_of_isCenter hC hW Q (hVW hRQ) (hVW hRV) hcQ hsg.2.1
  subst e2
  obtain ⟨jQ, τQ, hLQ, -⟩ := hlift c hR₁
  refine ⟨jQ, τQ, hLQ, ?_⟩
  have hPm : P.seminorm ((∏ i, c.xA i ^ c.C.α i : c.A) : K') = (Vp.v (∏ i, τ i ^ c.C.α i) : ℝ) :=
    LiftSpecialization.seminorm_coordinate_monomial_eq hC hL
  have hQm : Q.seminorm ((∏ i, c.xA i ^ c.C.α i : c.A) : K') = (Vp.v (∏ i, τQ i ^ c.C.α i) : ℝ) :=
    LiftSpecialization.seminorm_coordinate_monomial_eq hC hLQ
  have hmR : ((∏ i, c.xA i ^ c.C.α i : c.A) : K') ∈ RQ := LiftSpecialization.le_of_mem_spec hR₁ (Subtype.property _)
  have hmono' : ((∏ i, c.xA i ^ c.C.α i : c.A) : K') ∈ boundaryMonoid (pullback X'.F.X X'.F.π) RQ := by
    refine ⟨hmR, fun h0 => ?_, ?_⟩
    · have h0' : P.seminorm ((∏ i, c.xA i ^ c.C.α i : c.A) : K') = 0 := by
        rw [h0]; exact LiftSpecialization.seminorm_zero hC P
      rw [hPm] at h0'
      exact hL.2.1.2.1 (Vp.eq_zero _ (by exact_mod_cast h0'))
    · intro f hf
      rw [c.pi RQ hR₁] at hf
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hf
      refine ⟨?_, 1, ?_⟩
      · rw [Subalgebra.smul_def, smul_eq_mul]; exact mul_mem r.2 hmR
      · rw [pow_one]; exact Submodule.smul_mem _ r (Submodule.subset_span rfl)
  have := hmono _ hmono'
  rw [hQm, hPm] at this
  exact_mod_cast this

end

end TwistedMoveLift

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
