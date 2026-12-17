import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.MoveLiftValuations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.SeminormPointCenters
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.TubePointLifts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
namespace MoveMonomialValuation
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase)

universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {tt : Fin mt → k}

theorem mem_untiltTube_space_of_mem_untiltTube {l : ℕ} (F : EquivariantBoundaryVariety k K l) {V : PointSpace k K} (hM : ∃ W, F.IsBlowupModel W ∧ IsOpenSubspace V W)
    {P : UntiltPoint Vp k K tt} (hP : P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube F V) : P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube F F.X := by
  obtain ⟨hPX, hP1, ⟨R, hRV, hcR⟩, hlt⟩ := hP
  obtain ⟨W, ⟨J, -, hWJ⟩, hVW⟩ := hM
  subst hWJ
  obtain ⟨R₀, hR₀, hd₀⟩ := LiftSpecialization.exists_dominates_of_mem_normalizedBlowup (hVW.1 hRV)
  exact ⟨hPX, hP1, ⟨R₀, hR₀, LiftSpecialization.isCenter_of_dominates P hcR hd₀⟩, hlt⟩

theorem v_monomial_le_untiltIdealNorm (hC : UntiltFieldIsValued Vp) {l : ℕ} (F : EquivariantBoundaryVariety k K l) {V : PointSpace k K}
    (hM : ∃ W, F.IsBlowupModel W ∧ IsOpenSubspace V W) (c : ZariskiChart p (pullback F.X F.π) V) {P : UntiltPoint Vp k K tt}
    {j : c.S →+* WittVector p O} {τ : Fin c.n → O} (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id k K) P j τ) :
    (Vp.v (∏ i, τ i ^ c.C.α i) : ℝ) ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P := by
  obtain ⟨R, hRc, hcR⟩ := LiftSpecialization.exists_isCenter_mem_spec_of_isChartLift hC c hL
  have hRV : R ∈ V := c.sub hRc
  obtain ⟨W, ⟨J, -, hWJ⟩, hVW⟩ := hM
  subst hWJ
  obtain ⟨R₀, hR₀, hd₀⟩ := LiftSpecialization.exists_dominates_of_mem_normalizedBlowup (hVW.1 hRV)
  have hc₀ : IsCenter P R₀ := LiftSpecialization.isCenter_of_dominates P hcR hd₀
  have hbdd : BddAbove {t | ∃ R ∈ F.X, IsCenter P R ∧ ∃ f ∈ F.π R, t = P.seminorm f} := by
    refine ⟨1, ?_⟩
    rintro t ⟨R₁, hR₁, hc₁, f, hf, rfl⟩
    exact (hc₁.2 f (LiftSpecialization.subset_of_isCoherentIdeal F.var F.idl hR₁ hf)).1
  have hleX : ∀ R₁ ∈ F.X, IsCenter P R₁ → ∀ f ∈ F.π R₁, P.seminorm f ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P :=
    fun R₁ hR₁ hc₁ f hf => le_csSup hbdd ⟨R₁, hR₁, hc₁, f, hf, rfl⟩
  have hb0 : 0 ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P :=
    (LiftSpecialization.seminorm_nonneg hC P _).trans (hleX R₀ hR₀ hc₀ _ (F.pπ R₀ hR₀))
  have hpullX : ∀ f ∈ pullback F.X F.π R, P.seminorm f ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P := by
    refine LiftSpecialization.seminorm_le_of_mem_spanIn hC P hcR.1 (fun f hf => (hcR.2 f hf).1) ?_ hb0 ?_
    · rintro f ⟨R₁, hR₁, hd, hf⟩
      exact hcR.1 (hd.1 (LiftSpecialization.subset_of_isCoherentIdeal F.var F.idl hR₁ hf))
    · rintro t ⟨R₁, hR₁, hd, ht⟩
      exact hleX R₁ hR₁ (LiftSpecialization.isCenter_of_dominates P hcR hd) t ht
  have hgmem : ((∏ i, c.xA i ^ c.C.α i : c.A) : K) ∈ pullback F.X F.π R := by
    rw [c.pi R hRc]; exact Submodule.subset_span rfl
  rw [← LiftSpecialization.seminorm_coordinate_monomial_eq hC hL]
  exact hpullX _ hgmem

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {tt : Fin mt → k}

theorem isChartLift_base_of_isLift {π' : IdealSheaf k K'} {V : PointSpace k K'} {π₀ : IdealSheaf k K} {X₀ : PointSpace k K} (c : ZariskiChart p π' V)
    (cB : ZariskiChart p π₀ X₀) (Φ : cB.S →+* c.S)
    (hΦ : ∀ (a : cB.A) (sB : cB.S), Ideal.Quotient.mk _ sB = cB.fch.ι a →
      ∃ a' : c.A, (a' : K') = algebraMap K K' (a : K) ∧ c.fch.ι a' = Ideal.Quotient.mk _ (Φ sB))
    {P : UntiltPoint Vp k K' tt} {j : c.S →+* WittVector p O} {τ : Fin c.n → O} {τB : Fin cB.n → O}
    (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id k K') P j τ) (hBaseChartLift : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp cB.C (j.comp Φ) τB) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift cB (IsScalarTower.toAlgHom k K K') P (j.comp Φ) τB := by
  refine ⟨fun a ha => ?_, hBaseChartLift, fun a sB hs => ?_⟩
  · obtain ⟨sB, hsB⟩ := Ideal.Quotient.mk_surjective (cB.fch.ι ⟨a, ha⟩)
    obtain ⟨a', e, -⟩ := hΦ ⟨a, ha⟩ sB hsB
    have e' : (IsScalarTower.toAlgHom k K K') a = (a' : K') := e.symm
    rw [e']
    exact hL.1 _ a'.2
  · obtain ⟨a', e, hι⟩ := hΦ a sB hs
    obtain ⟨h, he⟩ := hL.2.2 a' (Φ sB) hι.symm
    have e' : (IsScalarTower.toAlgHom k K K') (a : K) = (a' : K') := e.symm
    have h' : (IsScalarTower.toAlgHom k K K') (a : K) ∈ P.R := by rw [e']; exact h
    refine ⟨h', ?_⟩
    rw [RingHom.comp_apply, he]
    exact congrArg P.η (Subtype.ext e'.symm)

end
end MoveMonomialValuation
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
