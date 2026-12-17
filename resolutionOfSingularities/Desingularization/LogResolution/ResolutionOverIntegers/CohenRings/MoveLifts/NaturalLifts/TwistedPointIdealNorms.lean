import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.TwistedPointCenters
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.NormalizedBlowupPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase)

universe u

namespace TwistedMoveLift.TeichmullerTwist

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {tt : Fin mt → k}

theorem one_mem_spanIn_iff_exists_isUnitIn (hC : UntiltFieldIsValued Vp) (P : UntiltPoint Vp k K' tt) {S : Set K'} (hS : S ⊆ P.R) :
    (1 : K') ∈ spanIn P.R S ↔ ∃ s ∈ S, IsUnitIn P.R s := by
  haveI := LiftSpecialization.isLocalRing_support hC P
  constructor
  · intro h1
    by_contra hn
    push_neg at hn
    have := (LiftSpecialization.not_isUnitIn_of_mem_spanIn le_rfl (fun t ht => ⟨hS ht, hn t ht⟩)) 1 h1
    exact this.2 (LiftSpecialization.isUnitIn_one _)
  · rintro ⟨s, hs, hU⟩
    have e : (1 : K') = (⟨s⁻¹, hU.2.2⟩ : P.R) • s := by
      rw [Subalgebra.smul_def, smul_eq_mul]; exact (inv_mul_cancel₀ hU.2.1).symm
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hs)

theorem untiltIdealNorm_le_of_seminorm_piece_eq (hC : UntiltFieldIsValued Vp) {l : ℕ} (F : EquivariantBoundaryVariety k K' l) (P₁ P₂ : UntiltPoint Vp k K' tt)
    (hcen : ∀ R ∈ F.X, IsCenter P₁ R → IsCenter P₂ R) (hv : ∀ u f, f ∈ F.G.pc u → P₁.seminorm f = P₂.seminorm f) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P₁ ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P₂ := by
  have hbdd : BddAbove {t | ∃ R ∈ F.X, IsCenter P₂ R ∧ ∃ f ∈ F.π R, t = P₂.seminorm f} := by
    refine ⟨1, ?_⟩
    rintro t ⟨R, hR, hc, f, hf, rfl⟩
    exact (hc.2 f (LiftSpecialization.subset_of_isCoherentIdeal F.var F.idl hR hf)).1
  have h0 : 0 ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P₂ := Real.sSup_nonneg fun t ⟨R, _, _, f, _, ht⟩ => by
    rw [ht]; exact LiftSpecialization.seminorm_nonneg hC P₂ f
  refine Real.sSup_le ?_ h0
  rintro t ⟨R, hR, hc, f, hf, rfl⟩
  obtain ⟨A', hA'c, hA'i, hRA', hA'X⟩ := F.inv R hR
  obtain ⟨S, hSA, hShom, hSπ⟩ := F.πinv A' hA'c hA'i hA'X
  have hc₂ := hcen R hR hc
  rw [hSπ R hRA'] at hf
  refine LiftSpecialization.seminorm_le_of_mem_spanIn hC P₁ hc.1 (fun g hg => (hc.2 g hg).1)
    (fun s hs => hc.1 (LiftSpecialization.le_of_mem_spec hRA' (hSA hs))) h0 (fun s hs => ?_) f hf
  obtain ⟨u, hu⟩ := hShom s hs
  rw [hv u s hu]
  exact le_csSup hbdd ⟨R, hR, hc₂, s, by rw [hSπ R hRA']; exact Submodule.subset_span hs, rfl⟩

variable {l : ℕ} (F : EquivariantBoundaryVariety k K' l) (A : Subalgebra k K') (hA : F.G.IsHomogeneous A) (Q : UntiltPoint Vp k K' tt) (hAQ : A ≤ Q.R) (γ : Fin l → Oˣ)
variable [IsDomain (UntiltRing Vp Q.ξ)]

theorem one_mem_boundaryIdeal_twistedPoint_iff (hC : UntiltFieldIsValued Vp) (hAc : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hAX : spec A ⊆ F.X) (hQA : Q.R ∈ spec A) :
    (1 : K') ∈ F.π (twistedPoint F.G A hA Q hAQ γ).R ↔ (1 : K') ∈ F.π Q.R := by
  obtain ⟨S, hSA, hShom, hSπ⟩ := F.πinv A hAc hA hAX
  have hR0 : (twistedPoint F.G A hA Q hAQ γ).R ∈ spec A := ⟨_, inferInstance, rfl⟩
  rw [hSπ _ hR0, hSπ _ hQA, one_mem_spanIn_iff_exists_isUnitIn hC _ (fun s hs => AdjoinInverseChart.le_localizationAt A _ (hSA hs)),
    one_mem_spanIn_iff_exists_isUnitIn hC _ (fun s hs => hAQ (hSA hs))]
  refine exists_congr fun s => and_congr_right fun hs => ?_
  obtain ⟨u, hu⟩ := hShom s hs
  have h₁ : s ∈ Q.R := hAQ (hSA hs)
  obtain ⟨h₀, e⟩ := mem_twistedSupport_of_mem_support F.G A hA Q hAQ γ hQA hu h₁
  have k0 := (twistedPoint F.G A hA Q hAQ γ).ker ⟨s, h₀⟩
  have k1 := Q.ker ⟨s, h₁⟩
  rw [← not_iff_not, ← k0, ← k1]
  show twistedSpecialization F.G A hA Q hAQ γ ⟨s, h₀⟩ = 0 ↔ _
  rw [e, Units.mul_right_eq_zero]

theorem untiltIdealNorm_twistedPoint (hC : UntiltFieldIsValued Vp) (hγ : ∀ i, Vp.v ((γ i : O) - 1) < 1) (hQA : Q.R ∈ spec A) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π (twistedPoint F.G A hA Q hAQ γ) = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π Q :=
  le_antisymm
    (untiltIdealNorm_le_of_seminorm_piece_eq hC F _ Q (fun _ hR hc => isCenter_of_isCenter_twistedPoint F.G A hA Q hAQ γ hC hQA hγ F.inv hR hc)
      (fun u f hf => (twistedPoint_of_mem_piece F.G A hA Q hAQ γ hC hQA u f hf).2.1))
    (untiltIdealNorm_le_of_seminorm_piece_eq hC F Q _ (fun _ hR hc => isCenter_twistedPoint F.G A hA Q hAQ γ hC hQA hγ F.inv hR hc)
      (fun u f hf => (twistedPoint_of_mem_piece F.G A hA Q hAQ γ hC hQA u f hf).2.1.symm))

theorem twistedPoint_mem_untiltTube_iff (hC : UntiltFieldIsValued Vp) (hAc : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hAX : spec A ⊆ F.X)
    (hγ : ∀ i, Vp.v ((γ i : O) - 1) < 1) (hQA : Q.R ∈ spec A) {Asp : PointSpace k K'} (hInv : F.G.IsCoveredByHomogeneousCharts Asp) :
    twistedPoint F.G A hA Q hAQ γ ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube F Asp ↔ Q ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube F Asp := by
  have hR0X : (twistedPoint F.G A hA Q hAQ γ).R ∈ F.X := hAX ⟨_, inferInstance, rfl⟩
  constructor
  · rintro ⟨-, h1, ⟨R, hR, hc⟩, hlt⟩
    exact ⟨hAX hQA, (one_mem_boundaryIdeal_twistedPoint_iff F A hA Q hAQ γ hC hAc hAX hQA).1 h1,
      ⟨R, hR, isCenter_of_isCenter_twistedPoint F.G A hA Q hAQ γ hC hQA hγ hInv hR hc⟩,
      by rw [← untiltIdealNorm_twistedPoint F A hA Q hAQ γ hC hγ hQA]; exact hlt⟩
  · rintro ⟨-, h1, ⟨R, hR, hc⟩, hlt⟩
    exact ⟨hR0X, (one_mem_boundaryIdeal_twistedPoint_iff F A hA Q hAQ γ hC hAc hAX hQA).2 h1,
      ⟨R, hR, isCenter_twistedPoint F.G A hA Q hAQ γ hC hQA hγ hInv hR hc⟩,
      by rw [untiltIdealNorm_twistedPoint F A hA Q hAQ γ hC hγ hQA]; exact hlt⟩

end

end TwistedMoveLift.TeichmullerTwist

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.TwistedMoveLift.TeichmullerTwist in
theorem existsTwistedUntiltPointOfStandingHyp (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) : ExistsTwistedUntiltPointOfStandingHyp Λ p κ red s t φ := by
  intro hW K K' _ _ _ _ _ _ _ _ F₀ N l X' V O _ _ _ Vp hs
  intro Q γ hQX hγ
  have hC : UntiltFieldIsValued Vp := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp
  haveI : IsDomain (UntiltRing Vp Q.ξ) := (hC Q.ξ Q.dist).2.1
  obtain ⟨A, hAc, hAi, hQA, hAX⟩ := X'.F.inv Q.R hQX
  have hAQ := LiftSpecialization.le_of_mem_spec hQA
  exact ⟨twistedPoint X'.F.G A hAi Q hAQ γ, rfl, hAX ⟨_, inferInstance, rfl⟩,
    twistedPoint_mem_untiltTube_iff X'.F A hAi Q hAQ γ hC hAc hAX hγ hQA hs.2.2.1.2.1,
    twistedPoint_mem_untiltTube_iff X'.F A hAi Q hAQ γ hC hAc hAX hγ hQA X'.F.inv,
    fun u f hf => twistedPoint_of_mem_piece X'.F.G A hAi Q hAQ γ hC hQA u f hf⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
