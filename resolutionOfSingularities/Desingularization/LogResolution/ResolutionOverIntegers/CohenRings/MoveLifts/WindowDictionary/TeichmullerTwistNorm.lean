import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ChartLiftTwistInBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.ChartLiftTube
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SeparatedBallLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableBlowupWindow
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusTwistLocalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k} {j : ℕ} (hC : UntiltFieldIsValued Vp) (G : TorusGrading k K j)
variable {π : IdealSheaf k K} {V : PointSpace k K} (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π V) (hInv : G.IsHomogeneous c.A) (c₀ : Fin j → Oˣ)

theorem untiltIdealNorm_teichmullerTwist (hc₀ : ∀ k, Vp.v ((c₀ k : O) - 1) < 1) (sepV : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SeparatedSpaceBall.IsSeparatedSpace V) {J : IdealSheaf k K}
    (S : Set K) (hSA : S ⊆ c.A) (hSh : ∀ s ∈ S, ∃ l, s ∈ G.pc l) (hJ : ∀ R ∈ spec c.A, J R = spanIn R S)
    {Q : UntiltPoint Vp k K t} {jQ : c.S →+* WittVector p O} {τ : Fin c.n → O}
    (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id k K) Q jQ τ)
    (hcQ : c.A ≤ Q.R) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V J (teichmullerTwist hC G c hInv c₀ Q hcQ) = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V J Q := by
  obtain ⟨R, hR, hcR⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.TwistedMoveLift.exists_mem_spec_isCenter_of_isChartLift hC c hL
  have hcR' := isCenter_teichmullerTwist hC G c hInv c₀ hc₀ Q hcQ hR hcR
  have hAR : c.A ≤ R := by obtain ⟨q, -, rfl⟩ := hR; exact le_localizationAt c.A q
  refine untiltIdealNorm_eq_of_seminorm_eq_on_span hC sepV (c.sub hR) hcR hcR' (hSA.trans hAR) (hJ R hR) fun s hs => ?_
  obtain ⟨l, hl⟩ := hSh s hs
  exact teichmullerTwist_seminorm_of_mem_piece hC G c hInv c₀ hc₀ Q hcQ hl (hcQ (hSA hs)) (le_support_teichmullerTwist hC G c hInv c₀ Q hcQ (hSA hs))
end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k} {j : ℕ} (hC : UntiltFieldIsValued Vp)

theorem ballSupNorm_teichmullerTwist (hBR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated k) (hAC : MonicPolynomialsHaveRoots Vp) (F : EquivariantBoundaryVariety k K j) (V : PointSpace k K)
    (sepV : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SeparatedSpaceBall.IsSeparatedSpace V)
    (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) V) (hTL : TorusTwistLiftOfGradedChart Vp c.n c.S) (hInv : F.G.IsHomogeneous c.A)
    (𝒢 : GradedChart (p := p) c.C j)
    (hlift : ∀ (l : Fin j → ℤ) (a : c.A), (a : K) ∈ F.G.pc l → ∃ s ∈ 𝒢.𝒜 l, Ideal.Quotient.mk _ s = c.fch.ι a)
    (c₀ : Fin j → Oˣ) (hc₀ : ∀ k, Vp.v ((c₀ k : O) - 1) < 1)
    {T I : IdealSheaf k K} (ST SI : Set K) (hSTA : ST ⊆ c.A) (hSTh : ∀ s ∈ ST, ∃ l, s ∈ F.G.pc l)
    (hT : ∀ R ∈ spec c.A, T R = spanIn R ST) (hSIA : SI ⊆ c.A) (hSIh : ∀ s ∈ SI, ∃ l, s ∈ F.G.pc l)
    (hI : ∀ R ∈ spec c.A, I R = spanIn R SI)
    {P : UntiltPoint Vp k K t} {jP : c.S →+* WittVector p O} {τP : Fin c.n → O}
    (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id k K) P jP τP)
    (hcP : c.A ≤ P.R) (hr : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V T P < 1) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ballSupNorm F V T I (teichmullerTwist hC F.G c hInv c₀ P hcP) = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ballSupNorm F V T I P := by
  obtain ⟨jc, hjc, hLc, hFFc, -, -⟩ := hTL c.C j 𝒢 (teichmullerUnit c₀) jP τP hL.2.1
  have hLP' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id k K) (teichmullerTwist hC F.G c hInv c₀ P hcP) jc τP :=
    isChartLift_teichmullerTwist hC F.G c hInv c₀ 𝒢 hlift hc₀ hL hjc hFFc hLc
  have hrT := untiltIdealNorm_teichmullerTwist hC F.G c hInv c₀ hc₀ sepV ST hSTA hSTh hT hL hcP
  set r := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V T P).toNNReal with hrdef
  have hr1 : r < 1 := by rw [hrdef]; exact (Real.toNNReal_lt_one).2 hr
  have hBR' := hBR K K p O Vp (m := m) (t := t) hAC hC (pullback F.X F.π) V sepV (AlgHom.id k K) c
  have hc₀' : ∀ k, Vp.v (((fun k => (c₀ k)⁻¹) k : O) - 1) < 1 := fun k => valuation_inv_sub_one_lt_one (c₀ k) (hc₀ k)
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ballSupNorm
  rw [hrT]
  congr 1
  ext x
  constructor
  · rintro ⟨Q1, hQ1, rfl⟩
    obtain ⟨j1, τ1, hL1, hsc1, hd1⟩ := hBR' _ Q1 jc τP r false hLP' hr1.le (fun _ => hr1) hQ1
    obtain ⟨j1c, hj1c, hL1c, hFF1c, -, -⟩ := hTL c.C j 𝒢 (teichmullerUnit fun k => (c₀ k)⁻¹) j1 τ1 hL1.2.1
    have hcQ1 : c.A ≤ Q1.R := fun a ha => (hL1.1 a ha).1
    have hQ2 := isChartLift_teichmullerTwist hC F.G c hInv (fun k => (c₀ k)⁻¹) 𝒢 hlift hc₀' hL1 hj1c hFF1c hL1c
    have hback : ∀ u s, s ∈ 𝒢.𝒜 u → jP s =
        ((∏ k, teichmullerUnit (p := p) (fun k => (c₀ k)⁻¹) k ^ u k : (WittVector p O)ˣ) : WittVector p O) * jc s := by
      intro u s hs
      rw [hjc u s hs, ← mul_assoc, prod_teichmullerUnit_inv_zpow_mul, one_mul]
    refine ⟨teichmullerTwist hC F.G c hInv (fun k => (c₀ k)⁻¹) Q1 hcQ1,
      inBall_of_isChartLift_of_twist c hTL 𝒢 (teichmullerUnit fun k => (c₀ k)⁻¹) hLc hL1.2.1 hL.2.1 hback hj1c hsc1 hd1 hL hQ2, ?_⟩
    exact (untiltIdealNorm_teichmullerTwist hC F.G c hInv (fun k => (c₀ k)⁻¹) hc₀' sepV SI hSIA hSIh hI hL1 hcQ1).symm
  · rintro ⟨Q, hQ, rfl⟩
    obtain ⟨jQ, τQ, hLQ, hscQ, hdQ⟩ := hBR' _ Q jP τP r false hL hr1.le (fun _ => hr1) hQ
    obtain ⟨jQc, hjQc, hLQc, hFFQc, -, -⟩ := hTL c.C j 𝒢 (teichmullerUnit c₀) jQ τQ hLQ.2.1
    have hcQ : c.A ≤ Q.R := fun a ha => (hLQ.1 a ha).1
    have hQ' := isChartLift_teichmullerTwist hC F.G c hInv c₀ 𝒢 hlift hc₀ hLQ hjQc hFFQc hLQc
    refine ⟨teichmullerTwist hC F.G c hInv c₀ Q hcQ,
      inBall_of_isChartLift_of_twist c hTL 𝒢 (teichmullerUnit c₀) hL.2.1 hLQ.2.1 hLc hjc hjQc hscQ hdQ hLP' hQ', ?_⟩
    exact (untiltIdealNorm_teichmullerTwist hC F.G c hInv c₀ hc₀ sepV SI hSIA hSIh hI hLQ hcQ).symm
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusTwistLocalization
