import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.PrincipalBoundaryCenterComparison
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.DoubleChartCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPairWithReduction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.CorrespondenceDistance
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.ChartDistanceUltrametric
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltNormOnChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPair
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormValuation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussQuotientTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.FormalExpansionChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.ReductionWithLiftedGenerators
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupNormOnBall end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupNormOnBall
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltSupNormOnBall
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance NNReal
universe u

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable (V : PerfectCompleteValuation p O)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltSupNormOnBall.untiltNorm_congr_span {ξ ξ' : WittVector p O} (h : Ideal.span {ξ} = Ideal.span {ξ'}) (x : WittVector p O) :
    untiltNorm V ξ x = untiltNorm V ξ' x := by
  unfold untiltNorm
  congr 2
  ext c
  simp only [Set.mem_ofPred_eq]
  rw [show ({WittVector.teichmuller p c, ξ} : Set (WittVector p O))
      = insert (WittVector.teichmuller p c) {ξ} from rfl,
    show ({WittVector.teichmuller p c, ξ'} : Set (WittVector p O))
      = insert (WittVector.teichmuller p c) {ξ'} from rfl,
    Ideal.span_insert, Ideal.span_insert, h]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltSupNormOnBall.untiltNormMonoidHom (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) :
    WittVector p O →* ℝ≥0 where
  toFun := untiltNorm V ξ
  map_one' := (hN ξ hξ).2.2.2.2.2.2.2.2.2.1 1 isUnit_one
  map_mul' := (hN ξ hξ).2.1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltSupNormOnBall.untiltNormMonoidHom_apply (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (x : WittVector p O) :
    untiltNormMonoidHom V hN hξ x = untiltNorm V ξ x := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltSupNormOnBall.untiltNorm_prod_coord_pow_of_isLift {n : ℕ} {S : Type*} [CommRing S] (hN : UntiltNormIsValuation V) {ξ : WittVector p O}
    (hξ : IsDistinguished V ξ)
    {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {j : S →+* WittVector p O} {τ₀ : Fin n → O}
    (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ₀) (γ : Fin n → ℕ)
    (hγ : ∀ i ∉ C.xs, γ i = 0) : untiltNorm V ξ (j (∏ i, C.coord i ^ γ i)) = ∏ i, V.v (τ₀ i) ^ γ i := by
  rw [← untiltNormMonoidHom_apply V hN hξ, map_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, map_pow]
  by_cases hi : i ∈ C.xs
  · obtain ⟨w, hw, he⟩ := hj.1 i hi
    rw [he, map_mul, untiltNormMonoidHom_apply, untiltNormMonoidHom_apply, (hN ξ hξ).1, (hN ξ hξ).2.2.2.2.2.2.2.2.2.1 w hw, mul_one]
  · rw [hγ i hi, pow_zero, pow_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltSupNormOnBall.untiltNorm_prod_coord_pow_exponent_of_isLift {n : ℕ} {S : Type*} [CommRing S] (hN : UntiltNormIsValuation V) {ξ : WittVector p O}
    (hξ : IsDistinguished V ξ)
    {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {j : S →+* WittVector p O} {τ₀ : Fin n → O}
    (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ₀) :
    untiltNorm V ξ (j (∏ i, C.coord i ^ C.α i)) = V.v (∏ i, τ₀ i ^ C.α i) := by
  rw [untiltNorm_prod_coord_pow_of_isLift V hN hξ hj C.α C.α_zero, map_prod]
  simp [map_pow]

section
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
  {m : ℕ} {t : Fin m → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltSupNormOnBall.seminorm_eq_untiltNorm_of_isChartLift (hC : UntiltFieldIsValued V) {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart (p := p) Λ K kb Kb} {Q : UntiltPoint V Λ K t}
    {j : D.S →+* WittVector p O}
    (hQ : D.IsChartLift V Q j) (x : D.R) (s : D.S) (hs : Ideal.Quotient.mk _ s = D.ι x) :
    Q.seminorm (x : K) = untiltNorm V (j (D.C.definingEquation p)) (j s) := by
  obtain ⟨hR, -, -, hspan, hη⟩ := hQ
  unfold UntiltPoint.seminorm
  rw [dif_pos (hR x), hη x s hs, (hC Q.ξ Q.dist).2.2.2.2.2.1, (hC Q.ξ Q.dist).1, untiltNorm_congr_span V hspan.symm]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltSupNormOnBall.sub_mem_span_definingEquation_of_isChartLift (hN : UntiltNormIsValuation V) (hC : UntiltFieldIsValued V) {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart (p := p) Λ K kb Kb}
    {Q : UntiltPoint V Λ K t}
    {j₁ j₂ : D.S →+* WittVector p O} (h₁ : D.IsChartLift V Q j₁) (h₂ : D.IsChartLift V Q j₂) (s : D.S) :
    j₂ s - j₁ s ∈ Ideal.span {j₁ (D.C.definingEquation p)} := by
  have hv₁ := seminorm_eq_untiltNorm_of_isChartLift V hC h₁ D.πR _ D.hπ.symm
  have hv₂ := seminorm_eq_untiltNorm_of_isChartLift V hC h₂ D.πR _ D.hπ.symm
  obtain ⟨hR₁, ⟨τ₁, hl₁⟩, hd₁, hsp₁, hη₁⟩ := h₁
  obtain ⟨hR₂, ⟨τ₂, hl₂⟩, hd₂, hsp₂, hη₂⟩ := h₂
  have hsp : Ideal.span {j₂ (D.C.definingEquation p)} = Ideal.span {j₁ (D.C.definingEquation p)} := hsp₂.trans hsp₁.symm
  have hπ : untiltNorm V (j₂ (D.C.definingEquation p)) (j₂ (∏ i, D.C.coord i ^ D.C.α i)) =
      untiltNorm V (j₁ (D.C.definingEquation p)) (j₁ (∏ i, D.C.coord i ^ D.C.α i)) := by
    rw [hv₂] at hv₁; exact_mod_cast hv₁
  have hπ1 : untiltNorm V (j₁ (D.C.definingEquation p)) (j₁ (∏ i, D.C.coord i ^ D.C.α i)) < 1 := by
    rw [untiltNorm_prod_coord_pow_exponent_of_isLift V hN hd₁ hl₁]; exact hl₁.2.2
  have hF2 : j₂ (D.C.definingEquation p) ∈ Ideal.span {j₁ (D.C.definingEquation p)} := hsp ▸ Ideal.mem_span_singleton_self _
  have key : ∀ m : ℕ, untiltNorm V (j₁ (D.C.definingEquation p)) (j₂ s - j₁ s) ≤
      untiltNorm V (j₁ (D.C.definingEquation p)) (j₁ (∏ i, D.C.coord i ^ D.C.α i)) ^ m := by
    intro m
    obtain ⟨x, y, hxy⟩ := (D.modπ m).1 s
    obtain ⟨sx, hsx⟩ := Ideal.Quotient.mk_surjective (D.ι x)
    have hmem : s - sx - (∏ i, D.C.coord i ^ D.C.α i) ^ m * y ∈ Ideal.span {D.C.definingEquation p} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sub, hsx, hxy]; exact sub_self _
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 hmem
    have hs : s = sx + (∏ i, D.C.coord i ^ D.C.α i) ^ m * y + w * D.C.definingEquation p := by rw [hw]; ring
    have hcx : j₂ sx - j₁ sx ∈ Ideal.span {j₁ (D.C.definingEquation p)} := by
      have e := (hη₂ x sx hsx).symm.trans (hη₁ x sx hsx)
      have e2 := IsFractionRing.injective _ _ e
      rw [hsp₁]
      exact Ideal.Quotient.eq.1 e2
    set z := (∏ i, D.C.coord i ^ D.C.α i) ^ m * y
    have hcong : (j₂ s - j₁ s) - (j₂ z - j₁ z) ∈ Ideal.span {j₁ (D.C.definingEquation p)} := by
      have e : (j₂ s - j₁ s) - (j₂ z - j₁ z) =
          (j₂ sx - j₁ sx) + (j₂ w * j₂ (D.C.definingEquation p) - j₁ w * j₁ (D.C.definingEquation p)) := by
        rw [hs]; simp only [map_add, map_mul]; ring
      rw [e]
      refine Ideal.add_mem _ hcx (Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hF2)
        (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))
    rw [(hN _ hd₁).2.2.2.2.2.2.1 _ _ hcong]
    refine (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.untiltNorm_sub_le_max V hN hd₁ _ _).trans (max_le ?_ ?_)
    · rw [untiltNorm_congr_span V hsp.symm, ← untiltNormMonoidHom_apply V hN hd₂, map_mul, map_mul, map_pow, map_pow, untiltNormMonoidHom_apply,
        untiltNormMonoidHom_apply, hπ]
      exact mul_le_of_le_one_right' ((hN _ hd₂).2.2.2.2.2.1 _)
    · rw [← untiltNormMonoidHom_apply V hN hd₁, map_mul, map_mul, map_pow, map_pow, untiltNormMonoidHom_apply, untiltNormMonoidHom_apply]
      exact mul_le_of_le_one_right' ((hN _ hd₁).2.2.2.2.2.1 _)
  exact ((hN _ hd₁).2.2.2.2.1 _).1 (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupNormOnBall.eq_zero_of_forall_le_pow _ _ hπ1 key)

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltSupNormOnBall
