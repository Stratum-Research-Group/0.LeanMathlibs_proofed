import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.OpenUnitBallPointOfMove
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BaseModel
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.PrincipalSubmodules
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.HomogeneousTermsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LaurentEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LaurentLift
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LaurentMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LaurentPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LaurentPresentationSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.SameValueTransfer
open scoped BigOperators
open NNReal
section
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] [FaithfulSMul k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.sameValueAt_of_eval_eq (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) (P Q : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K') (hξ : Q.ξ = P.ξ) (x : K') (hP : x ∈ P.R) (hQ : x ∈ Q.R)
    (h : Q.η ⟨x, hQ⟩ = hξ ▸ P.η ⟨x, hP⟩) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SameValueAt P Q x hP hQ := by
  obtain ⟨ξQ, dQ, RQ, ηQ, kQ⟩ := Q
  simp only at hξ
  subst hξ
  haveI := (hC P.ξ P.dist).2.1
  obtain ⟨⟨o1, o2⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ)) (P.η ⟨x, hP⟩)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective o1
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (o2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ)
  have hb0 : Ideal.Quotient.mk (Ideal.span {P.ξ}) b ≠ 0 := by
    rw [hb]; exact nonZeroDivisors.ne_zero o2.2
  refine ⟨a, b, hb0, hb0, ?_, ?_⟩
  · rw [hb, mul_comm]; exact hz
  · simp only at h ⊢
    rw [h, hb, mul_comm]; exact hz

section
variable {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K'} {l : ℕ} (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation K P l)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.twistedEval_algebraMap_eq_eval (hinj : Function.Injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.laurentEval (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K) P.R) D.v D.hv)) (γ : Fin l → (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ)ˣ)
    (a : D.A) (β : K) (hβ : algebraMap K K' β = a) : D.twistedEval γ a = P.η ⟨a, D.subalgebra_le_support a.2⟩ := by
  have hβR : β ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K) P.R := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.mem_comapBase.2 (by rw [hβ]; exact D.subalgebra_le_support a.2)
  have hpre : D.pre a = AddMonoidAlgebra.single 0 ⟨β, hβR⟩ :=
    hinj (by rw [D.hpre, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.laurentEval_single, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.laurentMonomial_zero, mul_one]; exact hβ.symm)
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.twistedEval_one, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.twistedEval, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.twistedEval, RingHom.comp_apply, RingHom.comp_apply, hpre, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.laurentLift_mul_single, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.laurentLift_mul_single]
  simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.mem_support_iff_mem_localizationAt_and_eval_eq (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusGrading k K' l) (hdeg : ∀ i, D.v i ∈ G.pc (Pi.single i 1))
    (hK : ∀ f : K, algebraMap K K' f ∈ G.pc 0) (hinj : Function.Injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.laurentEval (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K) P.R) D.v D.hv))
    (hPR : P.R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt D.A (RingHom.ker (D.twistedEval 1))) (γ : Fin l → (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ)ˣ) (𝔮 : Ideal D.A)
    (h𝔮 : ∀ a, a ∈ 𝔮 ↔ D.twistedEval γ a = 0) (η : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt D.A 𝔮 →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ)
    (hηA : ∀ (a : D.A) (h : (a : K') ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt D.A 𝔮), η ⟨a, h⟩ = D.twistedEval γ a)
    (f : K) (e : Fin l →₀ ℤ) (x : K') (hx : x = algebraMap K K' f * _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.laurentMonomial D.v e) :
    (x ∈ P.R ↔ x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt D.A 𝔮) ∧ ∀ (hP : x ∈ P.R) (hQ : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt D.A 𝔮),
      η ⟨x, hQ⟩ = P.η ⟨x, hP⟩ * ((∏ i, γ i ^ e i : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ)ˣ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ) := by
  haveI := (hC P.ξ P.dist).2.1
  have h𝔮' : 𝔮 = RingHom.ker (D.twistedEval γ) := Ideal.ext fun a => (h𝔮 a).trans RingHom.mem_ker.symm
  subst h𝔮'
  have hp1 := RingHom.ker_isPrime (D.twistedEval 1)
  have hpγ := RingHom.ker_isPrime (D.twistedEval γ)
  have hprod : ∀ d : Fin l →₀ ℤ, ((∏ i, γ i ^ (e + d) i : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ)ˣ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ) =
      ((∏ i, γ i ^ e i : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ)ˣ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ) * ((∏ i, γ i ^ d i : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ)ˣ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ) := by
    intro d
    rw [← Units.val_mul, ← Finset.prod_mul_distrib]
    congr 2; funext i; rw [Finsupp.add_apply, zpow_add]
  have hone : ∀ d : Fin l →₀ ℤ, ((∏ i, (1 : Fin l → (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ)ˣ) i ^ d i : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ)ˣ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ) = 1 := by
    intro d; simp
  refine ⟨⟨fun hxP => ?_, fun hxQ => ?_⟩, fun hxP hxQ => ?_⟩
  · rw [hPR] at hxP
    obtain ⟨a', b', d, hab, hb0, hevb, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.exists_twistedEval_homogeneous_of_mem_localizationAt D hC G hdeg hK hinj f e hx 1 γ hxP
    have hb : b' ∉ RingHom.ker (D.twistedEval γ) := fun h => by
      rw [RingHom.mem_ker, hevb] at h
      exact mul_ne_zero hb0 (Units.ne_zero _) h
    have hb0' : (b' : K') ≠ 0 := fun h0 => hb (by
      have : b' = 0 := Subtype.ext h0
      rw [this]; exact Ideal.zero_mem _)
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.mem_localizationAt hpγ).2 ⟨a', b', hb, by rw [← hab, mul_div_cancel_right₀ _ hb0']⟩
  · obtain ⟨a', b', d, hab, hb0, hevb, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.exists_twistedEval_homogeneous_of_mem_localizationAt D hC G hdeg hK hinj f e hx γ 1 hxQ
    have hb : b' ∉ RingHom.ker (D.twistedEval 1) := fun h => by
      rw [RingHom.mem_ker, hevb, hone, mul_one] at h
      exact hb0 h
    have hb0' : (b' : K') ≠ 0 := fun h0 => hb (by
      have : b' = 0 := Subtype.ext h0
      rw [this]; exact Ideal.zero_mem _)
    rw [hPR]
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.mem_localizationAt hp1).2 ⟨a', b', hb, by rw [← hab, mul_div_cancel_right₀ _ hb0']⟩
  · obtain ⟨a', b', d, hab, hb0, hevb, heva⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.exists_twistedEval_homogeneous_of_mem_localizationAt D hC G hdeg hK hinj f e hx γ γ hxQ
    have hbQ : (b' : K') ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt D.A (RingHom.ker (D.twistedEval γ)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt _ _ b'.2
    have haQ : (a' : K') ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt D.A (RingHom.ker (D.twistedEval γ)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt _ _ a'.2
    have h1 : η ⟨x, hxQ⟩ * η ⟨b', hbQ⟩ = η ⟨a', haQ⟩ := by
      rw [← map_mul]; congr 1; exact Subtype.ext hab
    have h2 : P.η ⟨x, hxP⟩ * P.η ⟨b', D.subalgebra_le_support b'.2⟩ = P.η ⟨a', D.subalgebra_le_support a'.2⟩ := by
      rw [← map_mul]; congr 1; exact Subtype.ext hab
    rw [hηA, hηA, hevb, heva, hprod, ← h2] at h1
    have hne : P.η ⟨b', D.subalgebra_le_support b'.2⟩ * ((∏ i, γ i ^ d i : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ)ˣ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ) ≠ 0 :=
      mul_ne_zero hb0 (Units.ne_zero _)
    refine mul_right_cancel₀ hne ?_
    rw [h1]; ring
end
end

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.SameValueTransfer
