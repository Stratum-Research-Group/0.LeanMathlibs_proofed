import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.TeichmullerConstantCoeff
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltBallProperties
open scoped BigOperators
open NNReal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.DistinguishedQuotient
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] [FaithfulSMul k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t₀ : Fin m → k}

theorem isUnitIn_of_eval_ne_zero {Q : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t₀} {x : K'} (h : x ∈ Q.R) (h0 : Q.η ⟨x, h⟩ ≠ 0) : IsUnitIn Q.R x :=
  not_not.1 (mt (Q.ker ⟨x, h⟩).2 h0)

namespace LaurentPresentationAt
variable {P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t₀} {l : ℕ} (D : LaurentPresentationAt K P l)

theorem exists_isOpenUnitBallPoint_correspondsToBallPoint_of_isMove (hac : MonicPolynomialsHaveRoots V) (hC : UntiltFieldIsValued V) (h1 : ∀ x ∈ D.A, P.seminorm x ≤ 1)
    (θ : D.A →+* MvPowerSeries (Fin l) (UntiltRing V P.ξ))
    (hθ : ∀ a, mapUntiltField P l (θ a) = D.laurentToPowerSeries (D.pre a)) {𝔭 : Ideal D.A} (h𝔭 : 𝔭.IsPrime)
    (θL : localizationAt D.A 𝔭 →+* MvPowerSeries (Fin l) (UntiltRing V P.ξ))
    (hθL : ∀ (r : localizationAt D.A 𝔭) (a b : D.A), b ∉ 𝔭 → (r : K') = a / b → θL r * θ b = θ a)
    {a₀ : O} {u : (WittVector p O)ˣ} (hξ : P.ξ = WittVector.teichmuller p a₀ + (p : WittVector p O) * u)
    (hu : ∀ b : D.A, b ∉ 𝔭 → untiltFieldNorm V P.ξ (P.η ⟨b, D.subalgebra_le_supportRing b.2⟩) = 1)
    {F₀ : EquivariantBoundaryVariety k K 0} (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K') (hvX : D.v = X'.v) (Q : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t₀) (hQ : IsMove none X' P Q true) :
    ∃ ε ψ, IsOpenUnitBallPoint V ε ψ ∧ CorrespondsToBallPoint (localizationAt D.A 𝔭) ((quotientDistinguishedEquiv hξ).symm.toRingHom.comp θL) Q ψ := by
  haveI := (hC P.ξ P.dist).2.1
  haveI := (hC Q.ξ Q.dist).2.1
  obtain ⟨-, -, ⟨hspan, hK⟩, htilt⟩ := hQ
  choose vb c hvbP hvbQ hc using htilt
  simp only [if_true] at hc
  have hSO := ChartDistanceProperties.sharpSurjectiveOfAlgClosed V hac
  choose ε hε using fun i => hSO P.ξ P.dist (WittVector.teichmuller p (c i) - 1)
  have hεv : ∀ i, V.v (ε i) < 1 := by
    intro i
    have h := v_sub_one_sub_lt_one_of_teichmuller_mem_span P.dist (hε i)
    have e : ε i = (c i - 1) - (c i - 1 - ε i) := by ring
    rw [e]
    exact lt_of_le_of_lt (V.v.map_sub _ _) (max_lt (hc i) h)
  obtain ⟨ψ, hψ⟩ := ChartDistanceProperties.existsBallPoint V l ε hεv
  have hcv : ∀ i, V.v (c i) ≠ 0 := fun i => by rw [v_eq_one_of_v_sub_one_lt_one (hc i)]; exact one_ne_zero
  set γ : Fin l → (UntiltField V P.ξ)ˣ := fun i => Units.mk0 _ (algebraMap_mk_teichmuller_ne_zero hC P.dist (hcv i)) with hγdef
  have hγ : ∀ i, algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk _ (ψ (MvPowerSeries.X i))) =
      (γ i : UntiltField V P.ξ) - 1 := by
    intro i
    rw [hψ.2 i]
    show _ = algebraMap _ _ (Ideal.Quotient.mk _ (WittVector.teichmuller p (c i))) - 1
    rw [← map_one (algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ)), ← map_sub, ← map_one (Ideal.Quotient.mk (Ideal.span {P.ξ})),
      ← map_sub]
    congr 1
    refine Ideal.Quotient.eq.2 ?_
    have := (Ideal.neg_mem_iff _).2 (hε i)
    rwa [neg_sub] at this
  set δ := Finset.univ.sup fun i => V.v (ε i)
  have hδ : δ < 1 := sup_v_lt_one ε hεv
  have hγδ : ∀ i, untiltFieldNorm V P.ξ ((γ i : UntiltField V P.ξ) - 1) ≤ δ := by
    intro i
    rw [← hγ i, hψ.2 i, untiltFieldNorm_teichmuller hC P.dist]
    exact Finset.le_sup (f := fun i => V.v (ε i)) (Finset.mem_univ i)
  have hev : ∀ b : D.A, b ∉ 𝔭 → D.twistedEval γ b ≠ 0 := by
    intro b hb h0
    have := untiltFieldNorm_le_one_and_lt_one_iff_of_sub_le hC P.dist hδ (D.untiltFieldNorm_twistedEval_sub_eval_le hC γ hδ hγδ h1 b) (hu b hb).le
    rw [h0, LaurentExpansion.untiltFieldNorm_zero hC P.dist, hu b hb] at this
    exact lt_irrefl _ (this.2.1 zero_lt_one)
  set T : UntiltField V P.ξ ≃+* UntiltField V Q.ξ := IsFractionRing.ringEquivOfRingEquiv (Ideal.quotEquivOfEq hspan)
  have hT : ∀ x, T (algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk (Ideal.span {P.ξ}) x)) =
      algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (Ideal.Quotient.mk (Ideal.span {Q.ξ}) x) := by
    intro x
    rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    rfl
  have hQv : ∀ i (hP : D.v i ∈ P.R) (hQ : D.v i ∈ Q.R), Q.η ⟨D.v i, hQ⟩ = T (P.η ⟨D.v i, hP⟩ * γ i) := by
    intro i hP hQ
    obtain ⟨hP', eP⟩ := hvbP i
    obtain ⟨hQ', eQ'⟩ := hvbQ i
    have e1 : Q.η ⟨D.v i, hQ⟩ = Q.η ⟨X'.v i, hQ'⟩ := by congr 1; exact Subtype.ext (congrFun hvX i)
    have e2 : P.η ⟨D.v i, hP⟩ = P.η ⟨X'.v i, hP'⟩ := by congr 1; exact Subtype.ext (congrFun hvX i)
    have key : WittVector.teichmuller p (vb i * c i) =
        WittVector.teichmuller p (vb i) * WittVector.teichmuller p (c i) := map_mul _ _ _
    rw [e1, e2, eQ', eP, key]
    show _ = T (algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk _ (WittVector.teichmuller p (vb i))) *
      algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk _ (WittVector.teichmuller p (c i))))
    rw [← map_mul (algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ)), ← map_mul (Ideal.Quotient.mk (Ideal.span {P.ξ})), hT]
  have hQβ : ∀ (β : comapBase (K := K) P.R) (hP : algebraMap K K' (β : K) ∈ P.R) (hQ : algebraMap K K' (β : K) ∈ Q.R),
      Q.η ⟨_, hQ⟩ = T (P.η ⟨_, hP⟩) := by
    intro β hP hQ
    obtain ⟨x, y, -, hyQ, e1, e2⟩ := (hK β).2 hP hQ
    have hy : algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (Ideal.Quotient.mk _ y) ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]; exact hyQ
    have e3 := congrArg T e1
    rw [map_mul, hT, hT, ← e2] at e3
    exact (mul_left_cancel₀ hy e3).symm
  have hBQ : ∀ β : comapBase (K := K) P.R, algebraMap K K' (β : K) ∈ Q.R := fun β => ((hK β).1).1 (mem_comapBase.1 β.2)
  have hvRQ : ∀ i, D.v i ∈ Q.R := fun i => by rw [hvX]; exact (hvbQ i).1
  have hviRQ : ∀ i, (D.v i)⁻¹ ∈ Q.R := by
    intro i
    refine (isUnitIn_of_eval_ne_zero (hvRQ i) ?_).2.2
    rw [hQv i (D.hvR i) (hvRQ i)]
    exact (map_ne_zero T).2 (mul_ne_zero ((P.ker _).not.2 (not_not.2 ⟨D.hvR i, D.hv i, D.hviR i⟩)) (γ i).ne_zero)
  have hQA : ∀ (a : D.A) (h : (a : K') ∈ Q.R), Q.η ⟨a, h⟩ = T (D.twistedEval γ a) := by
    intro a h
    have e1 : (⟨a, h⟩ : Q.R) = laurentEvalSubalgebra _ D.hv Q.R hBQ hvRQ hviRQ (D.pre a) :=
      Subtype.ext (by rw [coe_laurentEvalSubalgebra, D.hpre])
    have e2 : Q.η.comp (baseToSubalgebraHom _ Q.R hBQ) = T.toRingHom.comp D.evalAtPoint :=
      RingHom.ext fun β => hQβ β (D.algebraMap_comapBase_mem_support β) (hBQ β)
    have e3 : (fun i => Units.map Q.η.toMonoidHom (varUnit D.hv Q.R hvRQ hviRQ i)) =
        fun i => Units.map T.toRingHom.toMonoidHom ((D.varAtPoint * γ) i) :=
      funext fun i => Units.ext (hQv i (D.hvR i) (hvRQ i))
    rw [e1]
    show Q.η _ = T.toRingHom _
    rw [map_laurentEvalSubalgebra, twistedEval, RingHom.comp_apply, ← RingHom.comp_apply T.toRingHom, comp_laurentLift, e2, e3]
  have hAQ : ∀ a : D.A, (a : K') ∈ Q.R := fun a => by
    have := (laurentEvalSubalgebra _ D.hv Q.R hBQ hvRQ hviRQ (D.pre a)).2
    rwa [coe_laurentEvalSubalgebra, D.hpre] at this
  have hR : localizationAt D.A 𝔭 ≤ Q.R := by
    refine Algebra.adjoin_le fun x hx => ?_
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact hAQ ⟨x, hx⟩
    · refine (isUnitIn_of_eval_ne_zero (hAQ b) ?_).2.2
      rw [hQA]; exact (map_ne_zero T).2 (hev b hb)
  exact ⟨ε, ψ, hψ, D.correspondsToBallPoint_localizationAt hC h1 θ hθ h𝔭 θL hθL hξ ψ γ hγ hev Q hspan T.toRingHom hT hR hQA⟩
end LaurentPresentationAt
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.DistinguishedQuotient
