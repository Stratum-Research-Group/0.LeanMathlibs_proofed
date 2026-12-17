import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.EvalZeroOfMemSpan
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.UntiltPointSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.PointOfRingHom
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

namespace LaurentPresentationAt
variable {P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t₀} {l : ℕ} (D : LaurentPresentationAt K P l)

set_option maxHeartbeats 800000 in
theorem exists_mem_pointAndOpenMoves_correspondsToBallPoint (hac : MonicPolynomialsHaveRoots V) (hC : UntiltFieldIsValued V)
    (hPtF : ValuativePointProperties k) (h1 : ∀ x ∈ D.A, P.seminorm x ≤ 1)
    (θ : D.A →+* MvPowerSeries (Fin l) (UntiltRing V P.ξ))
    (hθ : ∀ a, mapUntiltField P l (θ a) = D.laurentToPowerSeries (D.pre a)) {𝔭 : Ideal D.A} (h𝔭 : 𝔭.IsPrime)
    (θL : localizationAt D.A 𝔭 →+* MvPowerSeries (Fin l) (UntiltRing V P.ξ))
    (hθL : ∀ (r : localizationAt D.A 𝔭) (a b : D.A), b ∉ 𝔭 → (r : K') = a / b → θL r * θ b = θ a)
    {a₀ : O} {u : (WittVector p O)ˣ} (hξ : P.ξ = WittVector.teichmuller p a₀ + (p : WittVector p O) * u)
    (hu : ∀ b : D.A, b ∉ 𝔭 → untiltFieldNorm V P.ξ (P.η ⟨b, D.subalgebra_le_supportRing b.2⟩) = 1)
    {F₀ : EquivariantBoundaryVariety k K 0} (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K') (hvX : D.v = X'.v)
    (hP : P ∈ untiltTube X'.F X'.F.X) (hcen : IsCenter P (localizationAt D.A 𝔭)) (hR₁X : localizationAt D.A 𝔭 ∈ X'.F.X)
    (hAX : spec D.A ⊆ X'.F.X) (S : Set K') (hSA : S ⊆ D.A) (hS0 : ∀ s ∈ S, ∃ β : K, algebraMap K K' β = s)
    (hπS : ∀ R' ∈ spec D.A, X'.F.π R' = spanIn R' S)
    (hdeg : ∀ i, D.v i ∈ X'.F.G.pc (Pi.single i 1)) (hK : ∀ f : K, algebraMap K K' f ∈ X'.F.G.pc 0)
    (hinj : Function.Injective (laurentEval (comapBase (K := K) P.R) D.v D.hv))
    (hPR : P.R = localizationAt D.A (RingHom.ker (D.twistedEval 1))) (hvle : ∀ i, P.seminorm (X'.v i) ≤ 1)
    (ε : Fin l → O) (ψ : MvPowerSeries (Fin l) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (hψ : IsOpenUnitBallPoint V ε ψ) :
    ∃ Q ∈ pointAndOpenMoves none X' P, CorrespondsToBallPoint (localizationAt D.A 𝔭) ((quotientDistinguishedEquiv hξ).symm.toRingHom.comp θL) Q ψ := by
  haveI := (hC P.ξ P.dist).2.1
  have hSO := ChartDistanceProperties.sharpSurjectiveOfAlgClosed V hac
  set δ := Finset.univ.sup fun i => V.v (ε i)
  have hδ : δ < 1 := sup_v_lt_one ε hψ.1
  have hzδ : ∀ i, untiltFieldNorm V P.ξ ((1 + algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ)
      (Ideal.Quotient.mk _ (WittVector.teichmuller p (ε i)))) - 1) ≤ δ := by
    intro i
    rw [add_sub_cancel_left, untiltFieldNorm_teichmuller hC P.dist]
    exact Finset.le_sup (f := fun i => V.v (ε i)) (Finset.mem_univ i)
  have hz0 : ∀ i, (1 + algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ)
      (Ideal.Quotient.mk _ (WittVector.teichmuller p (ε i)))) ≠ 0 := by
    intro i h
    have := untiltFieldNorm_eq_one_of_sub_one_le hC P.dist hδ (hzδ i)
    rw [h, LaurentExpansion.untiltFieldNorm_zero hC P.dist] at this
    exact zero_ne_one this
  set γ : Fin l → (UntiltField V P.ξ)ˣ := fun i => Units.mk0 _ (hz0 i) with hγdef
  have hγδ : ∀ i, untiltFieldNorm V P.ξ ((γ i : UntiltField V P.ξ) - 1) ≤ δ := hzδ
  have hγ : ∀ i, algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk _ (ψ (MvPowerSeries.X i))) =
      (γ i : UntiltField V P.ξ) - 1 := by
    intro i
    rw [hψ.2 i]
    show _ = (1 + _) - 1
    ring
  have hev : ∀ b : D.A, b ∉ 𝔭 → D.twistedEval γ b ≠ 0 := by
    intro b hb h0
    have := untiltFieldNorm_le_one_and_lt_one_iff_of_sub_le hC P.dist hδ (D.untiltFieldNorm_twistedEval_sub_eval_le hC γ hδ hγδ h1 b) (hu b hb).le
    rw [h0, LaurentExpansion.untiltFieldNorm_zero hC P.dist, hu b hb] at this
    exact lt_irrefl _ (this.2.1 zero_lt_one)
  have hevn : ∀ b : D.A, b ∉ 𝔭 → untiltFieldNorm V P.ξ (D.twistedEval γ b) = 1 := by
    intro b hb
    have := untiltFieldNorm_le_one_and_lt_one_iff_of_sub_le hC P.dist hδ (D.untiltFieldNorm_twistedEval_sub_eval_le hC γ hδ hγδ h1 b) (hu b hb).le
    rw [hu b hb] at this
    exact le_antisymm this.1 (not_lt.1 fun h => lt_irrefl _ (this.2.1 h))
  set f := D.twistedEval γ with hfdef
  obtain ⟨η, hηval, hηker⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.PointOfEvaluation.exists_ringHom_localizationAt_ker_extends f
  have hkf : ∀ a, a ∈ RingHom.ker f ↔ D.twistedEval γ a = 0 := fun a => by rw [RingHom.mem_ker]
  have hηA : ∀ (a : D.A) (h : (a : K') ∈ localizationAt D.A (RingHom.ker f)), η ⟨a, h⟩ = D.twistedEval γ a := by
    intro a h
    have := hηval ⟨a, h⟩ a 1 (by rw [map_one]; exact one_ne_zero) (by simp)
    rw [this, map_one, div_one]
  have hk0 : ∀ c : k, η (algebraMap k (localizationAt D.A (RingHom.ker f)) c) =
      P.η (algebraMap k P.R c) := by
    intro c
    have h1 : (algebraMap k (localizationAt D.A (RingHom.ker f)) c) =
        ⟨((algebraMap k D.A c : D.A) : K'), le_localizationAt _ _ (algebraMap k D.A c).2⟩ := Subtype.ext rfl
    have h2 : (algebraMap k P.R c) = ⟨((algebraMap k D.A c : D.A) : K'), D.subalgebra_le_supportRing (algebraMap k D.A c).2⟩ :=
      Subtype.ext rfl
    rw [h1, hηA, D.twistedEval_algebraMap_eq_eval hinj γ (algebraMap k D.A c) (algebraMap k K c)
      (by rw [← IsScalarTower.algebraMap_apply]; rfl), h2]
  set Q : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t₀ := ⟨P.ξ, P.dist, localizationAt D.A (RingHom.ker f), η, hηker,
    fun i => by rw [hk0]; exact P.adm i, fun c => by rw [hk0]; exact P.bdd c⟩ with hQdef
  have hR : localizationAt D.A 𝔭 ≤ Q.R :=
    Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.localizationAt_le_localizationAt_of_le (fun a ha => by by_contra h; exact hev a h ((hkf a).1 ha))
  have hcorr := D.correspondsToBallPoint_localizationAt hC h1 θ hθ h𝔭 θL hθL hξ ψ γ hγ hev Q rfl (RingHom.id _) (fun _ => rfl) hR hηA
  have hQprime := RingHom.ker_isPrime f
  have hQX : Q.R ∈ X'.F.X := hAX ⟨_, hQprime, rfl⟩
  have hPspec : P.R ∈ spec D.A := ⟨_, RingHom.ker_isPrime (D.twistedEval 1), hPR⟩
  have hcenQ : IsCenter Q (localizationAt D.A 𝔭) := by
    refine ⟨hR, fun g hg => ?_⟩
    obtain ⟨a, b, hb, hgab⟩ := (mem_localizationAt h𝔭).1 hg
    have hbP : P.η ⟨b, D.subalgebra_le_supportRing b.2⟩ ≠ 0 := by
      intro h; have := hu b hb; rw [h, LaurentExpansion.untiltFieldNorm_zero hC P.dist] at this; exact zero_ne_one this
    have hb0 : (b : K') ≠ 0 := fun h0 => hbP (by
      have : (⟨b, D.subalgebra_le_supportRing b.2⟩ : P.R) = 0 := Subtype.ext h0
      rw [this, map_zero])
    have hQrel : η ⟨g, hR hg⟩ * η ⟨b, hR (le_localizationAt _ _ b.2)⟩ = η ⟨a, hR (le_localizationAt _ _ a.2)⟩ := by
      rw [← map_mul]; congr 1; exact Subtype.ext (by show g * b = a; rw [hgab, div_mul_cancel₀ _ hb0])
    have hPrel : P.η ⟨g, hcen.1 hg⟩ * P.η ⟨b, D.subalgebra_le_supportRing b.2⟩ = P.η ⟨a, D.subalgebra_le_supportRing a.2⟩ := by
      rw [← map_mul]; congr 1; exact Subtype.ext (by show g * b = a; rw [hgab, div_mul_cancel₀ _ hb0])
    rw [hηA, hηA] at hQrel
    have hQn : untiltFieldNorm V P.ξ (η ⟨g, hR hg⟩) = untiltFieldNorm V P.ξ (D.twistedEval γ a) := by
      have := congrArg (untiltFieldNorm V P.ξ) hQrel
      rwa [LaurentExpansion.untiltFieldNorm_mul hC P.dist, hevn b hb, mul_one] at this
    have hPn : untiltFieldNorm V P.ξ (P.η ⟨g, hcen.1 hg⟩) = untiltFieldNorm V P.ξ (P.η ⟨a, D.subalgebra_le_supportRing a.2⟩) := by
      have := congrArg (untiltFieldNorm V P.ξ) hPrel
      rwa [LaurentExpansion.untiltFieldNorm_mul hC P.dist, hu b hb, mul_one] at this
    have hPa : untiltFieldNorm V P.ξ (P.η ⟨a, D.subalgebra_le_supportRing a.2⟩) ≤ 1 := by
      have := h1 _ a.2
      rw [seminorm_eq_untiltFieldNorm_eval P (D.subalgebra_le_supportRing a.2)] at this
      exact_mod_cast this
    have hna := untiltFieldNorm_le_one_and_lt_one_iff_of_sub_le hC P.dist hδ (D.untiltFieldNorm_twistedEval_sub_eval_le hC γ hδ hγδ h1 a) hPa
    have hc := hcen.2 g hg
    rw [seminorm_eq_untiltFieldNorm_eval P (hcen.1 hg), hPn] at hc
    rw [seminorm_eq_untiltFieldNorm_eval Q (hR hg)]
    show ((untiltFieldNorm V P.ξ (η ⟨g, hR hg⟩) : ℝ) ≤ 1) ∧ ((untiltFieldNorm V P.ξ (η ⟨g, hR hg⟩) : ℝ) < 1 ↔ _)
    rw [hQn, ← hc.2]
    refine ⟨by exact_mod_cast hna.1, ?_⟩
    exact_mod_cast hna.2
  have hπQ : (1 : K') ∈ X'.F.π Q.R := by
    have h1P : (1 : K') ∈ X'.F.π P.R := hP.2.1
    rw [hπS _ hPspec] at h1P
    have hex : ∃ s ∈ S, ∃ h : s ∈ P.R, P.η ⟨s, h⟩ ≠ 0 := by
      by_contra hall
      push_neg at hall
      obtain ⟨h1m, h10⟩ := exists_eval_eq_zero_of_mem_spanIn (le_refl P.R) (fun s hs => D.subalgebra_le_supportRing (hSA hs)) (fun s h hs => hall s hs h) h1P
      rw [show (⟨1, h1m⟩ : P.R) = 1 from rfl, map_one] at h10
      exact one_ne_zero h10
    obtain ⟨s, hs, hsP, hs0⟩ := hex
    obtain ⟨β, hβ⟩ := hS0 s hs
    have hsA : s ∈ D.A := hSA hs
    have hsQ : s ∈ Q.R := hR (le_localizationAt _ _ hsA)
    have hηs : η ⟨s, hsQ⟩ ≠ 0 := by
      rw [hηA ⟨s, hsA⟩ hsQ, D.twistedEval_algebraMap_eq_eval hinj γ ⟨s, hsA⟩ β hβ]; exact hs0
    have hU := isUnitIn_of_eval_ne_zero (Q := Q) hsQ hηs
    rw [hπS _ ⟨_, hQprime, rfl⟩]
    have e1 : (1 : K') = (⟨s⁻¹, hU.2.2⟩ : Q.R) • s := by
      show 1 = s⁻¹ * s; rw [inv_mul_cancel₀ hU.2.1]
    rw [e1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hs)
  have hSval : ∀ s ∈ S, ∀ hQ' : s ∈ Q.R, Q.seminorm s = P.seminorm s := by
    intro s hs hQ'
    obtain ⟨β, hβ⟩ := hS0 s hs
    rw [seminorm_eq_untiltFieldNorm_eval Q hQ', seminorm_eq_untiltFieldNorm_eval P (D.subalgebra_le_supportRing (hSA hs))]
    show ((untiltFieldNorm V P.ξ (η ⟨s, hQ'⟩)) : ℝ) = _
    rw [hηA ⟨s, hSA hs⟩ hQ', D.twistedEval_algebraMap_eq_eval hinj γ ⟨s, hSA hs⟩ β hβ]
  have huin : untiltIdealNorm X'.F.X X'.F.π Q < 1 := by
    obtain ⟨wQ, hwQ⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm k t₀ K' p O V hC Q
    obtain ⟨wP, hwP⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm k t₀ K' p O V hC P
    have hcQ : wQ.IsCentredAt (localizationAt D.A 𝔭) := (GaussPoint.isCenter_iff_isCenteredAt hwQ).1 hcenQ
    have hcP : wP.IsCentredAt (localizationAt D.A 𝔭) := (GaussPoint.isCenter_iff_isCenteredAt hwP).1 hcen
    have hnn : 0 ≤ untiltIdealNorm X'.F.X X'.F.π P := by
      rw [GaussPoint.untiltIdealNorm_eq_idealNorm hwP]
      exact Real.sSup_nonneg (fun t ⟨_, _, _, g, _, ht⟩ => ht ▸ wP.nonneg g)
    have hPle : ∀ s ∈ S, wQ.v s ≤ untiltIdealNorm X'.F.X X'.F.π P := by
      intro s hs
      have hsQ : s ∈ Q.R := hR (le_localizationAt _ _ (hSA hs))
      rw [hwQ.2, hSval s hs hsQ, GaussPoint.untiltIdealNorm_eq_idealNorm hwP, ← hwP.2]
      exact Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.toFun_le_idealNorm X'.F hR₁X hcP (by rw [hπS _ ⟨𝔭, h𝔭, rfl⟩]; exact Submodule.subset_span hs)
    have hle : untiltIdealNorm X'.F.X X'.F.π Q ≤ untiltIdealNorm X'.F.X X'.F.π P := by
      rw [GaussPoint.untiltIdealNorm_eq_idealNorm hwQ]
      refine Real.sSup_le ?_ hnn
      rintro t ⟨R, hRX, hcR, g, hg, rfl⟩
      have hRe : R = localizationAt D.A 𝔭 := hPtF.cen_uniq X'.F.var hRX hR₁X hcR hcQ
      subst hRe
      rw [hπS _ ⟨𝔭, h𝔭, rfl⟩] at hg
      exact (mem_and_le_of_mem_spanIn hcQ (fun s hs => le_localizationAt _ _ (hSA hs)) hnn hPle hg).2
    exact lt_of_le_of_lt hle hP.2.2.2
  have hKpart : ∀ f' : K, (algebraMap K K' f' ∈ P.R ↔ algebraMap K K' f' ∈ Q.R) ∧
      ∀ hP' hQ', SameValueAt P Q (algebraMap K K' f') hP' hQ' := by
    intro f'
    have ht := D.mem_support_iff_mem_localizationAt_and_eval_eq hC X'.F.G hdeg hK hinj hPR γ (RingHom.ker f) hkf η hηA f' 0 (algebraMap K K' f')
      (by rw [laurentMonomial_zero, mul_one])
    refine ⟨ht.1, fun hP' hQ' => sameValueAt_of_eval_eq hC P Q rfl _ hP' hQ' ?_⟩
    show η ⟨_, hQ'⟩ = P.η ⟨_, hP'⟩
    refine (ht.2 hP' hQ').trans ?_
    simp
  have htilt : ∀ i, ∃ vb c : O, IsTiltAt P (X'.v i) vb ∧ IsTiltAt Q (X'.v i) (vb * c) ∧
      (if true then V.v (c - 1) < 1 else V.v c = 1) := by
    intro i
    have hvP : X'.v i ∈ P.R := by rw [← hvX]; exact D.hvR i
    obtain ⟨vb, hvb⟩ := OpenMoveReflexivity.exists_isTiltAt hC hSO hvP (hvle i)
    obtain ⟨c, hc⟩ := hSO P.ξ P.dist (1 + WittVector.teichmuller p (ε i))
    have hcv : V.v (c - 1) < 1 := by
      have h := v_constantCoeff_lt_one_of_mem_span P.dist hc
      have e' : WittVector.constantCoeff (p := p) (R := O)
          ((1 + WittVector.teichmuller p (ε i)) - WittVector.teichmuller p c) = 1 + ε i - c := by
        rw [RingHom.map_sub, RingHom.map_add, RingHom.map_one, constantCoeff_teichmuller, constantCoeff_teichmuller]
      rw [e'] at h
      have e2 : c - 1 = ε i - (1 + ε i - c) := by ring
      rw [e2]
      exact lt_of_le_of_lt (V.v.map_sub _ _) (max_lt (hψ.1 i) h)
    have hγc : (γ i : UntiltField V P.ξ) =
        algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk _ (WittVector.teichmuller p c)) := by
      show 1 + _ = _
      rw [← map_one (algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ)), ← map_add, ← map_one (Ideal.Quotient.mk (Ideal.span {P.ξ})),
        ← map_add]
      congr 1
      exact Ideal.Quotient.eq.2 hc
    have ht := D.mem_support_iff_mem_localizationAt_and_eval_eq hC X'.F.G hdeg hK hinj hPR γ (RingHom.ker f) hkf η hηA 1 (Finsupp.single i 1) (X'.v i)
      (by rw [map_one, one_mul, laurentMonomial_single, hvX])
    have hvQ : X'.v i ∈ Q.R := ht.1.1 hvP
    refine ⟨vb, c, hvb, ⟨hvQ, ?_⟩, by simpa using hcv⟩
    show η ⟨_, hvQ⟩ = _
    obtain ⟨h', e'⟩ := hvb
    refine (ht.2 hvP hvQ).trans ?_
    rw [prod_zpow_single, hγc, show P.η ⟨X'.v i, hvP⟩ = P.η ⟨X'.v i, h'⟩ from rfl, e']
    simp only [map_mul]
    rfl
  exact ⟨Q, Or.inr ⟨hP, ⟨hQX, hπQ, ⟨_, hR₁X, hcenQ⟩, huin⟩, ⟨rfl, hKpart⟩, htilt⟩, hcorr⟩
end LaurentPresentationAt
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.DistinguishedQuotient
