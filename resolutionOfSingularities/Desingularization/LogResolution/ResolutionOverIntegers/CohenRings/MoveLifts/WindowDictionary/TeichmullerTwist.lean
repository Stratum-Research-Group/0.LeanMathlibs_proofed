import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.OneUnitsAndTorusCharacters
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GradedChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.DistanceZero
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusTwistLocalization
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {j : ℕ}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusTwistLocalization.toUntiltField (Vp : PerfectCompleteValuation p O) (ξ : WittVector p O) : WittVector p O →+* UntiltField Vp ξ :=
  (algebraMap (UntiltRing Vp ξ) (UntiltField Vp ξ)).comp (Ideal.Quotient.mk _)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusTwistLocalization.teichmullerUnit (c₀ : Fin j → Oˣ) (k : Fin j) : (WittVector p O)ˣ :=
  Units.map (WittVector.teichmuller p : O →* WittVector p O) (c₀ k)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusTwistLocalization.teichmullerUnitImage (Vp : PerfectCompleteValuation p O) (ξ : WittVector p O) (c₀ : Fin j → Oˣ) (k : Fin j) : (UntiltField Vp ξ)ˣ :=
  Units.map (toUntiltField Vp ξ).toMonoidHom (teichmullerUnit c₀ k)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusTwistLocalization.toUntiltField_prod_teichmullerUnit_zpow (ξ : WittVector p O) (c₀ : Fin j → Oˣ) (u : Fin j → ℤ) :
    toUntiltField Vp ξ ((∏ k, teichmullerUnit c₀ k ^ u k : (WittVector p O)ˣ) : WittVector p O) = torusCharacter (teichmullerUnitImage Vp ξ c₀) u := by
  unfold torusCharacter teichmullerUnitImage
  have e : (∏ k, Units.map (toUntiltField Vp ξ).toMonoidHom (teichmullerUnit c₀ k) ^ u k) =
      Units.map (toUntiltField Vp ξ).toMonoidHom (∏ k, teichmullerUnit c₀ k ^ u k) := by
    rw [map_prod]; simp only [map_zpow]
  rw [e, Units.coe_map]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusTwistLocalization.liftedUnit_mem_oneUnits (hC : UntiltFieldIsValued Vp) {ξ : WittVector p O} (hξ : IsDistinguished Vp ξ) (c₀ : Fin j → Oˣ)
    (hc : ∀ k, Vp.v ((c₀ k : O) - 1) < 1) (k : Fin j) : teichmullerUnitImage Vp ξ c₀ k ∈ oneUnits hC hξ := by
  show untiltFieldNorm Vp ξ ((teichmullerUnitImage Vp ξ c₀ k : UntiltField Vp ξ) - 1) < 1
  have e : (teichmullerUnitImage Vp ξ c₀ k : UntiltField Vp ξ) - 1 = toUntiltField Vp ξ (WittVector.teichmuller p (c₀ k : O) - 1) := by
    rw [map_sub, map_one]; rfl
  rw [e, toUntiltField, RingHom.comp_apply, (hC ξ hξ).2.2.2.2.2.1, (hC ξ hξ).1]
  refine DistinguishedSpanVanishing.untiltNorm_lt_one_of_valuation_coeff_zero_lt_one Vp (ChartDistanceProperties.untiltNormIsValuation Vp) hξ _ ?_
  have e2 : (WittVector.teichmuller p (c₀ k : O) - 1 : WittVector p O).coeff 0 = (c₀ k : O) - 1 := by
    rw [show (WittVector.teichmuller p (c₀ k : O) - 1 : WittVector p O).coeff 0
        = WittVector.constantCoeff (WittVector.teichmuller p (c₀ k : O) - 1) from rfl,
      map_sub, map_one]
    exact congrArg (· - 1) (WittVector.teichmuller_coeff_zero p _)
  rw [e2]; exact hc k
end


section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k} {j : ℕ} (hC : UntiltFieldIsValued Vp) (G : TorusGrading k K j)
variable {π : IdealSheaf k K} {U : PointSpace k K} (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) (hInv : G.IsHomogeneous c.A) (c₀ : Fin j → Oˣ)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusTwistLocalization.teichmullerTwist (Q : UntiltPoint Vp k K t) (hcQ : c.A ≤ Q.R) : UntiltPoint Vp k K t :=
  haveI := (hC Q.ξ Q.dist).2.1
  twistedPoint G Q (torusCharacter (teichmullerUnitImage Vp Q.ξ c₀)) c.A hInv hcQ (unitCharacter_add _) (unitCharacter_zero _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusTwistLocalization.teichmullerTwist_untiltGenerator (Q : UntiltPoint Vp k K t) (hcQ : c.A ≤ Q.R) : (teichmullerTwist hC G c hInv c₀ Q hcQ).ξ = Q.ξ := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusTwistLocalization.le_support_teichmullerTwist (Q : UntiltPoint Vp k K t) (hcQ : c.A ≤ Q.R) : c.A ≤ (teichmullerTwist hC G c hInv c₀ Q hcQ).R :=
  haveI := (hC Q.ξ Q.dist).2.1
  le_twistedPoint_support G Q _ c.A hInv hcQ _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusTwistLocalization.teichmullerTwist_eval_eq_twist (Q : UntiltPoint Vp k K t) (hcQ : c.A ≤ Q.R) {x : K} (hx : x ∈ c.A) (h : x ∈ (teichmullerTwist hC G c hInv c₀ Q hcQ).R) :
    (teichmullerTwist hC G c hInv c₀ Q hcQ).η ⟨x, h⟩ = twist G Q (torusCharacter (teichmullerUnitImage Vp Q.ξ c₀)) x :=
  haveI := (hC Q.ξ Q.dist).2.1
  twistedPoint_eval_eq_twist G Q _ c.A hInv hcQ _ _ hx h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusTwistLocalization.teichmullerTwist_eval_of_mem_piece (Q : UntiltPoint Vp k K t) (hcQ : c.A ≤ Q.R) {u : Fin j → ℤ} {f : K} (hf : f ∈ G.pc u) (hP : f ∈ Q.R)
    (h : f ∈ (teichmullerTwist hC G c hInv c₀ Q hcQ).R) :
    (teichmullerTwist hC G c hInv c₀ Q hcQ).η ⟨f, h⟩ = torusCharacter (teichmullerUnitImage Vp Q.ξ c₀) u * Q.η ⟨f, hP⟩ :=
  haveI := (hC Q.ξ Q.dist).2.1
  twistedPoint_eval_of_mem_piece G Q _ c.A hInv hcQ _ _ hf hP h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusTwistLocalization.isCenter_teichmullerTwist (hc₀ : ∀ k, Vp.v ((c₀ k : O) - 1) < 1) (Q : UntiltPoint Vp k K t) (hcQ : c.A ≤ Q.R) {R : Subalgebra k K}
    (hR : R ∈ spec c.A) (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q R) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter (teichmullerTwist hC G c hInv c₀ Q hcQ) R :=
  haveI := (hC Q.ξ Q.dist).2.1
  twistedPoint_isCenter G Q _ c.A hInv hcQ _ _ hC (norm_unitCharacter_sub_one_lt_one hC Q.dist _ (liftedUnit_mem_oneUnits hC Q.dist c₀ hc₀)) hR hc

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusTwistLocalization.teichmullerTwist_seminorm_of_mem_piece (hc₀ : ∀ k, Vp.v ((c₀ k : O) - 1) < 1) (Q : UntiltPoint Vp k K t) (hcQ : c.A ≤ Q.R) {u : Fin j → ℤ} {f : K}
    (hf : f ∈ G.pc u) (hP : f ∈ Q.R) (h : f ∈ (teichmullerTwist hC G c hInv c₀ Q hcQ).R) :
    (teichmullerTwist hC G c hInv c₀ Q hcQ).seminorm f = Q.seminorm f := by
  rw [seminorm_eq_norm_eval _ h, seminorm_eq_norm_eval _ hP, teichmullerTwist_eval_of_mem_piece hC G c hInv c₀ Q hcQ hf hP h]
  show ((untiltFieldNorm Vp Q.ξ (torusCharacter (teichmullerUnitImage Vp Q.ξ c₀) u * Q.η ⟨f, hP⟩) : ℝ)) = _
  rw [untiltFieldNorm_mul hC Q.dist, norm_unitCharacter_eq_one hC Q.dist _ (liftedUnit_mem_oneUnits hC Q.dist c₀ hc₀), one_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusTwistLocalization.toUntiltField_apply_eq_of_mk_eq {ξ : WittVector p O} (f : c.S →+* WittVector p O) (hf : toUntiltField Vp ξ (f (c.C.definingEquation p)) = 0) {s s' : c.S}
    (h : Ideal.Quotient.mk (Ideal.span {c.C.definingEquation p}) s = Ideal.Quotient.mk _ s') : toUntiltField Vp ξ (f s) = toUntiltField Vp ξ (f s') := by
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 h)
  have : s = s' + a * c.C.definingEquation p := by rw [ha]; ring
  rw [this, map_add, map_mul, map_add, map_mul, hf, mul_zero, add_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusTwistLocalization.isChartLift_teichmullerTwist (𝒢 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GradedChart (p := p) c.C j)
    (hlift : ∀ (l : Fin j → ℤ) (a : c.A), (a : K) ∈ G.pc l → ∃ s ∈ 𝒢.𝒜 l, Ideal.Quotient.mk _ s = c.fch.ι a)
    (hc₀ : ∀ k, Vp.v ((c₀ k : O) - 1) < 1)
    {Q : UntiltPoint Vp k K t} {jQ jc : c.S →+* WittVector p O} {τ : Fin c.n → O}
    (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id k K) Q jQ τ)
    (hjc : ∀ u s, s ∈ 𝒢.𝒜 u → jc s = ((∏ k, teichmullerUnit c₀ k ^ u k : (WittVector p O)ˣ) : WittVector p O) * jQ s)
    (hFF : jc (c.C.definingEquation p) = jQ (c.C.definingEquation p))
    (hLc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp c.C jc τ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id k K) (teichmullerTwist hC G c hInv c₀ Q (fun a ha => (hL.1 a ha).1)) jc τ := by
  haveI := (hC Q.ξ Q.dist).2.1
  have hcQ : c.A ≤ Q.R := fun a ha => (hL.1 a ha).1
  have hle : ∀ x ∈ c.A, Q.seminorm x ≤ 1 := fun a ha => (hL.1 a ha).2
  have hχ1 := norm_unitCharacter_sub_one_lt_one hC Q.dist _ (liftedUnit_mem_oneUnits hC Q.dist c₀ hc₀)
  have hF0 : toUntiltField Vp Q.ξ (jQ (c.C.definingEquation p)) = 0 := by
    obtain ⟨h, e⟩ := hL.2.2 0 (c.C.definingEquation p) (by
      rw [map_zero]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _))
    have e0 : (⟨(AlgHom.id k K) ((0 : c.A) : K), h⟩ : Q.R) = 0 := Subtype.ext (by simp)
    show algebraMap (UntiltRing Vp Q.ξ) (UntiltField Vp Q.ξ) (Ideal.Quotient.mk _ (jQ (c.C.definingEquation p))) = 0
    rw [e, e0, map_zero]
  have hFc : toUntiltField Vp Q.ξ (jc (c.C.definingEquation p)) = 0 := by rw [hFF]; exact hF0
  have hmk : ∀ x : c.A, ∃ s : c.S, Ideal.Quotient.mk _ s = c.fch.ι x := fun x => Ideal.Quotient.mk_surjective _
  have key : ∀ x : K, ∀ hx : x ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule c.A, ∃ hxA : x ∈ c.A, ∀ s : c.S,
      Ideal.Quotient.mk _ s = c.fch.ι ⟨x, hxA⟩ → toUntiltField Vp Q.ξ (jc s) = twist G Q (torusCharacter (teichmullerUnitImage Vp Q.ξ c₀)) x := by
    intro x hx
    induction hx using Submodule.iSup_induction' with
    | mem l x hx =>
      refine ⟨hx.2, fun s hs => ?_⟩
      obtain ⟨sl, hsl, e⟩ := hlift l ⟨x, hx.2⟩ hx.1
      rw [toUntiltField_apply_eq_of_mk_eq c jc hFc (hs.trans e.symm), hjc l sl hsl, map_mul, toUntiltField_prod_teichmullerUnit_zpow,
        twist_of_mem_homogeneousPiece G Q _ (⟨hx.1, hcQ hx.2⟩ : _ ∈ homogeneousPiece G Q l)]
      obtain ⟨h, e'⟩ := hL.2.2 ⟨x, hx.2⟩ sl e
      exact congrArg _ e'
    | zero =>
      refine ⟨c.A.zero_mem, fun s hs => ?_⟩
      have hs0 : Ideal.Quotient.mk (Ideal.span {c.C.definingEquation p}) s = Ideal.Quotient.mk _ 0 := by
        rw [hs, show (⟨0, c.A.zero_mem⟩ : c.A) = 0 from rfl, map_zero, map_zero]
      rw [toUntiltField_apply_eq_of_mk_eq c jc hFc hs0, map_zero, map_zero, twist_zero]
    | add x y _ _ ihx ihy =>
      obtain ⟨hxA, hx⟩ := ihx
      obtain ⟨hyA, hy⟩ := ihy
      refine ⟨c.A.add_mem hxA hyA, fun s hs => ?_⟩
      obtain ⟨sx, ex⟩ := hmk ⟨x, hxA⟩
      obtain ⟨sy, ey⟩ := hmk ⟨y, hyA⟩
      have hs' : Ideal.Quotient.mk (Ideal.span {c.C.definingEquation p}) s = Ideal.Quotient.mk _ (sx + sy) := by
        rw [hs, map_add, ex, ey, ← map_add]; rfl
      rw [toUntiltField_apply_eq_of_mk_eq c jc hFc hs', map_add, map_add, hx sx ex, hy sy ey,
        twist_add G Q _ (mem_gradedSupport_of_isHomogeneous G Q hInv hcQ hxA) (mem_gradedSupport_of_isHomogeneous G Q hInv hcQ hyA)]
  refine ⟨fun a ha => ⟨le_support_teichmullerTwist hC G c hInv c₀ Q hcQ ha, ?_⟩, hLc, fun a s hs => ⟨le_support_teichmullerTwist hC G c hInv c₀ Q hcQ a.2, ?_⟩⟩
  · show (teichmullerTwist hC G c hInv c₀ Q hcQ).seminorm a ≤ 1
    rw [seminorm_eq_norm_eval _ (le_support_teichmullerTwist hC G c hInv c₀ Q hcQ ha), teichmullerTwist_eval_eq_twist hC G c hInv c₀ Q hcQ ha]
    have hv : untiltFieldNorm Vp Q.ξ (Q.η ⟨a, hcQ ha⟩) ≤ 1 := by
      have := hle a ha; rw [seminorm_eq_norm_eval Q (hcQ ha)] at this; exact_mod_cast this
    exact_mod_cast (untiltFieldNorm_lt_one_iff_of_sub_lt_one hC Q.dist (norm_twist_sub_eval_lt_one G Q _ hC c.A hInv hcQ hχ1 hle ha) hv).1
  · change toUntiltField Vp Q.ξ (jc s) = (teichmullerTwist hC G c hInv c₀ Q hcQ).η ⟨(a : K), le_support_teichmullerTwist hC G c hInv c₀ Q hcQ a.2⟩
    rw [teichmullerTwist_eval_eq_twist hC G c hInv c₀ Q hcQ a.2]
    obtain ⟨_, h⟩ := key a (hInv a.2)
    exact h s hs
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusTwistLocalization
