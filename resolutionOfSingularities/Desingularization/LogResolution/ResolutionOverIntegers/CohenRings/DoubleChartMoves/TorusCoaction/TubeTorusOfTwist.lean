import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.TorusCoactionPredicates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.HomogeneousCoverDictionaryInput
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.HomogeneousComponentBounds.GradedTwist
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.DoubleChartCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.CongruenceAndNearness
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions


universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions

namespace TorusTiltRestriction

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TorusTiltRestriction.TwistedTiltPointIsTiltOfChartValues (Vp : PerfectCompleteValuation p O) : Prop :=
  ∀ (Λ K kb Kb : Type u) [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
    (n : ℕ) (Gb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusGrading kb Kb n) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb)
    (𝒢 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GradedChart (p := p) D.C n), Gb.IsHomogeneous D.Rb →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsGradedChartMap 𝒢 Gb D.Rb (p : D.S) D.ιb →
    ∀ (τP τP'' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb Kb) (τ τc : D.S →+* O) (gg : Fin n → Oˣ), D.IsChartForm Vp τP τ →
    (∀ u s, s ∈ 𝒢.𝒜 u → τc s = ((∏ k, gg k ^ u k : Oˣ) : O) * τ s) →
    (∀ u (x : D.Rb) (hx : (x : Kb) ∈ τP.R), (x : Kb) ∈ Gb.pc u → ∃ hx'' : (x : Kb) ∈ τP''.R,
      τP''.η ⟨x, hx''⟩ = algebraMap O (FractionRing O) ((∏ k, gg k ^ u k : Oˣ) : O) * τP.η ⟨x, hx⟩) →
    D.IsChartForm Vp τP'' τc

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TorusTiltRestriction.torus_tilt_restriction (Vp : PerfectCompleteValuation p O) : TwistedTiltPointIsTiltOfChartValues Vp := by
  intro Λ K kb Kb _ _ _ _ _ _ n Gb D 𝒢 hinv hmap τP τP'' τ τc gg hτ hτc hP''
  obtain ⟨hR, htp, hval⟩ := hτ
  have hcong : ∀ s s' : D.S, Ideal.Quotient.mk (Ideal.span {(p : D.S)}) s = Ideal.Quotient.mk _ s' →
      τc s = τc s' := fun s s' e => by
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 e)
    rw [← sub_eq_zero, ← map_sub, ← hy, map_mul, map_natCast, CharP.cast_eq_zero, mul_zero]
  have key : ∀ x : Kb, x ∈ (⨆ l, Gb.pc l ⊓ Subalgebra.toSubmodule D.Rb) → ∃ (hx : x ∈ D.Rb) (hx'' : x ∈ τP''.R),
      ∀ s, Ideal.Quotient.mk _ s = D.ιb ⟨x, hx⟩ → τP''.η ⟨x, hx''⟩ = algebraMap O (FractionRing O) (τc s) := by
    intro x hx
    induction hx using Submodule.iSup_induction' with
    | mem l x hx =>
      obtain ⟨s', hs', e⟩ := hmap.1 l ⟨x, hx.2⟩ hx.1
      obtain ⟨hx'', hη⟩ := hP'' l ⟨x, hx.2⟩ (hR ⟨x, hx.2⟩) hx.1
      refine ⟨hx.2, hx'', fun s hs => ?_⟩
      rw [hη, hval ⟨x, hx.2⟩ s' e, hcong s s' (hs.trans e.symm), hτc l s' hs', map_mul]
    | zero =>
      refine ⟨zero_mem _, zero_mem _, fun s hs => ?_⟩
      rw [hcong s 0 (hs.trans ((map_zero D.ιb).trans (map_zero _).symm)), map_zero, map_zero]
      exact map_zero τP''.η
    | add x y _ _ ihx ihy =>
      obtain ⟨hx, hx'', ex⟩ := ihx
      obtain ⟨hy, hy'', ey⟩ := ihy
      refine ⟨add_mem hx hy, add_mem hx'' hy'', fun s hs => ?_⟩
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (D.ιb ⟨x, hx⟩)
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (D.ιb ⟨y, hy⟩)
      rw [hcong s (a + b) (by rw [hs, map_add, ha, hb, ← map_add]; rfl), map_add, map_add, ← ex a ha,
        ← ey b hb, ← map_add]; rfl
  refine ⟨fun x => (key x (hinv x.2)).2.1, ?_, ?_⟩
  · have hg := 𝒢.ht
    set g := 𝒢.wt
    have hx : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt D.C τc = ((∏ i, (∏ k, gg k ^ g i k) ^ D.C.α i : Oˣ) : O) * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt D.C τ := by
      unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt
      rw [Units.coe_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hτc (g i) _ (hg i), mul_pow, Units.val_pow_eq_pow_val]
    refine ⟨?_, ?_⟩
    · rw [hx]; intro h0; apply htp.1
      have := congrArg (fun z => ((((∏ i, (∏ k, gg k ^ g i k) ^ D.C.α i : Oˣ))⁻¹ : Oˣ) : O) * z) h0
      rwa [Units.inv_mul_cancel_left, mul_zero] at this
    · rw [hx, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (Vp.le_one _)) htp.2
  · intro x s hs
    obtain ⟨_, _, e⟩ := key x (hinv x.2)
    exact e s hs

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TorusTiltRestriction.prependOnes {l r : ℕ} (uu : Fin r → Oˣ) : Fin (l + r) → Oˣ := Fin.addCases (fun _ => 1) uu

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TorusTiltRestriction.prod_map_padded_units_zpow {M : Type*} [CommGroup M] {l r : ℕ} (φ : Oˣ →* M) (uu : Fin r → Oˣ) (w : Fin (l + r) → ℤ) :
    ∏ k, φ (prependOnes uu k) ^ w k = ∏ m, φ (uu m) ^ w (Fin.natAdd l m) := by
  rw [Fin.prod_univ_add]; simp [prependOnes]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TorusTiltRestriction.character_of_padded_units {l r : ℕ} (uu : Fin r → Oˣ) (w : Fin (l + r) → ℤ) : character (prependOnes uu) w = torusCharacter uu w := by
  unfold character torusCharacter
  exact congrArg Units.val (prod_map_padded_units_zpow (MonoidHom.id Oˣ) uu w)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TorusTiltRestriction.exists_correspondence_of_twist (Vp : PerfectCompleteValuation p O) {Λ kb KV Kh Kb KY : Type u} [CommRing Λ] [Field kb] {nt : ℕ} {t : Fin nt → Λ}
    [Field KV] [Algebra Λ KV] [Field Kh] [Algebra Λ Kh] [Field Kb] [Algebra kb Kb] [Field KY]
    [Algebra kb KY] {l r : ℕ} (GV : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusGrading Λ KV l) (G : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusGrading Λ Kh (l + r))
    (Gb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusGrading kb Kb (l + r)) (ι : KV →ₐ[Λ] Kh) (ib : Kb →ₐ[kb] KY) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart (p := p) Λ Kh kb Kb)
    (𝒢 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GradedChart (p := p) D.C (l + r)) (hI : G.IsHomogeneous D.R) (hIb : Gb.IsHomogeneous D.Rb)
    (hM : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsGradedChartMap 𝒢 G D.R (D.C.definingEquation p) D.ι) (hMb : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsGradedChartMap 𝒢 Gb D.Rb (p : D.S) D.ιb)
    (hιG : ∀ (lw : Fin l → ℤ) (x : KV), x ∈ GV.pc lw → ι x ∈ G.pc (extendWeight l r lw))
    (h2 : ExistsTorusCoaction.{u}) (h3 : ExistsTwistedUntiltPoint Vp) (h5 : TwistedPointIsChartLift Vp) (h8 : TorusCoactionFixesEmbeddedField.{u})
    (h9 : ExistsTiltPointRestriction Vp) (uu : Fin r → Oˣ) (ζ ζ' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb KY) (P : UntiltPoint Vp Λ KV t) (P' : UntiltPoint Vp Λ Kh t)
    (τP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb Kb)
    (hζ' : ∀ u (x : D.Rb) (c : O), (x : Kb) ∈ Gb.pc u → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ (ib x) c →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ' (ib x) (c * character (prependOnes (l := l) uu) u))
    (hPr : UntiltPointRestriction.IsRestriction ι P' P) (hτr : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltPointRestriction.IsRestriction ib ζ τP) (hC : D.Corresponds Vp P' τP) :
    ∃ (P'' : UntiltPoint Vp Λ Kh t) (τP'' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb Kb), UntiltPointRestriction.IsRestriction ι P'' P ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltPointRestriction.IsRestriction ib ζ' τP'' ∧ D.Corresponds Vp P'' τP'' := by
  obtain ⟨j, τ, hj, hτ, hcorr⟩ := hC
  obtain ⟨τ₀, hl⟩ := hj.2.1
  obtain ⟨jc, hjc⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.GradedTwistRingHom.exists_twist_of_isLift 𝒢 Vp hl
    (fun k => Units.map (WittVector.teichmuller p : O →* WittVector p O) (prependOnes (l := l) uu k))
  obtain ⟨τc, hτc⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.GradedTwistRingHom.exists_twist_of_isTiltPoint 𝒢 Vp hcorr.1 (prependOnes (l := l) uu)
  have hcorr' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.Corresponds Vp D.C jc τc :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.GradedTwistRingHom.corresponds_twist 𝒢 Vp (prependOnes uu) j jc τ τc hjc hτc hcorr
  obtain ⟨c, hc⟩ := h2 Λ Kh l r G
  have hfixι := h8 Λ KV Kh l r GV G ι c hιG hc
  let ψ : (WittVector p O)ˣ →* (UntiltField Vp P'.ξ)ˣ := Units.map ((algebraMap (UntiltRing Vp P'.ξ) (UntiltField Vp P'.ξ)).toMonoidHom.comp
    (Ideal.Quotient.mk (Ideal.span {P'.ξ})).toMonoidHom)
  have hψ : ∀ y : (WittVector p O)ˣ, ((ψ y : (UntiltField Vp P'.ξ)ˣ) : UntiltField Vp P'.ξ) =
      algebraMap (UntiltRing Vp P'.ξ) (UntiltField Vp P'.ξ) (Ideal.Quotient.mk _ (y : WittVector p O)) := fun y => rfl
  obtain ⟨P'', h, hfix, heig⟩ := h3 Λ Kh t r c P'
    (fun m => ψ (Units.map (WittVector.teichmuller p : O →* WittVector p O) (uu m)))
  obtain ⟨τP'', hτ''⟩ := h9 kb Kb KY ib ζ'
  refine ⟨P'', τP'', ?_, hτ'', jc, τc, ?_, ?_, hcorr'⟩
  · obtain ⟨h0, hR0, hv0⟩ := hPr
    refine ⟨h0.trans h.symm, ?_, ?_⟩
    · ext x
      rw [hR0, Subalgebra.mem_comap, Subalgebra.mem_comap]
      exact ((hfix (ι x) (hfixι x)).1).symm
    · intro x hx hx'
      have hx1 : ι x ∈ P'.R := by rw [hR0] at hx; exact hx
      rw [hv0 x hx hx1, ← (hfix (ι x) (hfixι x)).2 hx' hx1, cast_cast]
  · refine h5 Λ Kh kb Kb t (l + r) G D 𝒢 hI hM P' P'' j jc (prependOnes uu) hj hjc ⟨h, ?_⟩
    intro u x hx hxu
    obtain ⟨hx'', e⟩ := heig x (fun m => u (Fin.natAdd l m)) hx (hc u x hxu)
    refine ⟨hx'', ?_⟩
    rw [e, mul_comm]
    congr 1
    rw [prod_map_padded_units_zpow (Units.map (WittVector.teichmuller p : O →* WittVector p O)) uu u, ← hψ, map_prod]
    simp only [map_zpow]
  · refine torus_tilt_restriction Vp Λ Kh kb Kb (l + r) Gb D 𝒢 hIb hMb τP τP'' τ τc
      (prependOnes uu) hτ hτc ?_
    intro u x hx hxu
    obtain ⟨hRτ, hvτ⟩ := hτr
    obtain ⟨hR'', hv''⟩ := hτ''
    obtain ⟨hτR, -, hτv⟩ := hτ
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ιb x)
    have hxζ : ib (x : Kb) ∈ ζ.R := by rw [hRτ] at hx; exact hx
    have hτs : τP.η ⟨x, hx⟩ = algebraMap O (FractionRing O) (τ s) := hτv x s hs
    have hval : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ (ib x) (τ s) := ⟨hxζ, by rw [← hvτ _ hx hxζ]; exact hτs⟩
    obtain ⟨hm', e'⟩ := hζ' u x (τ s) hxu hval
    have hx'' : (x : Kb) ∈ τP''.R := by rw [hR'']; exact hm'
    refine ⟨hx'', ?_⟩
    rw [hv'' _ hx'' hm', e', hτs, map_mul, mul_comm]
    rfl

end TorusTiltRestriction

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TorusTiltRestriction in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.tubeTorusClosed_of_existsTwist {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb]
    (hTw : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ExistsTwist Vp Λ kb) (h2 : ExistsTorusCoaction.{u})
    (h3 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.ExistsTwistedUntiltPoint Vp) (h4 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.ExistsCorrespondenceOnDoubleChart Vp Λ kb) (h5 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TwistedPointIsChartLift Vp)
    (h8 : TorusCoactionFixesEmbeddedField.{u})
    (h9 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.ExistsTiltPointRestriction Vp) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ExistsTorusTranslateOfTiltPoint Vp Λ kb := by
  intro red nt t K₀ KV _ _ _ _ _ _ _ _ l FV TD ek F₀ N X' V r₀ KY _ _ Y hStd a ζ uu hint
  obtain ⟨ζ', hint', hval⟩ := hTw red t FV TD ek F₀ N X' V r₀ KY Y a ζ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TorusTiltRestriction.prependOnes uu) hint
  refine ⟨ζ', hint', fun w f c hf hc => ?_, fun P hP => ?_⟩
  · have := hval w f c hf hc
    rwa [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TorusTiltRestriction.character_of_padded_units] at this
  · obtain ⟨P', τP, hPr, hτr, hC⟩ := h4 red t FV TD ek F₀ N X' V r₀ KY Y hStd a ζ P hint hP
    obtain ⟨hI, hIb, 𝒢, hM, hMb⟩ := (Y.L a).doubleChart.grD
    obtain ⟨P'', τP'', r1, r2, r3⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TorusTiltRestriction.exists_correspondence_of_twist Vp FV.G TD.T.F.G TD.T.Fb.G TD.ι Y.ib (Y.L a).doubleChart.D 𝒢 hI hIb hM hMb
      TD.clauses.2.2.2.2.2.2.2.2.2.1 h2 h3 h5 h8 h9 uu ζ.1 ζ'.1 P P' τP
      (fun u x c hx hc => hval u ⟨_, Y.hRb a x⟩ c (Y.FY_G u _ hx) hc) hPr hτr hC
    exact ⟨P'', τP'', r1, r2, (Y.L a).doubleChart.D, (Y.L a).doubleChart.mem, r3⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts
