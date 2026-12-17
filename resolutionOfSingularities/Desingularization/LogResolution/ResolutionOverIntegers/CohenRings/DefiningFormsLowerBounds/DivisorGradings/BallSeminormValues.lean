import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NextFrameWithOrder
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.MonomialOnTorsorResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.BallSeminorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
universe u

section
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ}

def ofBoundaryIdealEq {π π' : IdealSheaf Λ K} {U : PointSpace Λ K} (h : ∀ R ∈ U, π R = π' R) (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π' U :=
  { c with pi := fun R hR => (h R (c.sub hR)).symm.trans (c.pi R hR) }

theorem inBall_congr {π π' : IdealSheaf Λ K} {U : PointSpace Λ K} (h : ∀ R ∈ U, π R = π' R) {P Q : UntiltPoint Vp Λ K t} {r : NNReal}
    {s : Bool} (hb : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := π) (U := U) (AlgHom.id Λ K) P Q r s) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := π') (U := U) (AlgHom.id Λ K) P Q r s := by
  obtain ⟨c, j, j', τ, τ', h1, h2, h3, h4⟩ := hb
  exact ⟨ofBoundaryIdealEq h c, j, j', τ, τ', h1, h2, h3, h4⟩

theorem inBall_mono {π : IdealSheaf Λ K} {U : PointSpace Λ K} {P Q : UntiltPoint Vp Λ K t} {r r' : NNReal} (hr : r ≤ r')
    (hb : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := π) (U := U) (AlgHom.id Λ K) P Q r true) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := π) (U := U) (AlgHom.id Λ K) P Q r' true := by
  obtain ⟨c, j, j', τ, τ', h1, h2, h3, h4⟩ := hb
  refine ⟨c, j, j', τ, τ', h1, h2, h3, ?_⟩
  simp only [if_true] at h4 ⊢
  exact lt_of_lt_of_le h4 hr

def ballSeminormValues (π : IdealSheaf Λ K) (U : PointSpace Λ K) (I : IdealSheaf Λ K) (P : UntiltPoint Vp Λ K t) (r : ℝ) : Set ℝ :=
  {x | ∃ Q : UntiltPoint Vp Λ K t, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := π) (U := U) (AlgHom.id Λ K) P Q r.toNNReal true ∧
    x = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm U I Q}

theorem untiltIdealNorm_le_one {U : PointSpace Λ K} {I : IdealSheaf Λ K} (hI : ∀ R ∈ U, I R ⊆ R) (Q : UntiltPoint Vp Λ K t) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm U I Q ≤ 1 :=
  Real.sSup_le (fun _ ⟨R, hR, hc, f, hf, ht⟩ => ht ▸ (hc.2 f (hI R hR hf)).1) zero_le_one

theorem bddAbove_ballSeminormValues {π : IdealSheaf Λ K} {U : PointSpace Λ K} {I : IdealSheaf Λ K} (hI : ∀ R ∈ U, I R ⊆ R) (P : UntiltPoint Vp Λ K t)
    (r : ℝ) : BddAbove (ballSeminormValues (p := p) π U I P r) := by
  refine ⟨1, ?_⟩
  rintro x ⟨Q, -, rfl⟩
  exact untiltIdealNorm_le_one hI Q

theorem ballSeminormValues_mono {π : IdealSheaf Λ K} {U : PointSpace Λ K} {I : IdealSheaf Λ K} {P : UntiltPoint Vp Λ K t} {r r' : ℝ} (hr : r ≤ r') :
    ballSeminormValues (p := p) π U I P r ⊆ ballSeminormValues (p := p) π U I P r' := by
  rintro x ⟨Q, hQ, rfl⟩
  exact ⟨Q, inBall_mono (Real.toNNReal_le_toNNReal hr) hQ, rfl⟩

theorem seminorm_nonneg (Q : UntiltPoint Vp Λ K t) (f : K) : 0 ≤ Q.seminorm f := by
  unfold UntiltPoint.seminorm
  split_ifs
  · exact NNReal.coe_nonneg _
  · exact le_rfl

theorem untiltIdealNorm_nonneg (U : PointSpace Λ K) (I : IdealSheaf Λ K) (Q : UntiltPoint Vp Λ K t) : 0 ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm U I Q :=
  Real.sSup_nonneg (fun _ ⟨_, _, _, f, _, ht⟩ => ht ▸ seminorm_nonneg Q f)

theorem idealNormGrowsLinearlyOnBalls_of_ballGrowthGe {π π' : IdealSheaf Λ K} {U : PointSpace Λ K} (hπ : ∀ R ∈ U, π R = π' R) {I : IdealSheaf Λ K}
    (hI : ∀ R ∈ U, I R ⊆ R) {P : UntiltPoint Vp Λ K t} {c : ℝ} (h0 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm U I P = 0) (hE : BallGrowthGe π U I P c) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.IdealNormGrowsLinearlyOnBalls π' U I P c := by
  have key : ∀ r : ℝ, 0 < r → r < 1 → c * r ≤ sSup (ballSeminormValues π' U I P r) ∧ (ballSeminormValues π' U I P r).Nonempty := by
    intro r hr0 hr1
    have hr0' : 0 < r.toNNReal := Real.toNNReal_pos.2 hr0
    have hr1' : r.toNNReal < 1 := Real.toNNReal_lt_one.2 hr1
    have hcoe : ((r.toNNReal : NNReal) : ℝ) = r := Real.coe_toNNReal r hr0.le
    constructor
    · refine le_of_forall_pos_lt_add (fun ε hε => ?_)
      obtain ⟨Q, hQ, hlt⟩ := hE r.toNNReal hr0' hr1' ε hε
      rw [hcoe] at hlt
      have : untiltIdealNorm U I Q ≤ sSup (ballSeminormValues π' U I P r) :=
        le_csSup (bddAbove_ballSeminormValues hI P r) ⟨Q, inBall_congr hπ hQ, rfl⟩
      linarith
    · obtain ⟨Q, hQ, -⟩ := hE r.toNNReal hr0' hr1' 1 one_pos
      exact ⟨_, Q, inBall_congr hπ hQ, rfl⟩
  refine ⟨h0, fun r hr0 hr1 => ?_⟩
  rcases lt_or_eq_of_le hr1 with hlt | heq
  · exact (key r hr0 hlt).1
  · subst heq
    have hM : ∀ s : ℝ, 0 < s → s < 1 → c * s ≤ sSup (ballSeminormValues π' U I P 1) := fun s hs0 hs1 =>
      le_trans (key s hs0 hs1).1 (csSup_le_csSup (bddAbove_ballSeminormValues hI P 1) (key s hs0 hs1).2 (ballSeminormValues_mono hs1.le))
    have hM0 : 0 ≤ sSup (ballSeminormValues π' U I P 1) := by
      obtain ⟨t, ht⟩ := (key (1 / 2) (by norm_num) (by norm_num)).2
      have ht1 := ballSeminormValues_mono (π := π') (U := U) (I := I) (P := P) (show (1 / 2 : ℝ) ≤ 1 by norm_num) ht
      obtain ⟨Q, -, rfl⟩ := ht
      exact le_trans (untiltIdealNorm_nonneg U I Q) (le_csSup (bddAbove_ballSeminormValues hI P 1) ht1)
    change c * 1 ≤ sSup (ballSeminormValues π' U I P 1)
    rw [mul_one]
    refine le_of_forall_pos_lt_add (fun ε hε => ?_)
    by_cases hc : c ≤ 0
    · linarith
    rw [not_le] at hc
    set δ := min (1 / 2 : ℝ) (ε / (2 * c)) with hδ
    have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hε (by linarith))
    have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
    have hδ2 : δ ≤ ε / (2 * c) := min_le_right _ _
    have h1 := hM (1 - δ) (by linarith) (by linarith)
    have h2 : c * δ ≤ ε / 2 := by
      calc c * δ ≤ c * (ε / (2 * c)) := mul_le_mul_of_nonneg_left hδ2 hc.le
        _ = ε / 2 := by field_simp
    nlinarith

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.BallSeminorm
