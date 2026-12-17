import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SchwarzUntiltNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartLiftBalls
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.LocalSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltBallProperties
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltPointOfChartLift
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion
namespace JacobianNorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (frameBoundaryIdeal)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift (exists_mul_eq_of_mem_localizationAt inv_mem_localizationAt coe_ne_zero_of_notMem)
universe u

variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ} {π : IdealSheaf Λ K} {U : PointSpace Λ K}

theorem span_untiltGenerator_eq_span_definingEquation {c : ZariskiChart p π U} {P : UntiltPoint Vp Λ K t} {j : c.S →+* WittVector p O} {τ : Fin c.n → O}
    (hL : IsChartLift c (AlgHom.id Λ K) P j τ) : Ideal.span {P.ξ} = Ideal.span {j (c.C.definingEquation p)} := by
  have hCy := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp
  have h0 : Ideal.Quotient.mk (Ideal.span {c.C.definingEquation p}) (c.C.definingEquation p) = c.fch.ι 0 := by
    rw [map_zero, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl
  obtain ⟨h, he⟩ := hL.2.2 0 (c.C.definingEquation p) h0
  have hz : P.η ⟨(AlgHom.id Λ K) ((0 : c.A) : K), h⟩ = 0 := by
    have : (⟨(AlgHom.id Λ K) ((0 : c.A) : K), h⟩ : P.R) = 0 := by ext; simp
    rw [this, map_zero]
  rw [hz] at he
  have := (hCy P.ξ P.dist).2.1
  have hm : Ideal.Quotient.mk (Ideal.span {P.ξ}) (j (c.C.definingEquation p)) = 0 :=
    (IsFractionRing.injective (UntiltRing Vp P.ξ) (UntiltField Vp P.ξ)) (by rw [he, map_zero])
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at hm
  obtain ⟨a, ha⟩ := hm
  have hu := isUnitOfDistinguishedDvd Vp P.ξ (j (c.C.definingEquation p)) a P.dist
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.liftEquationIsDistinguished_of_isDistinguishedSubTeichmuller (n := c.n) (S := c.S) (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isDistinguishedSubTeichmuller Vp) c.C j τ hL.2.1) (by rw [← ha, mul_comm])
  rw [← ha, mul_comm]
  exact (Ideal.span_singleton_mul_right_unit hu _).symm

theorem seminorm_eq_untiltNorm_of_isChartLift {c : ZariskiChart p π U} {P : UntiltPoint Vp Λ K t} {j : c.S →+* WittVector p O} {τ : Fin c.n → O}
    (hL : IsChartLift c (AlgHom.id Λ K) P j τ) (a : c.A) (s : c.S)
    (hs : Ideal.Quotient.mk _ s = c.fch.ι a) : P.seminorm (a : K) = untiltNorm Vp (j (c.C.definingEquation p)) (j s) := by
  have hCy := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp
  obtain ⟨h, he⟩ := hL.2.2 a s hs
  have h' : (a : K) ∈ P.R := by simpa using h
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint.seminorm
  rw [dif_pos h']
  have e1 : P.η ⟨(a : K), h'⟩ = P.η ⟨_, h⟩ := by congr 1
  rw [e1, ← he, (hCy P.ξ P.dist).2.2.2.2.2.1, (hCy P.ξ P.dist).1,
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma.untiltNorm_congr_of_span_eq Vp (span_untiltGenerator_eq_span_definingEquation hL)]

theorem seminorm_le_max_chartDistance (hAC : MonicPolynomialsHaveRoots Vp) (c : ZariskiChart p π U) {P Q : UntiltPoint Vp Λ K t}
    {jP jQ : c.S →+* WittVector p O} {τP τQ : Fin c.n → O} (hChartLiftP : IsChartLift c (AlgHom.id Λ K) P jP τP)
    (hLQ : IsChartLift c (AlgHom.id Λ K) Q jQ τQ) (hIsNear : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear Vp c.C jP jQ)
    (hd1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp c.C jP jQ < 1) (a : c.A) :
    Q.seminorm (a : K) ≤ max (P.seminorm (a : K)) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp c.C jP jQ : ℝ) := by
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (c.fch.ι a)
  rw [seminorm_eq_untiltNorm_of_isChartLift hLQ a s hs, seminorm_eq_untiltNorm_of_isChartLift hChartLiftP a s hs]
  have h := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma.untiltNorm_le_max_chartDistance Vp hAC c.C hChartLiftP.2.1 hLQ.2.1 hIsNear hd1 s
  exact_mod_cast h

theorem seminorm_zero (P : UntiltPoint Vp Λ K t) : P.seminorm 0 = 0 :=
  (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UnitBallSubalgebra.seminorm_eq_zero_iff_not_isUnitIn P P.R.zero_mem).2 fun hu => hu.2.1 rfl

def centerPrime (P : UntiltPoint Vp Λ K t) (A : Subalgebra Λ K) (hA : ∀ a ∈ A, a ∈ P.R ∧ P.seminorm a ≤ 1) : Ideal A where
  carrier := {a | P.seminorm (a : K) < 1}
  add_mem' := fun {a b} ha hb => by
    show P.seminorm ((a : K) + b) < 1
    exact lt_of_le_of_lt (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UnitBallSubalgebra.seminorm_add_le_max P (hA _ a.2).1 (hA _ b.2).1) (max_lt ha hb)
  zero_mem' := by show P.seminorm 0 < 1; rw [seminorm_zero]; exact zero_lt_one
  smul_mem' := fun c x hx => by
    show P.seminorm ((c : K) * x) < 1
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UnitBallSubalgebra.seminorm_mul P (hA _ c.2).1 (hA _ x.2).1]
    calc P.seminorm (c : K) * P.seminorm x ≤ 1 * P.seminorm x :=
          mul_le_mul_of_nonneg_right (hA _ c.2).2 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UnitBallSubalgebra.seminorm_nonneg P _)
      _ < 1 := by rw [one_mul]; exact hx

theorem mem_centerPrime_iff {P : UntiltPoint Vp Λ K t} {A : Subalgebra Λ K} {hA : ∀ a ∈ A, a ∈ P.R ∧ P.seminorm a ≤ 1} (a : A) :
    a ∈ centerPrime P A hA ↔ P.seminorm (a : K) < 1 := Iff.rfl

theorem centerPrime_isPrime (P : UntiltPoint Vp Λ K t) (A : Subalgebra Λ K) (hA : ∀ a ∈ A, a ∈ P.R ∧ P.seminorm a ≤ 1) :
    (centerPrime P A hA).IsPrime := by
  refine ⟨?_, fun {a b} hab => ?_⟩
  · rw [Ideal.ne_top_iff_one, mem_centerPrime_iff]
    show ¬ P.seminorm 1 < 1
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UnitBallSubalgebra.seminorm_one]; exact lt_irrefl 1
  · rw [mem_centerPrime_iff] at hab ⊢
    rw [mem_centerPrime_iff]
    have e : ((a * b : A) : K) = (a : K) * b := rfl
    rw [e, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UnitBallSubalgebra.seminorm_mul P (hA _ a.2).1 (hA _ b.2).1] at hab
    by_contra hno
    rw [not_or, not_lt, not_lt] at hno
    have h1 := mul_le_mul hno.1 hno.2 zero_le_one (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UnitBallSubalgebra.seminorm_nonneg P _)
    rw [one_mul] at h1
    exact absurd hab (not_lt.2 h1)

theorem seminorm_le_one_of_isChartLift {c : ZariskiChart p π U} {P : UntiltPoint Vp Λ K t} {j : c.S →+* WittVector p O} {τ : Fin c.n → O}
    (hL : IsChartLift c (AlgHom.id Λ K) P j τ) : ∀ a ∈ c.A, a ∈ P.R ∧ P.seminorm a ≤ 1 :=
  fun a ha => by simpa using hL.1 a ha

theorem isCenter_localizationAt_centerPrime (P : UntiltPoint Vp Λ K t) (A : Subalgebra Λ K) (hA : ∀ a ∈ A, a ∈ P.R ∧ P.seminorm a ≤ 1) :
    IsCenter P (localizationAt A (centerPrime P A hA)) := by
  set q := centerPrime P A hA with hq
  have hqp : q.IsPrime := centerPrime_isPrime P A hA
  have hb1 : ∀ b : A, b ∉ q → P.seminorm b = 1 := fun b hb =>
    le_antisymm (hA b b.2).2 (not_lt.1 fun h => hb ((mem_centerPrime_iff b).2 h))
  have hsub : localizationAt A q ≤ P.R := by
    apply Algebra.adjoin_le
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact (hA x hx).1
    · exact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UnitBallSubalgebra.isUnitIn_of_seminorm_eq_one P (hA b b.2).1 (hb1 b hb)).1.2.2
  have hfr : ∀ f ∈ localizationAt A q, ∃ a b : A, b ∉ q ∧ f * (b : K) = a ∧ P.seminorm f = P.seminorm a := by
    intro f hf
    obtain ⟨a, b, hb, e⟩ := exists_mul_eq_of_mem_localizationAt A q hqp f hf
    refine ⟨a, b, hb, e, ?_⟩
    have h := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UnitBallSubalgebra.seminorm_mul P (hsub hf) (hA b b.2).1
    rw [e, hb1 b hb, mul_one] at h
    exact h.symm
  refine ⟨hsub, fun f hf => ?_⟩
  obtain ⟨a, b, hb, e, hva⟩ := hfr f hf
  refine ⟨by rw [hva]; exact (hA a a.2).2, ?_⟩
  constructor
  · rintro hlt ⟨-, hf0, hfi⟩
    obtain ⟨a', b', -, -, hva'⟩ := hfr f⁻¹ hfi
    have h := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UnitBallSubalgebra.seminorm_mul P (hsub hf) (hsub hfi)
    rw [mul_inv_cancel₀ hf0, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UnitBallSubalgebra.seminorm_one] at h
    have h1 : P.seminorm f⁻¹ ≤ 1 := by rw [hva']; exact (hA a' a'.2).2
    nlinarith [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UnitBallSubalgebra.seminorm_nonneg P f, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UnitBallSubalgebra.seminorm_nonneg P f⁻¹]
  · intro hn
    by_contra hge
    apply hn
    have ha' : a ∉ q := fun h => hge (by rw [hva]; exact (mem_centerPrime_iff a).1 h)
    have ha0 := coe_ne_zero_of_notMem ha'
    have hb0 := coe_ne_zero_of_notMem hb
    have hx : f = a / b := by rw [eq_div_iff hb0, e]
    refine ⟨hf, ?_, ?_⟩
    · rw [hx]; exact div_ne_zero ha0 hb0
    · rw [hx, inv_div, div_eq_mul_inv]
      exact Subalgebra.mul_mem _ (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ b.2) (inv_mem_localizationAt _ _ ha')

def IsSeparated (V : PointSpace Λ K) : Prop :=
  ∀ R ∈ V, ∀ R' ∈ V, ∀ B : Subalgebra Λ K, (∀ x : K, x ∈ B ∨ x⁻¹ ∈ B) → Dominates B R → Dominates B R' → R = R'

theorem isSeparated_of_subset_isNormalVariety {V W0 : PointSpace Λ K} (hVar : IsNormalVariety W0) (hVW : V ⊆ W0) : IsSeparated V :=
  fun R hR R' hR' B hB h1 h2 => hVar.2 R (hVW hR) R' (hVW hR') B hB h1 h2

theorem eq_of_isCenter_of_separated {V : PointSpace Λ K} (hV : IsSeparated V) {P : UntiltPoint Vp Λ K t} {R₁ R₂ : Subalgebra Λ K} (h1 : R₁ ∈ V)
    (h2 : R₂ ∈ V) (c1 : IsCenter P R₁) (c2 : IsCenter P R₂) : R₁ = R₂ := by
  obtain ⟨B, hB, hd⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UnitBallSubalgebra.exists_valuationSubalgebra_dominates_unitBallSubalgebra P
  exact hV R₁ h1 R₂ h2 B hB (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UnitBallSubalgebra.dominates_trans hd (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UnitBallSubalgebra.dominates_unitBallSubalgebra_of_isCenter c1))
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UnitBallSubalgebra.dominates_trans hd (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UnitBallSubalgebra.dominates_unitBallSubalgebra_of_isCenter c2))

theorem seminorm_le_of_mem_spanIn (P : UntiltPoint Vp Λ K t) {R : Subalgebra Λ K} (hR : IsCenter P R) {T : Set K} (hT : T ⊆ P.R)
    {M : ℝ} (hM : 0 ≤ M) (hTM : ∀ x ∈ T, P.seminorm x ≤ M) : ∀ x ∈ spanIn R T, x ∈ P.R ∧ P.seminorm x ≤ M := by
  intro x hx
  change x ∈ Submodule.span R T at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨hT hx, hTM x hx⟩
  | zero => exact ⟨P.R.zero_mem, by rw [seminorm_zero]; exact hM⟩
  | add x y _ _ hx hy =>
      exact ⟨P.R.add_mem hx.1 hy.1, (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UnitBallSubalgebra.seminorm_add_le_max P hx.1 hy.1).trans (max_le hx.2 hy.2)⟩
  | smul a x _ hx =>
      have ha : (a : K) ∈ P.R := hR.1 a.2
      rw [Subalgebra.smul_def, smul_eq_mul]
      refine ⟨P.R.mul_mem ha hx.1, ?_⟩
      rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UnitBallSubalgebra.seminorm_mul P ha hx.1]
      calc P.seminorm a * P.seminorm x ≤ 1 * M :=
            mul_le_mul (hR.2 _ a.2).1 hx.2 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UnitBallSubalgebra.seminorm_nonneg P x) zero_le_one
        _ = M := one_mul M

theorem untiltIdealNorm_nonneg (V : PointSpace Λ K) (I : IdealSheaf Λ K) (X : UntiltPoint Vp Λ K t) : 0 ≤ untiltIdealNorm V I X :=
  Real.sSup_nonneg (by rintro _ ⟨R, -, -, f, -, rfl⟩; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UnitBallSubalgebra.seminorm_nonneg X f)

theorem untiltIdealNorm_le_of_forall_generator_le {V : PointSpace Λ K} (hV : IsSeparated V) {I : IdealSheaf Λ K} {X : UntiltPoint Vp Λ K t}
    {R : Subalgebra Λ K} (hRV : R ∈ V) (hc : IsCenter X R) {G : Set K} (hGX : G ⊆ X.R)
    (hIdealEqSpan : I R = spanIn R G) {b : ℝ} (hb0 : 0 ≤ b) (hb : ∀ g ∈ G, X.seminorm g ≤ b) : untiltIdealNorm V I X ≤ b := by
  apply Real.sSup_le _ hb0
  rintro x ⟨R', hR', hc', f, hf, rfl⟩
  have e : R' = R := eq_of_isCenter_of_separated hV hR' hRV hc' hc
  rw [e, hIdealEqSpan] at hf
  exact (seminorm_le_of_mem_spanIn X hc hGX hb0 hb f hf).2

theorem seminorm_le_untiltIdealNorm {V : PointSpace Λ K} {I : IdealSheaf Λ K} (hsub : ∀ R ∈ V, I R ⊆ R) {X : UntiltPoint Vp Λ K t}
    {R : Subalgebra Λ K} (hRV : R ∈ V) (hc : IsCenter X R) {f : K} (hf : f ∈ I R) : X.seminorm f ≤ untiltIdealNorm V I X :=
  le_csSup ⟨1, by rintro x ⟨R', hR', hc', f', hf', rfl⟩; exact (hc'.2 f' (hsub R' hR' hf')).1⟩
    ⟨R, hRV, hc, f, hf, rfl⟩

theorem idealNorm_eq_of_inBall_of_separated (hAC : MonicPolynomialsHaveRoots Vp) {jF : ℕ} (F : EquivariantBoundaryVariety Λ K jF) {V : PointSpace Λ K} (hV : IsSeparated V)
    {I : IdealSheaf Λ K} (hI : IsCoherentIdeal V I) (hsub : ∀ R ∈ V, I R ⊆ R) (P : UntiltPoint Vp Λ K t) (r : ℝ)
    (hr1 : r ≤ 1) (hr : r < untiltIdealNorm V I P) (Q : UntiltPoint Vp Λ K t)
    (hB : InBall (p := p) (π := frameBoundaryIdeal F) (U := V) (AlgHom.id Λ K) P Q r.toNNReal true) :
    untiltIdealNorm V I Q = untiltIdealNorm V I P := by
  obtain ⟨c, jP, jQ, τP, τQ, hChartLiftP, hLQ, hIsNear, hdV⟩ := hB
  simp only [if_true] at hdV
  have hr0 : 0 ≤ r := by
    by_contra h0
    rw [Real.toNNReal_of_nonpos (le_of_lt (not_le.1 h0))] at hdV
    exact not_lt_zero hdV
  have hdr : (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp c.C jP jQ : ℝ) < r := by
    have h := NNReal.coe_lt_coe.2 hdV
    rwa [Real.coe_toNNReal _ hr0] at h
  have hd1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp c.C jP jQ < 1 := by
    have h := hdr.trans_le hr1
    exact_mod_cast h
  have hdP := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.liftEquationIsDistinguished_of_isDistinguishedSubTeichmuller (n := c.n) (S := c.S) (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isDistinguishedSubTeichmuller Vp) c.C jP τP hChartLiftP.2.1
  have hdQ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.liftEquationIsDistinguished_of_isDistinguishedSubTeichmuller (n := c.n) (S := c.S) (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isDistinguishedSubTeichmuller Vp) c.C jQ τQ hLQ.2.1
  have hSC' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear Vp c.C jQ jP := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.isNear_symm hdP hdQ hIsNear
  have hdsym : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp c.C jQ jP = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp c.C jP jQ :=
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.distIsSymmetricUltrametric Vp c.n c.S (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap (p := p) (O := O) c.n c.S) hAC c.C jP jQ jQ τP τQ τQ
      hChartLiftP.2.1 hLQ.2.1 hLQ.2.1 hIsNear hIsNear hd1 hd1).1
  have hd1' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp c.C jQ jP < 1 := hdsym ▸ hd1
  have hAP := seminorm_le_one_of_isChartLift hChartLiftP
  have hAQ := seminorm_le_one_of_isChartLift hLQ
  have hqeq : ∀ a : c.A, P.seminorm (a : K) < 1 ↔ Q.seminorm (a : K) < 1 := fun a => by
    constructor
    · intro h
      exact lt_of_le_of_lt (seminorm_le_max_chartDistance hAC c hChartLiftP hLQ hIsNear hd1 a) (max_lt h (by exact_mod_cast hd1))
    · intro h
      exact lt_of_le_of_lt (seminorm_le_max_chartDistance hAC c hLQ hChartLiftP hSC' hd1' a) (max_lt h (by exact_mod_cast hd1'))
  set R := localizationAt c.A (centerPrime P c.A hAP) with hRdef
  have hRA : R ∈ spec c.A := ⟨_, centerPrime_isPrime P c.A hAP, rfl⟩
  have hRV : R ∈ V := c.sub hRA
  have hcP : IsCenter P R := isCenter_localizationAt_centerPrime P c.A hAP
  have hqq : centerPrime P c.A hAP = centerPrime Q c.A hAQ := by ext a; exact hqeq a
  have hcQ : IsCenter Q R := by rw [hRdef, hqq]; exact isCenter_localizationAt_centerPrime Q c.A hAQ
  obtain ⟨G, -, hGA, -, hG⟩ := hI c.A c.chart c.sub
  have hGP : G ⊆ P.R := fun g hg => hcP.1 (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt c.A _ (hGA hg))
  have hGQ : G ⊆ Q.R := fun g hg => hcQ.1 (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt c.A _ (hGA hg))
  have hGI : ∀ g ∈ G, g ∈ I R := fun g hg => by rw [hG R hRA]; exact Submodule.subset_span hg
  set M := untiltIdealNorm V I P with hMdef
  set M' := untiltIdealNorm V I Q with hM'def
  have hM0 : 0 ≤ M := untiltIdealNorm_nonneg V I P
  have hM'0 : 0 ≤ M' := untiltIdealNorm_nonneg V I Q
  have hQP : ∀ g ∈ G, Q.seminorm g ≤ M := by
    intro g hg
    have h1 := seminorm_le_max_chartDistance hAC c hChartLiftP hLQ hIsNear hd1 ⟨g, hGA hg⟩
    have h2 : P.seminorm g ≤ M := seminorm_le_untiltIdealNorm hsub hRV hcP (hGI g hg)
    exact h1.trans (max_le h2 (hdr.trans hr).le)
  have hPQ : ∀ g ∈ G, P.seminorm g ≤ max M' (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp c.C jP jQ : ℝ) := by
    intro g hg
    have h1 := seminorm_le_max_chartDistance hAC c hLQ hChartLiftP hSC' hd1' ⟨g, hGA hg⟩
    rw [hdsym] at h1
    have h2 : Q.seminorm g ≤ M' := seminorm_le_untiltIdealNorm hsub hRV hcQ (hGI g hg)
    exact h1.trans (max_le_max h2 le_rfl)
  have hle1 : M' ≤ M := untiltIdealNorm_le_of_forall_generator_le hV hRV hcQ hGQ (hG R hRA) hM0 hQP
  have hle2 : M ≤ max M' (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp c.C jP jQ : ℝ) :=
    untiltIdealNorm_le_of_forall_generator_le hV hRV hcP hGP (hG R hRA) (le_max_of_le_left hM'0) hPQ
  apply le_antisymm hle1
  rcases le_max_iff.1 hle2 with h | h
  · exact h
  · exact absurd (h.trans_lt (hdr.trans hr)) (lt_irrefl _)

end JacobianNorm
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion
