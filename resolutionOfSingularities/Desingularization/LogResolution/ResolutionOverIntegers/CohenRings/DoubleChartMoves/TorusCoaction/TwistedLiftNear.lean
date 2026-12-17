import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.MoveNormalFormOnChartData
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TwistedMoveLift
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase)

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.TwistedMoveLift in
theorem exists_twistedLift_near_of_isMove {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
    {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (hW : FrobeniusLiftBase Λ p κ red s t φ)
    (hBS : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated Λ) (hNV : NormalizedBlowupIsVariety Λ)
    {K K' : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
    [Algebra K K'] [IsScalarTower Λ K K'] {F₀ : InvertibleBoundaryVariety Λ K 0 p t} {N l : ℕ} {X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'} {V : PointSpace Λ K'}
    {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
    (hs : StandardPointConstructionHyp Λ p κ K K' F₀ N X' V O Vp) {r' : ℕ} {R : Subalgebra Λ K'} (D : LocalExpansionDataOnChartAt p F₀ N X' V Vp r' R)
    {P Q : UntiltPoint Vp Λ K' t} {jP : D.c.S →+* WittVector p O} {τP : Fin D.c.n → O} (hP : P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube X'.F V)
    (hChartLiftP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift D.c (AlgHom.id Λ K') P jP τP) (hM : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove (some N) X' P Q true) :
    ∃ (β : Fin D.cB.n → O) (c : Fin l → Oˣ), (∀ b, Vp.v (β b) < 1) ∧ (∀ i, Vp.v ((c i : O) - 1) < 1) ∧
    ∃ (Q₀ : UntiltPoint Vp Λ K' t) (jP' jQ₀ : D.c.S →+* WittVector p O) (τP' : Fin D.c.n → O),
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift D.c (AlgHom.id Λ K') Q jP' τP' ∧ Vp.v (∏ i, τP' i ^ D.c.C.α i) = Vp.v (∏ i, τP i ^ D.c.C.α i) ∧
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift D.c (AlgHom.id Λ K') Q₀ jQ₀ τP' ∧ Q₀.ξ = Q.ξ ∧
      (∀ u f, f ∈ X'.F.G.pc u → (f ∈ Q₀.R ↔ f ∈ Q.R)) ∧ (∀ u f, f ∈ X'.F.G.pc u → Q₀.seminorm f = Q.seminorm f) ∧
      (∀ u f, f ∈ X'.F.G.pc u → ∀ (h : f ∈ Q.R) (h₀ : f ∈ Q₀.R) (x : WittVector p O),
        Q.η ⟨f, h⟩ = algebraMap (UntiltRing Vp Q.ξ) (UntiltField Vp Q.ξ) (Ideal.Quotient.mk _ x) →
        Q₀.η ⟨f, h₀⟩ = algebraMap (UntiltRing Vp Q₀.ξ) (UntiltField Vp Q₀.ξ)
          (Ideal.Quotient.mk _ ((teichmullerCharacter p (fun k => (c k)⁻¹) u : WittVector p O) * x))) ∧
      (∀ (jβ : D.cB.S →+* WittVector p O) (jQ₁ : D.c.S →+* WittVector p O) (τQ₁ : Fin D.c.n → O),
        IsMoveLift Vp D.cB.C N (jP.comp D.B.L.Φ) β jβ → IsDistinguished Vp (jβ (D.cB.C.definingEquation p)) → IsLift Vp D.c.C jQ₁ τQ₁ →
        IsSimilar Vp D.cB.C N jβ (jQ₁.comp D.B.L.Φ) (fun a => jP (D.B.v a)) (fun a => jQ₁ (D.B.v a))
          (Vp.v (∏ i, τP i ^ D.c.C.α i)) →
        IsNear Vp D.c.C jQ₀ jQ₁ ∧ chartDistance Vp D.c.C jQ₀ jQ₁ ≤ Vp.v (∏ i, τP i ^ D.c.C.α i)) := by
  have hN : 1 ≤ N := hs.1
  have hAC : MonicPolynomialsHaveRoots Vp := hs.2.1
  have hStd : StandingHypotheses p F₀ X' V Vp N := hs.2.2.1
  have hC : UntiltFieldIsValued Vp := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp
  obtain ⟨W, ⟨J, hJ, hWJ⟩, hVW⟩ := hStd.2.2.2
  have hWv : IsNormalVariety W := by
    rw [hWJ]; exact (hNV K' l X'.F X'.F.X J X'.F.var X'.F.inv hJ.1 hJ.2.1).1
  have hVn : V ⊆ normalizedBlowup X'.F.X J := hWJ ▸ hVW.1
  obtain ⟨hQV, jQ, τQ, hLQ, hτ⟩ := mem_untiltTube_and_exists_isChartLift_of_isMove hC hAC hStd hWv hVW.1 D.c hP hChartLiftP hM
  obtain ⟨-, -, hball, htilt⟩ := hM
  choose vb cr htP htQ hcr using htilt
  have hcr' : ∀ i, Vp.v (cr i - 1) < 1 := fun i => by simpa using hcr i
  have hcu : ∀ i, IsUnit (cr i) := fun i => Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.isUnit_of_v_eq_one Vp (v_eq_one_of_v_sub_one_lt_one Vp (hcr' i))
  let cu : Fin l → Oˣ := fun i => (hcu i).unit
  let γ : Fin l → Oˣ := fun i => (cu i)⁻¹
  have hγc : ∀ i, (γ i : O) * cr i = 1 := fun i => IsUnit.val_inv_mul (hcu i)
  have hγ : ∀ i, Vp.v ((γ i : O) - 1) < 1 := by
    intro i
    have e : (γ i : O) - 1 = (γ i : O) * (1 - cr i) := by rw [mul_sub, mul_one, hγc]
    rw [e, map_mul, Valuation.map_sub_swap]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (Vp.le_one _)) (hcr' i)
  obtain ⟨Q₀, hξ0, -, -, -, hhom⟩ := existsTwistedUntiltPointOfStandingHyp Λ p κ red s t φ hW K K' F₀ N X' V O Vp hs Q γ hQV.1 hγ
  obtain ⟨jQ₀, hjc, hLjc⟩ := exists_twisted_isLift D.𝒢
    (fun i => Units.map (WittVector.teichmuller p : O →* WittVector p O) (γ i)) hLQ.2.1
  have hjc' : ∀ u s, s ∈ D.𝒢.𝒜 u → jQ₀ s = (teichmullerCharacter p γ u : WittVector p O) * jQ s := hjc
  have hLQ₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift D.c (AlgHom.id Λ K') Q₀ jQ₀ τQ :=
    isChartLift_of_twisted_isLift D.c X'.F.G D.inv D.𝒢 D.hσ hC hξ0 γ (fun u f hf => (hhom u f hf).1) (fun u f hf => (hhom u f hf).2.1)
      (fun u f hf h h₀ x e => ((hhom u f hf).2.2 h h₀ x).1 e) hLQ hjc' hLjc
  have htQ₀ : ∀ a, IsTiltAt Q₀ (X'.v a) (vb a) := by
    intro a
    obtain ⟨h, e⟩ := htQ a
    have hdv := X'.degv a
    have h₀ := (hhom _ _ hdv).1.2 h
    refine ⟨h₀, ?_⟩
    rw [((hhom _ _ hdv).2.2 h h₀ _).1 e, teichmullerCharacter_single, ← map_mul]
    congr 3
    linear_combination (vb a) * hγc a
  have hBaseChartLift := isChartLift_baseChart_comp D hChartLiftP
  have hLQB := isChartLift_baseChart_comp D hLQ
  have hu := untiltIdealNorm_le_of_isChartLift hC X'.F hVn D.c hChartLiftP
  have hu0 : 0 ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm X'.F.X X'.F.π P := Real.sSup_nonneg fun x ⟨R, _, hc, f, hf, ht⟩ => by
    rw [ht]; exact LiftSpecialization.seminorm_nonneg hC P f
  have hπ1 : Vp.v (∏ i, τP i ^ D.c.C.α i) < 1 := hChartLiftP.2.1.2.2
  have hrle : Real.toNNReal (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm X'.F.X X'.F.π P ^ N) ≤ Vp.v (∏ i, τP i ^ D.c.C.α i) ^ N := by
    rw [Real.toNNReal_le_iff_le_coe]; push_cast; exact pow_le_pow_left₀ hu0 hu N
  obtain ⟨j', τ', hLQ', hsc', hd'⟩ := hBS K K' p O Vp hAC hC F₀.π F₀.X
    (fun R hR R' hR' O hO d d' => F₀.var.2 R hR R' hR' O hO d d') (IsScalarTower.toAlgHom Λ K K') D.cB P Q
    (jP.comp D.B.L.Φ) _ _ true hBaseChartLift (hrle.trans (pow_le_one₀ zero_le hπ1.le)) (by simp) hball
  rw [if_pos rfl] at hd'
  have hspQ' : Ideal.span {(jQ.comp D.B.L.Φ) (D.cB.C.definingEquation p)} = Ideal.span {j' (D.cB.C.definingEquation p)} := by
    rw [span_definingEquation_eq_span_untiltGenerator hC hLQB, span_definingEquation_eq_span_untiltGenerator hC hLQ']
  have hdiff : ∀ s, (jQ.comp D.B.L.Φ) s - j' s ∈ Ideal.span {j' (D.cB.C.definingEquation p)} := fun s => by
    rw [span_definingEquation_eq_span_untiltGenerator hC hLQ']; exact sub_mem_span_untiltGenerator_of_isChartLift hC hLQ' hLQB s
  have hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear Vp D.cB.C (jP.comp D.B.L.Φ) (jQ.comp D.B.L.Φ) :=
    ClosedMoveSupremum.isNear_trans hsc' (isNear_of_sub_mem_span_definingEquation Vp fun s => by rw [span_definingEquation_eq_span_untiltGenerator hC hLQB]; exact sub_mem_span_untiltGenerator_of_isChartLift hC hLQ' hLQB s)
  have hdlt : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp D.cB.C (jP.comp D.B.L.Φ) (jQ.comp D.B.L.Φ) <
      Vp.v (∏ i, (fun i => ∏ l, τP l ^ D.B.L.a i l) i ^ D.cB.C.α i) ^ N := by
    rw [chartDistance_congr_right Vp D.cB.C hLQ'.2.1 hspQ' hdiff, v_prod_baseLogLift_exponent_eq Vp D.B hChartLiftP.2.1]
    exact lt_of_lt_of_le hd' hrle
  obtain ⟨β, hβ, j'', hmv'', hrel''⟩ := nearPointIsMove Vp D.cB.n D.cB.S hAC D.cB.C N (jP.comp D.B.L.Φ)
    (jQ.comp D.B.L.Φ) _ _ hN hBaseChartLift.2.1 hLQB.2.1 hsc hdlt
  refine ⟨β, cu, hβ, fun i => hcr' i, Q₀, jQ, jQ₀, τQ, hLQ, hτ, hLQ₀, hξ0, fun u f hf => (hhom u f hf).1,
    fun u f hf => (hhom u f hf).2.1, fun u f hf h h₀ x e => ((hhom u f hf).2.2 h h₀ x).1 e, ?_⟩
  intro jβ jQ₁ τQ₁ hmv hdist hL₁ hS₁
  have hrel : ∀ i, jβ (D.cB.C.coord i) - (jQ.comp D.B.L.Φ) (D.cB.C.coord i) ∈ Ideal.span {Q.ξ} := by
    intro i
    rw [hmv.2 i, ← hmv''.2 i, ← span_definingEquation_eq_span_untiltGenerator hC hLQB]
    exact hrel'' _
  have hLB₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift D.cB (IsScalarTower.toAlgHom Λ K K') Q (jQ₀.comp D.B.L.Φ) _ :=
    isChartLift_base_of_twist (X' := X') γ hhom (isChartLift_baseChart_comp D hLQ₀)
  have htw : ∀ sB, jQ₀ (D.B.L.Φ sB) - jQ (D.B.L.Φ sB) ∈ Ideal.span {Q.ξ} := fun sB => by
    have := sub_mem_span_untiltGenerator_of_isChartLift hC hLQB hLB₀ sB
    rwa [RingHom.comp_apply, RingHom.comp_apply] at this
  have hS := isSimilar_twisted_of_isMoveLift hC D hChartLiftP hLQ hLQ₀ hτ hξ0
    htw vb htP htQ₀ hmv hsc
    (isLift_of_isMoveLift Vp D.cB.C hN hBaseChartLift.2.1 (fun b => (hβ b).le) hmv) hrel
  exact isNear_and_chartDistance_le_of_isSimilar hAC hN D hChartLiftP hLQ₀ hτ (fun b => (hβ b).le) hmv hS hL₁ hS₁
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TwistedMoveLift
