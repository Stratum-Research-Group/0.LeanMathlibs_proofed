import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ClosedMoveUnitTwist
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormLaurent
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BallCenters
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.UntiltPointSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorFrames
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantMoves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartLiftNorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase (restrict)
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase boundaryTube)
universe u

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

theorem inv_mem_of_isCenter {Q : UntiltPoint V k K' t} {R : Subalgebra k K'} (hc : IsCenter Q R) {x : K'} (hx : x ∈ R)
    (h : ¬ Q.seminorm x < 1) : x⁻¹ ∈ R := by
  have : IsUnitIn R x := by
    by_contra hn
    exact h ((hc.2 x hx).2.2 hn)
  exact this.2.2
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] [FaithfulSMul k K] [FaithfulSMul k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

theorem exists_isCentredAt_restrict_le_comapBase (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hPF : ValuativePointProperties k) {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ} (X' : FrameOverBase F₀ l K')
    {Q : UntiltPoint V k K' t} {w' : LocalSeminorm k K'} (hQw : Q.LiesOver w') {R : Subalgebra k K'} (hR : R ∈ X'.F.X)
    (hc : IsCenter Q R) : ∃ R' ∈ F₀.X, (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.restrict w' : LocalSeminorm k K).IsCentredAt R' ∧ R' ≤ comapBase R := by
  obtain ⟨I, -, -, -, hopen⟩ := X'.exists_isOpenSubspace_normalizedBlowup
  obtain ⟨R₁, hR₁, -, -, -, -, -, -, hdom⟩ := hopen.1 hR
  obtain ⟨A, -, hAX, hR₁A⟩ := hR₁
  have hAR : ∀ a ∈ A, algebraMap K K' a ∈ R := fun a ha =>
    hdom.1 ((hB.spec_iff.1 hR₁A).2.1 (Algebra.subset_adjoin (Or.inl (Subalgebra.mem_map.2 ⟨a, ha, rfl⟩))))
  have hAw : A ≤ (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.restrict w' : LocalSeminorm k K).R := fun a ha => by
    show algebraMap K K' a ∈ w'.R
    rw [hQw.1]; exact hc.1 (hAR a ha)
  have hAv : ∀ f ∈ A, (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.restrict w' : LocalSeminorm k K).v f ≤ 1 := fun f hf => by
    show w'.v (algebraMap K K' f) ≤ 1
    rw [hQw.2]; exact (hc.2 _ (hAR f hf)).1
  obtain ⟨R', hR'A, hcen⟩ := hPF.cen_ex hAw hAv
  refine ⟨R', hAX hR'A, hcen, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallCenters.le_of_isLocalizationOf (hB.spec_iff.1 hR'A).2 (fun a ha => hAR a ha) ?_⟩
  intro b hb hu
  show algebraMap K K' b⁻¹ ∈ R
  rw [map_inv₀]
  refine inv_mem_of_isCenter hc (hAR b hb) ?_
  have h1 := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallCenters.not_toFun_lt_one_of_isUnitIn hcen hu
  have h2 : (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.restrict w' : LocalSeminorm k K).v b = Q.seminorm (algebraMap K K' b) := hQw.2 _
  rwa [h2] at h1

theorem untiltNorm_lt_one_iff {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (z : WittVector p O) :
    untiltNorm V ξ z < 1 ↔ V.v (z.coeff 0) < 1 := by
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  have h := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormLaurent.untiltNorm_eq_one_iff hN hξ z
  have h1 := (hN ξ hξ).2.2.2.2.2.1 z
  have h2 := V.le_one (z.coeff 0)
  constructor
  · intro hz; exact lt_of_le_of_ne h2 (fun he => (ne_of_lt hz) (h.2 he))
  · intro hz; exact lt_of_le_of_ne h1 (fun he => (ne_of_lt hz) (h.1 he))

theorem v_lt_one_of_v_sub_lt_one (x y : O) (hxy : V.v (y - x) < 1) (hx : V.v x < 1) : V.v y < 1 := by
  have := V.v.map_add (y - x) x
  rw [sub_add_cancel] at this
  exact lt_of_le_of_lt this (max_lt hxy hx)

theorem seminorm_eq_untiltNorm_of_isChartLift (hCy : UntiltFieldIsValued V) {π : IdealSheaf k K} {U : PointSpace k K} {c : ZariskiChart p π U} {ι : K →ₐ[k] K'}
    {P : UntiltPoint V k K' t} {j : c.S →+* WittVector p O} {τ : Fin c.n → O} (hl : IsChartLift c ι P j τ) (a : c.A) (s : c.S)
    (hs : Ideal.Quotient.mk _ s = c.fch.ι a) :
    P.seminorm (ι (a : K)) = (untiltNorm V P.ξ (j s) : ℝ) := by
  obtain ⟨h, hη⟩ := hl.2.2 a s hs
  unfold UntiltPoint.seminorm
  rw [dif_pos h, ← hη, (hCy P.ξ P.dist).2.2.2.2.2.1, (hCy P.ξ P.dist).1]

theorem v_coeff_zero_monomial_lt_one_of_isLift {n : ℕ} {S : Type u} [CommRing S] {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {j' : S →+* WittVector p O}
    {τ' : Fin n → O} (hQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j' τ') : V.v ((j' C.monomial).coeff 0) < 1 := by
  obtain ⟨ht, -, hlt⟩ := hQ
  have e : (j' C.monomial).coeff 0 = ∏ i, ((j' (C.coord i)).coeff 0) ^ C.α i := by
    rw [← WittVector.constantCoeff_apply]
    simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial, map_prod, map_pow, WittVector.constantCoeff_apply]
  rw [e, map_prod]
  refine lt_of_le_of_lt ?_ (by rw [map_prod] at hlt; exact hlt)
  refine Finset.prod_le_prod' (fun i _ => ?_)
  rw [map_pow, map_pow]
  by_cases hi : i ∈ C.xs
  · obtain ⟨w, -, hw⟩ := ht i hi
    refine pow_le_pow_left₀ zero_le ?_ _
    rw [hw, ← WittVector.constantCoeff_apply, map_mul, WittVector.constantCoeff_apply,
      WittVector.teichmuller_coeff_zero, map_mul]
    calc V.v (τ' i) * V.v (WittVector.constantCoeff w) ≤ V.v (τ' i) * 1 :=
          mul_le_mul_of_nonneg_left (V.le_one _) zero_le
      _ = V.v (τ' i) := mul_one _
  · rw [C.α_zero i hi, pow_zero, pow_zero]

theorem v_coeff_zero_sub_lt_one_of_isNear {n : ℕ} {S : Type u} [CommRing S] {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {j j' : S →+* WittVector p O}
    {τ' : Fin n → O} (hQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j' τ') (hn : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C j j') (s : S) :
    V.v ((j s - j' s).coeff 0) < 1 := by
  obtain ⟨ϖ, hϖ, h⟩ := hn
  have hs := h s
  simp only [RingHom.comp_apply] at hs
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hs
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [← map_mul, ← map_sub, eq_comm, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem] at hz
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 hz
  have e : j s - j' s = (-u) * j' (C.definingEquation p) - w * WittVector.teichmuller p ϖ := by
    linear_combination hu
  have hFF : V.v ((j' (C.definingEquation p)).coeff 0) < 1 := by
    have e2 : (j' (C.definingEquation p)).coeff 0 = - ((j' C.monomial).coeff 0 * (j' C.g).coeff 0) := by
      rw [← WittVector.constantCoeff_apply, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.definingEquation, map_sub, map_sub, map_natCast, map_natCast,
        map_mul, map_mul, CharP.cast_eq_zero, zero_sub, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply]
    rw [e2, Valuation.map_neg, map_mul]
    calc V.v ((j' C.monomial).coeff 0) * V.v ((j' C.g).coeff 0) ≤ V.v ((j' C.monomial).coeff 0) * 1 :=
          mul_le_mul_of_nonneg_left (V.le_one _) zero_le
      _ < 1 := by rw [mul_one]; exact v_coeff_zero_monomial_lt_one_of_isLift hQ
  rw [e, ← WittVector.constantCoeff_apply, map_sub, map_mul, map_mul, WittVector.constantCoeff_apply,
    WittVector.constantCoeff_apply, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply,
    WittVector.teichmuller_coeff_zero]
  refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
  · rw [map_mul]
    calc V.v ((-u).coeff 0) * V.v ((j' (C.definingEquation p)).coeff 0) ≤ 1 * V.v ((j' (C.definingEquation p)).coeff 0) :=
          mul_le_mul_of_nonneg_right (V.le_one _) zero_le
      _ < 1 := by rw [one_mul]; exact hFF
  · rw [map_mul]
    calc V.v (w.coeff 0) * V.v ϖ ≤ 1 * V.v ϖ := mul_le_mul_of_nonneg_right (V.le_one _) zero_le
      _ < 1 := by rw [one_mul]; exact hϖ

theorem exists_zariskiChart_lt_one_iff_of_inBall (hCy : UntiltFieldIsValued V) {F₀ : EquivariantBoundaryVariety k K 0} {P Q : UntiltPoint V k K' t} {r : NNReal}
    (hb : InBall (p := p) (π := F₀.π) (U := F₀.X) (IsScalarTower.toAlgHom k K K') P Q r false) :
    ∃ c : ZariskiChart p F₀.π F₀.X,
      (∀ a ∈ c.A, algebraMap K K' a ∈ P.R ∧ P.seminorm (algebraMap K K' a) ≤ 1) ∧
      (∀ a ∈ c.A, algebraMap K K' a ∈ Q.R ∧ Q.seminorm (algebraMap K K' a) ≤ 1) ∧
      ∀ a ∈ c.A, (P.seminorm (algebraMap K K' a) < 1 ↔ Q.seminorm (algebraMap K K' a) < 1) := by
  obtain ⟨c, j, j', τ, τ', hP, hQ, hnear, -⟩ := hb
  refine ⟨c, hP.1, hQ.1, fun a ha => ?_⟩
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (c.fch.ι ⟨a, ha⟩)
  have eP := seminorm_eq_untiltNorm_of_isChartLift hCy hP ⟨a, ha⟩ s hs
  have eQ := seminorm_eq_untiltNorm_of_isChartLift hCy hQ ⟨a, ha⟩ s hs
  have e1 : IsScalarTower.toAlgHom k K K' ((⟨a, ha⟩ : c.A) : K) = algebraMap K K' a := rfl
  rw [e1] at eP eQ
  rw [eP, eQ, NNReal.coe_lt_one, NNReal.coe_lt_one, untiltNorm_lt_one_iff P.dist, untiltNorm_lt_one_iff Q.dist]
  have h := v_coeff_zero_sub_lt_one_of_isNear hQ.2.1 hnear s
  rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply] at h
  constructor
  · intro hP'
    refine v_lt_one_of_v_sub_lt_one _ _ ?_ hP'
    rw [Valuation.map_sub_swap]; exact h
  · exact v_lt_one_of_v_sub_lt_one _ _ h
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] [FaithfulSMul k K] [FaithfulSMul k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

theorem exists_common_isCentredAt_restrict_of_inBall (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hPF : ValuativePointProperties k) (hCy : UntiltFieldIsValued V) {F₀ : EquivariantBoundaryVariety k K 0}
    {P Q : UntiltPoint V k K' t} {wP wQ : LocalSeminorm k K'} (hPw : P.LiesOver wP) (hQw : Q.LiesOver wQ) {r : NNReal}
    (hb : InBall (p := p) (π := F₀.π) (U := F₀.X) (IsScalarTower.toAlgHom k K K') P Q r false) :
    ∃ R' ∈ F₀.X, (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.restrict wP : LocalSeminorm k K).IsCentredAt R' ∧ (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.restrict wQ : LocalSeminorm k K).IsCentredAt R' := by
  obtain ⟨c, hPc, hQc, hiff⟩ := exists_zariskiChart_lt_one_iff_of_inBall hCy hb
  have hAP : c.A ≤ (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.restrict wP : LocalSeminorm k K).R := fun a ha => by
    show algebraMap K K' a ∈ wP.R
    rw [hPw.1]; exact (hPc a ha).1
  have hvP : ∀ f ∈ c.A, (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.restrict wP : LocalSeminorm k K).v f ≤ 1 := fun f hf => by
    show wP.v (algebraMap K K' f) ≤ 1
    rw [hPw.2]; exact (hPc f hf).2
  have hAQ : c.A ≤ (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.restrict wQ : LocalSeminorm k K).R := fun a ha => by
    show algebraMap K K' a ∈ wQ.R
    rw [hQw.1]; exact (hQc a ha).1
  have hvQ : ∀ f ∈ c.A, (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.restrict wQ : LocalSeminorm k K).v f ≤ 1 := fun f hf => by
    show wQ.v (algebraMap K K' f) ≤ 1
    rw [hQw.2]; exact (hQc f hf).2
  obtain ⟨RP, hRPA, hcP⟩ := hPF.cen_ex hAP hvP
  obtain ⟨RQ, hRQA, hcQ⟩ := hPF.cen_ex hAQ hvQ
  have key : ∀ b ∈ c.A, ((Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.restrict wP : LocalSeminorm k K).v b < 1 ↔ (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.restrict wQ : LocalSeminorm k K).v b < 1) := fun b hb => by
    show wP.v (algebraMap K K' b) < 1 ↔ wQ.v (algebraMap K K' b) < 1
    rw [hPw.2, hQw.2]; exact hiff b hb
  have hLocalizationP := (hB.spec_iff.1 hRPA).2
  have hLQ := (hB.spec_iff.1 hRQA).2
  have h1 : RP ≤ RQ := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallCenters.le_of_isLocalizationOf hLocalizationP hLQ.1 fun b hb hu =>
    (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallCenters.isUnitIn_of_isCenteredAt hcQ (hLQ.1 hb) fun h =>
      Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallCenters.not_toFun_lt_one_of_isUnitIn hcP hu ((key b hb).2 h)).2.2
  have h2 : RQ ≤ RP := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallCenters.le_of_isLocalizationOf hLQ hLocalizationP.1 fun b hb hu =>
    (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallCenters.isUnitIn_of_isCenteredAt hcP (hLocalizationP.1 hb) fun h =>
      Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallCenters.not_toFun_lt_one_of_isUnitIn hcQ hu ((key b hb).1 h)).2.2
  refine ⟨RP, c.sub hRPA, hcP, ?_⟩
  rw [le_antisymm h1 h2]; exact hcQ
end

variable (k : Type u) [CommRing k]

theorem existsBaseSubringRegularOnClosedMoves_of_chartAxioms [IsLocalRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hPF : ValuativePointProperties k) : GaussPointLaurentModel.ExistsBaseSubringRegularOnClosedMoves k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e mt s t φ hW hac hCy F₀ N l X' hbase hbig P hP
  classical
  obtain ⟨wP, hPw⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm k t K' p O V hCy P
  obtain ⟨-, -, ⟨RX, hRX, hcX⟩, -⟩ := hP
  obtain ⟨R₀, hR₀X, hc₀, -⟩ := exists_isCentredAt_restrict_le_comapBase hB hPF X' hPw hRX hcX
  refine ⟨R₀, ?_, ?_⟩
  · obtain ⟨⟨s, -, -, hs, hX⟩, -⟩ := F₀.var
    have hR₀X' := hR₀X
    rw [hX] at hR₀X'
    obtain ⟨A, hA, hR₀A⟩ := Set.mem_iUnion₂.1 hR₀X'
    intro x
    obtain ⟨a, ha, b, hb', hb0, rfl⟩ := (hs A hA).2.1 x
    have hle := (hB.spec_iff.1 hR₀A).2.1
    exact ⟨a, hle ha, b, hle hb', hb0, rfl⟩
  · intro a ha Q hQ R hR hc
    obtain ⟨wQ, hQw⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm k t K' p O V hCy Q
    obtain ⟨R', hR'X, hc', hR'R⟩ := exists_isCentredAt_restrict_le_comapBase hB hPF X' hQw hR hc
    obtain ⟨-, -, hball, -⟩ := hQ
    obtain ⟨R'', hR''X, hcP, hcQ⟩ := exists_common_isCentredAt_restrict_of_inBall hB hPF hCy hPw hQw hball
    have e1 : R₀ = R'' := hPF.cen_uniq F₀.var hR₀X hR''X hc₀ hcP
    have e2 : R' = R'' := hPF.cen_uniq F₀.var hR'X hR''X hc' hcQ
    have : a ∈ R' := by rw [e2, ← e1]; exact ha
    exact hR'R this

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartLiftNorm
