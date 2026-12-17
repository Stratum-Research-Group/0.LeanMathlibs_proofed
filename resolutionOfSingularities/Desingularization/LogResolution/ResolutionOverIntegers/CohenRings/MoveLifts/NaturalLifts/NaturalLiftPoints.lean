import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.NaturalLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.AwayRingHomExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MoveLiftExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltBallProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.TeichmullerUntiltRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.WittChartLifts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.NearnessViaTeichmullerSpan
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

namespace NaturalChartPoints

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem isUnit_of_isUnit_mk_theta (V : PerfectCompleteValuation p O) {ϖ : O} (hϖ : V.v ϖ < 1) (x : WittVector p O)
    (h : IsUnit (Ideal.Quotient.mk (Ideal.span {ϖ}) (WittVector.constantCoeff x))) : IsUnit x := by
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (h.unit⁻¹ : (O ⧸ Ideal.span {ϖ})ˣ).val
  have h1 : Ideal.Quotient.mk (Ideal.span {ϖ}) (WittVector.constantCoeff x * y) =
      Ideal.Quotient.mk _ 1 := by
    rw [map_mul, hy, map_one]; exact h.mul_val_inv
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 h1)
  have hv : V.v (WittVector.constantCoeff x * y) = 1 := by
    have e : WittVector.constantCoeff x * y = 1 + z * ϖ := by rw [hz]; ring
    have hlt : V.v (z * ϖ) < V.v 1 := by
      rw [map_one, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (V.le_one z)) hϖ
    rw [e, add_comm, Valuation.map_add_eq_of_lt_right _ hlt, map_one]
  have hx1 : V.v (WittVector.constantCoeff x) = 1 := by
    rw [map_mul] at hv
    apply le_antisymm (V.le_one _)
    calc (1 : ℝ≥0) = V.v (WittVector.constantCoeff x) * V.v y := hv.symm
      _ ≤ V.v (WittVector.constantCoeff x) * 1 := by gcongr; exact V.le_one y
      _ = V.v (WittVector.constantCoeff x) := mul_one _
  rw [UntiltNormalForm.isUnit_iff_isUnit_coeff_zero]
  rw [WittVector.constantCoeff_apply] at hx1
  exact isUnit_of_dvd_one (V.dvd_of_le 1 _ (by rw [hx1, map_one]))

theorem untiltNorm_eq_zero_of_mem_span (V : PerfectCompleteValuation p O) {ξ x : WittVector p O} (h : x ∈ Ideal.span {ξ}) :
    untiltNorm V ξ x = 0 := by
  apply le_antisymm _ zero_le
  refine csInf_le (OrderBot.bddBelow _) ⟨0, ?_, map_zero _⟩
  show x ∈ Ideal.span ({WittVector.teichmuller p 0, ξ} : Set (WittVector p O))
  exact Ideal.span_mono (by simp) h

end NaturalChartPoints

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal

universe u w w'

theorem pointsOfNaturalLiftOfBaseInvariant {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (V : PerfectCompleteValuation p O) (n nB l r' : ℕ) (S : Type w) [CommRing S] (SB : Type w') [CommRing SB] :
    PointsOfNaturalLiftOfBaseInvariant V n nB l r' S SB := by
  intro hAC C CB B N S₁ _ G τL hN hTau hFix hPts _ j τ₀ ξ ξe β ρ ρB hj hAdm _ hβ hRed hOm jβ hjβ hDβ
  have hvW : V.v (admissibleMonomial C ξ) = V.v (∏ i, τ₀ i ^ C.α i) := by
    simp only [admissibleMonomial, map_prod, map_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ C.xs
    · rw [hAdm i hi]
    · rw [C.α_zero i hi, pow_zero, pow_zero]
  have hW1 : V.v (admissibleMonomial C ξ) < 1 := hvW ▸ hj.2.2
  let θb : WittVector p O →+* O ⧸ Ideal.span {(admissibleMonomial C ξ)} :=
    (Ideal.Quotient.mk _).comp WittVector.constantCoeff
  have hθb : ∀ x, θb x = Ideal.Quotient.mk _ (WittVector.constantCoeff x) := fun _ => rfl
  have hθx : θb (j (∏ i, C.coord i ^ C.α i)) = 0 := by
    obtain ⟨W, hW⟩ := MoveLiftExists.exists_unit_map_monomial_pow_eq_teichmuller_mul V C 1 j τ₀ hj
    have e1 : (∏ i, C.coord i ^ (1 * C.α i)) = ∏ i, C.coord i ^ C.α i := by simp
    rw [e1, pow_one] at hW
    rw [hW, map_mul, hθb (WittVector.teichmuller p _), WittVector.constantCoeff_apply,
      WittVector.teichmuller_coeff_zero, Ideal.Quotient.eq_zero_iff_mem.2, zero_mul]
    exact Ideal.mem_span_singleton.2 (V.dvd_of_le _ _ (le_of_eq hvW.symm))
  have hp0 : ((p : ℕ) : O ⧸ Ideal.span {admissibleMonomial C ξ}) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {admissibleMonomial C ξ})), CharP.cast_eq_zero, map_zero]
  have hS1 : ∀ x : QuotientPMonomial p C, algebraMap (QuotientPMonomial p C) (TorsorCoordRing p C r') x =
      algebraMap _ _ (MvPolynomial.C x : MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p C)) := fun x => by
    rw [IsScalarTower.algebraMap_apply (QuotientPMonomial p C) (MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p C)) (TorsorCoordRing p C r')]; rfl
  let f₁ : MvPolynomial (Fin nB) (QuotientPMonomial p C) →+* Localization.Away τL.h :=
    (algebraMap (MvPolynomial (Fin nB) (TorsorCoordRing p C r')) (Localization.Away τL.h)).comp
      (MvPolynomial.map (algebraMap (QuotientPMonomial p C) (TorsorCoordRing p C r')))
  have hf₁ : IsUnit (f₁ G.h₀) := by
    exact IsLocalization.map_units (Localization.Away τL.h)
      (⟨MvPolynomial.map _ G.h₀, by rw [← hTau.1]; exact Submonoid.mem_powers _⟩ :
        Submonoid.powers τL.h)
  let κ : Localization.Away G.h₀ →+* Localization.Away τL.h := IsLocalization.Away.lift G.h₀ hf₁
  have hκ : ∀ z, κ (algebraMap _ _ z) = f₁ z := fun z => IsLocalization.Away.lift_eq G.h₀ hf₁ z
  have hTS := hTau.2 (Localization.Away τL.h) (RingHom.id _) κ (fun z => (hκ z).symm)
  let q : S₁ →+* G.O' := G.φ.comp (Ideal.Quotient.mk (Ideal.span {G.FFn}))
  let μ : G.O' →+* Localization.Away G.h₀ :=
    G.modπ.toRingHom.comp (Ideal.Quotient.mk _)
  let χ' := (ρB.comp κ).comp μ
  have hχ'def : ∀ x, χ' x = ρB (κ (G.modπ (Ideal.Quotient.mk _ x))) := fun _ => rfl
  have hqdef : ∀ z, q z = G.φ (Ideal.Quotient.mk (Ideal.span {G.FFn}) z) :=
    fun _ => rfl
  have hf₁def : ∀ z, f₁ z = algebraMap (MvPolynomial (Fin nB) (TorsorCoordRing p C r')) (Localization.Away τL.h)
      (MvPolynomial.map (algebraMap (QuotientPMonomial p C) (TorsorCoordRing p C r')) z) := fun _ => rfl
  have hχι : ∀ s, χ' (q (G.ι₁ s)) = θb (j s) := by
    intro s
    rw [hχ'def, hqdef, G.hmod_s, hκ, hf₁def, MvPolynomial.map_C, hOm.1, hS1, hRed.1, hθb]
  have hχb : ∀ i, χ' (q (G.bv i)) = Ideal.Quotient.mk _ (β i) := by
    intro i
    rw [hχ'def, hqdef, G.hmod_b, hκ, hf₁def, MvPolynomial.map_X, hOm.2]
  obtain ⟨J, hJι, hJb, hJd, hJψ⟩ := hPts hAC hN j τ₀ β hj (GaussNormBallPoints.liftEquationIsDistinguished V n S C j τ₀ hj) hβ
  have hJι' : ∀ s, J (G.ι₁ s) = j s := fun s => RingHom.congr_fun hJι s
  have hagree : ∀ z, θb (J z) = χ' (q z) := by
    intro z
    have hpoly : (θb.comp J).comp (MvPolynomial.eval₂Hom G.ι₁ G.bv) =
        (χ'.comp q).comp (MvPolynomial.eval₂Hom G.ι₁ G.bv) := by
      apply MvPolynomial.ringHom_ext
      · intro s
        simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
        rw [hJι', hχι]
      · intro i
        simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
        rw [hJb, hχb, hθb, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
    obtain ⟨y, hy⟩ := G.c3 1 z
    rw [pow_one] at hy
    have hker : Ideal.span {(p : S₁), G.ι₁ C.monomial} ≤
        RingHom.ker (θb.comp J) ⊓ RingHom.ker (χ'.comp q) := by
      rw [Ideal.span_le]
      rintro _ (rfl | rfl)
      · exact ⟨(map_natCast (θb.comp J) p).trans hp0, (map_natCast (χ'.comp q) p).trans hp0⟩
      · exact ⟨show θb (J _) = 0 by rw [hJι']; exact hθx, show χ' (q _) = 0 by rw [hχι]; exact hθx⟩
    have h1 := (Ideal.mem_inf.1 (hker hy)).1
    have h2 := (Ideal.mem_inf.1 (hker hy)).2
    rw [RingHom.mem_ker] at h1 h2
    have e := RingHom.congr_fun hpoly y
    simp only [RingHom.comp_apply, map_sub] at h1 h2 e
    linear_combination h1 - h2 + e
  have hJg : IsUnit (J G.g) := by
    apply NaturalChartPoints.isUnit_of_isUnit_mk_theta V hW1
    rw [← hθb, hagree, hqdef]
    exact G.loc.unit.map χ'
  set ξ'' := J G.FFn with hξ''
  let η₁ : S₁ ⧸ Ideal.span {G.FFn} →+* UntiltRing V ξ'' :=
    Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp J) (fun a ha => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      rw [RingHom.comp_apply, map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
  have hη₁u : IsUnit (η₁ (Ideal.Quotient.mk _ G.g)) := hJg.map (Ideal.Quotient.mk (Ideal.span {ξ''}))
  obtain ⟨a, w, ha, hw, hξeq⟩ := id hJd
  obtain ⟨ϖ', hϖ'0, hϖ'1, hda, hdπ⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.exists_common_divisor_valuation_lt_one V a _ ha hj.2.2
  have hξJ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.mem_span_p_teichmuller_of_eq_add_mul hξeq hda
  have hpm : ∀ c : O, c ∣ a → (p : WittVector p O) ∈
      Ideal.span ({WittVector.teichmuller p c, ξ''} : Set (WittVector p O)) := by
    rintro c ⟨d, hd⟩
    obtain ⟨w', hw'⟩ := hw.exists_right_inv
    refine Ideal.mem_span_pair.2 ⟨-(WittVector.teichmuller p d * w'), w', ?_⟩
    rw [hξeq, hd, map_mul]; linear_combination (p : WittVector p O) * hw'
  have hmk : ∀ (c : O) (x : WittVector p O),
      x ∈ Ideal.span ({WittVector.teichmuller p c, ξ''} : Set (WittVector p O)) →
      Ideal.Quotient.mk (Ideal.span {ξ''}) x ∈
        Ideal.span {Ideal.Quotient.mk (Ideal.span {ξ''}) (WittVector.teichmuller p c)} :=
    fun c x hx => by
      obtain ⟨r, e, rfl⟩ := Ideal.mem_span_pair.1 hx
      rw [map_add, map_mul, map_mul,
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self ξ''), mul_zero, add_zero]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  haveI := UntiltPointConstruction.untiltRing_isAdicComplete V (ChartDistanceProperties.untiltNormIsValuation V) (wittIsAdicComplete V) hJd ϖ' hϖ'0 hϖ'1
  obtain ⟨η', hη'φ⟩ := G.loc.exists_comp_eq_of_isUnit
    (Ideal.span {Ideal.Quotient.mk (Ideal.span {ξ''}) (WittVector.teichmuller p ϖ')})
    η₁ hη₁u (by
      rw [adicIdeal, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, rfl | rfl, rfl⟩
      · rw [map_natCast, ← map_natCast (Ideal.Quotient.mk (Ideal.span {ξ''}))]
        exact hmk _ _ (hpm _ hda)
      · show Ideal.Quotient.mk _ (J (G.ι₁ _)) ∈ _
        obtain ⟨W, hW⟩ := MoveLiftExists.exists_unit_map_monomial_pow_eq_teichmuller_mul V C 1 j τ₀ hj
        obtain ⟨d, hd⟩ := hdπ
        simp only [one_mul, pow_one] at hW
        rw [hJι', StrictLogChart.monomial, hW, hd, map_mul (WittVector.teichmuller p), mul_assoc]
        exact hmk _ _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))))
  have hη' : ∀ z, η' (q z) = Ideal.Quotient.mk _ (J z) :=
    fun z => RingHom.congr_fun hη'φ (Ideal.Quotient.mk _ z)
  have hθξ : θb ξ'' = 0 := by
    rw [hξ'', hagree, hqdef, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _),
      map_zero, map_zero]
  let θb' : UntiltRing V ξ'' →+* O ⧸ Ideal.span {admissibleMonomial C ξ} := Ideal.Quotient.lift _ θb (fun a ha => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      rw [map_mul, hθξ, mul_zero])
  have hθb' : ∀ x, θb' (Ideal.Quotient.mk _ x) = θb x := fun _ => rfl
  have hχ'η : χ' = θb'.comp η' := by
    refine G.loc.ringHom_ext (fun r => ?_) fun x hx => ?_
    · obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective r
      have e1 : χ' (q z) = θb' (η' (q z)) := by rw [hη', hθb', hagree]
      exact e1
    · refine (Ideal.span_le.2 ?_ : adicIdeal p G.toNaturalPolydiscAlgebra ≤ RingHom.ker (χ'.comp G.φ)) hx
      rintro _ (rfl | rfl)
      · exact (map_natCast (χ'.comp G.φ) p).trans hp0
      · exact (hχι _).trans hθx
  have hU : ∀ i, ∃ U : WittVector p O, Ideal.Quotient.mk (Ideal.span {ξ''}) U = η' (G.u i) :=
    fun i => Ideal.Quotient.mk_surjective _
  choose U hUe using hU
  have hUθ : ∀ i, χ' (G.u i) = θb (U i) := fun i => by
    rw [hχ'η, RingHom.comp_apply, ← hUe, hθb']
  have hUunit : ∀ i ∈ C.xs, IsUnit (U i) := fun i hi => by
    apply NaturalChartPoints.isUnit_of_isUnit_mk_theta V hW1
    rw [← hθb, ← hUθ]
    exact ((G.hu i hi).1).map χ'
  let η := η'.comp G.tS
  have hηdef : ∀ s, η s = η' (G.tS s) := fun _ => rfl
  have hηt : ∀ i ∈ C.xs, η (C.coord i) = Ideal.Quotient.mk _ (j (C.coord i) * U i) := fun i hi => by
    rw [hηdef, (G.hu i hi).2, map_mul, ← hqdef, hη', hJι', ← hUe, map_mul]
  have hτ : ∀ i, ∃ x : WittVector p O, Ideal.Quotient.mk (Ideal.span {ξ''}) x = η (C.coord i) ∧
      (i ∈ C.xs → x = j (C.coord i) * U i) := by
    intro i
    by_cases hi : i ∈ C.xs
    · exact ⟨_, (hηt i hi).symm, fun _ => rfl⟩
    · obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (η (C.coord i))
      exact ⟨x, hx, fun h => absurd h hi⟩
  choose X hXη hXt using hτ
  have T0 := FormallyEtaleTargets.formalEtaleTarget_wittVector V hJd ϖ' 0 hϖ'0 hϖ'1 (by
    rw [FormallyEtaleTargets.span_teichmuller_zero_pair_eq, Ideal.span_singleton_le_iff_mem]; exact hξJ)
  rw [FormallyEtaleTargets.span_teichmuller_zero_pair_eq] at T0
  obtain ⟨jQ, hjQ⟩ := (PBasisExpansionLifting.formallyEtaleAdicLifting.{u, w} p Fact.out S n (fun i => C.τ (MvPolynomial.X i)) C.fpair
    _ _ T0.1 T0.2.1 T0.2.2.1 _ T0.2.2.2.1 T0.2.2.2.2).2 ⟨(η, X), hXη⟩
  have hjQη : ∀ s, Ideal.Quotient.mk (Ideal.span {ξ''}) (jQ s) = η s := fun s =>
    RingHom.congr_fun (congrArg (fun q => q.1.1) hjQ) s
  have hjQt : ∀ i, jQ (C.coord i) = X i := fun i => congrArg (fun q => q.1.2 i) hjQ
  have hLQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C jQ τ₀ := by
    refine ⟨fun i hi => ?_, hj.2⟩
    obtain ⟨w₀, hw₀, he⟩ := hj.1 i hi
    exact ⟨w₀ * U i, hw₀.mul (hUunit i hi), by rw [hjQt, hXt i hi, he, mul_assoc]⟩
  have hUN := ChartDistanceProperties.untiltNormIsValuation V
  have hJ1 : ∀ sB, jQ (B.L.Φ sB) - J (G.ψ sB) ∈ Ideal.span {ξ''} := fun sB => by
    rw [← Ideal.Quotient.eq, hjQη, hηdef, G.htΦ, ← hqdef, hη']
  have hEU := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartMapEqOfCongrTeichmuller V nB SB CB ξ'' ((Ideal.Quotient.mk _).comp jβ)
    ((Ideal.Quotient.mk _).comp (J.comp G.ψ)) hJd
    (fun i => by
      change Ideal.Quotient.mk _ (jβ (CB.coord i)) = Ideal.Quotient.mk _ ((J.comp G.ψ) (CB.coord i))
      rw [hjβ.2 i, hJψ.2 i])
    (by
      obtain ⟨ϖ₁, h1, s1⟩ := UntiltNormEstimates.exists_sub_mem_span_of_isNear hjβ.1
      obtain ⟨ϖ₂, h2, s2⟩ := UntiltNormEstimates.exists_sub_mem_span_of_isNear hJψ.1
      obtain ⟨a₁, w₁, ha₁, -, e₁⟩ := hDβ
      obtain ⟨c₁, -, hc₁, d1, d2⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.exists_common_divisor_valuation_lt_one V ϖ₁ ϖ₂ h1 h2
      obtain ⟨c₂, -, hc₂, d3, d4⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.exists_common_divisor_valuation_lt_one V a₁ a ha₁ ha
      obtain ⟨c, -, hc, d5, d6⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.exists_common_divisor_valuation_lt_one V c₁ c₂ hc₁ hc₂
      have tm : ∀ x : O, c ∣ x → WittVector.teichmuller p x ∈
          Ideal.span ({WittVector.teichmuller p c, ξ''} : Set (WittVector p O)) := by
        rintro _ ⟨d, rfl⟩
        rw [map_mul]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
      obtain ⟨v₀, -, hv₀⟩ := G.exists_isUnit_baseMap_eq_mul
      refine ⟨c, hc, fun s => ?_⟩
      rw [RingHom.comp_apply, RingHom.comp_apply, ← map_sub]
      refine hmk _ _ ?_
      rw [show jβ s - (J.comp G.ψ) s =
        (jβ s - (j.comp B.L.Φ) s) - ((J.comp G.ψ) s - (j.comp B.L.Φ) s) by ring]
      refine Ideal.sub_mem _ ((Ideal.span_le.2 ?_) (s1 s)) ((Ideal.span_le.2 ?_) (s2 s))
      · rintro _ (rfl | rfl)
        · exact tm _ (d5.trans d1)
        · rw [e₁]
          exact Ideal.add_mem _ (tm _ (d6.trans d3))
            (Ideal.mul_mem_right _ _ (hpm _ (d6.trans d4)))
      · rintro _ (rfl | rfl)
        · exact tm _ (d5.trans d2)
        · rw [RingHom.comp_apply, hv₀, map_mul]
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp [hξ''])))
  have hJ2 : ∀ sB, jβ sB - J (G.ψ sB) ∈ Ideal.span {ξ''} := fun sB =>
    Ideal.Quotient.eq.1 (RingHom.congr_fun hEU sB)
  have hJ3 : ∀ a, jQ (B.v a) - j (B.v a) ∈ Ideal.span {ξ''} := fun a => by
    rw [← Ideal.Quotient.eq, hjQη, hηdef, G.htv, ← hqdef, hη', hJι']
  have hFFQ : jQ (C.definingEquation p) ∈ Ideal.span {ξ''} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hjQη, hηdef, G.lift_equation, map_zero]
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hFFQ
  have hcu := isUnitOfDistinguishedDvd V ξ'' (jQ (C.definingEquation p)) c hJd (GaussNormBallPoints.liftEquationIsDistinguished V n S C jQ τ₀ hLQ)
    (by rw [← hc, mul_comm])
  have hΦFF : (jQ.comp B.L.Φ) (CB.definingEquation p) = ξ'' * (c * jQ B.L.v) := by
    rw [RingHom.comp_apply, B.L.map_equation_eq_unit_mul, map_mul, ← hc]; ring
  have hsub : ∀ x, x ∈ Ideal.span {ξ''} → x ∈ Ideal.span {(jQ.comp B.L.Φ) (CB.definingEquation p)} :=
    fun x hx => by
      rw [hΦFF, Ideal.span_singleton_mul_right_unit (hcu.mul (B.L.v_unit.map jQ))]; exact hx
  refine ⟨jQ, τ₀, hLQ, ⟨UntiltNormEstimates.isNear_of_sub_mem_span 0 (by rw [map_zero]; exact zero_lt_one) fun sB => ?_, ?_,
    fun a => ?_⟩, hAdm, fun s => ?_, fun i hi => ?_, fun e => ?_⟩
  · rw [FormallyEtaleTargets.span_teichmuller_zero_pair_eq]
    apply hsub
    have h := Ideal.sub_mem _ (hJ1 sB) (hJ2 sB)
    rw [show jQ (B.L.Φ sB) - J (G.ψ sB) - (jβ sB - J (G.ψ sB)) = (jQ.comp B.L.Φ) sB - jβ sB by
      rw [RingHom.comp_apply]; ring] at h
    exact h
  · refine Finset.sup_le fun i _ => ?_
    have hm : (jQ.comp B.L.Φ) (CB.coord i) - jβ (CB.coord i) ∈ Ideal.span {ξ''} := by
      have h := Ideal.sub_mem _ (hJ1 (CB.coord i)) (hJ2 (CB.coord i))
      rw [show jQ (B.L.Φ (CB.coord i)) - J (G.ψ (CB.coord i)) - (jβ (CB.coord i) - J (G.ψ (CB.coord i))) =
        (jQ.comp B.L.Φ) (CB.coord i) - jβ (CB.coord i) by rw [RingHom.comp_apply]; ring] at h
      exact h
    rw [NaturalChartPoints.untiltNorm_eq_zero_of_mem_span V (hsub _ hm), zero_div]
    exact zero_le
  · show untiltNorm V _ (jQ (B.v a) - j (B.v a)) ≤ _
    rw [NaturalChartPoints.untiltNorm_eq_zero_of_mem_span V (hsub _ (hJ3 a))]
    exact zero_le
  · have e := hTS.1 s
    rw [RingHom.id_apply] at e
    rw [RingHom.comp_apply]
    change ρB (τL.tau (ofChartRing C s)) = _
    rw [e, ← hχ'def, hχ'η, RingHom.comp_apply, ← hηdef, ← hjQη, hθb', hθb]
  · obtain ⟨l₀, hl₀, hρl₀⟩ := hRed.2.1 i hi
    have e := hTS.2 i hi
    rw [RingHom.id_apply, RingHom.id_apply] at e
    have e2 := congrArg ρB e
    rw [map_mul, ← hχ'def, hUθ, hθb] at e2
    have e3 : ρB (structureMap τL (algebraMap _ _
        (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p C)))) =
        ρ (algebraMap _ _ (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p C))) :=
      hOm.1 _
    rw [e3, hρl₀] at e2
    have htu : IsUnit (WittVector.constantCoeff (U i)) := (hUunit i hi).map _
    obtain ⟨t, ht⟩ := htu.exists_right_inv
    refine ⟨l₀ * t, ?_, ?_⟩
    · rw [hjQt, hXt i hi, map_mul]
      calc l₀ * t * (WittVector.constantCoeff (j (C.coord i)) * WittVector.constantCoeff (U i))
          = l₀ * WittVector.constantCoeff (j (C.coord i)) * (WittVector.constantCoeff (U i) * t) := by
            ring
        _ = ξ i := by rw [ht, mul_one, hl₀]
    · have hm : Ideal.Quotient.mk (Ideal.span {admissibleMonomial C ξ}) (WittVector.constantCoeff (U i)) *
          Ideal.Quotient.mk (Ideal.span {admissibleMonomial C ξ}) t = 1 := by rw [← map_mul, ht, map_one]
      rw [RingHom.comp_apply]
      calc _ = _ * 1 := (mul_one _).symm
        _ = _ * ((Ideal.Quotient.mk (Ideal.span {admissibleMonomial C ξ})) (WittVector.constantCoeff (U i)) *
            (Ideal.Quotient.mk (Ideal.span {admissibleMonomial C ξ})) t) := congrArg _ hm.symm
        _ = _ := (mul_assoc _ _ _).symm
        _ = (Ideal.Quotient.mk (Ideal.span {admissibleMonomial C ξ})) l₀ *
            (Ideal.Quotient.mk (Ideal.span {admissibleMonomial C ξ})) t :=
            congrArg (· * _) e2
        _ = _ := (map_mul _ _ _).symm
  · rw [RingHom.comp_apply, hFix.2.1 e]
    exact (hOm.1 _).trans (hRed.2.2 e)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
