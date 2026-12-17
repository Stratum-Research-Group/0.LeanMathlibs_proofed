import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.JacobianNormLowerBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.ChartEquationQuotientRegular
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.TwoPowNegValuation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.UntiltChartDistance
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltBallCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.WittChartLifts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.MonomialDivisibility
import Desingularization.LogResolution.FunctionFieldModels.RegularIsNormal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.TeichmullerUntiltRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.WittVectorAdicComplete
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance NNReal

universe u

namespace PolydiscFactorization

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

abbrev ChartQuotient {n : ℕ} {S' : Type u} [CommRing S'] (C' : StrictLogChart p n S') : Type u := S' ⧸ Ideal.span {C'.definingEquation p}

noncomputable abbrev quotientPrime {n : ℕ} {S' : Type u} [CommRing S'] (C' : StrictLogChart p n S') (z : Ideal S') : Ideal (ChartQuotient C') :=
  z.map (Ideal.Quotient.mk _)

def PolydiscFactorsThroughLift (V : PerfectCompleteValuation p O) {n : ℕ} {S S' : Type u} [CommRing S] [CommRing S'] (C : StrictLogChart p n S)
    (C' : StrictLogChart p n S') (L : LogLift p C C') (γ : Fin n → ℕ) (I : Finset (Fin n)) : Prop :=
  ∀ (j' : S' →+* WittVector p O) (τ' : Fin n → O), IsLift V C' j' τ' → IsDistinguished V (j' (C'.definingEquation p)) →
  ∀ (j'' : S →+* WittVector p O) (τ'' : Fin n → O), IsLift V C j'' τ'' → IsDistinguished V (j'' (C.definingEquation p)) →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.InOpenPolydiscUntilt (V := V) C (j'.comp L.Φ) j''
      (fun i => if i ∈ I then (untiltNorm V ((j'.comp L.Φ) (C.definingEquation p)) ((j'.comp L.Φ) (∏ l, C.coord l ^ γ l)) : ℝ) else 1) →
    ∃ σ : S' →+* WittVector p O, ∀ s, σ (L.Φ s) - j'' s ∈ Ideal.span {j'' (C.definingEquation p)}

variable (V : PerfectCompleteValuation p O)

theorem normBoundOnPolydiscOfMemSpan_of_polydiscFactorsThroughLift {n : ℕ} {S S' : Type u} [CommRing S] [CommRing S'] (C : StrictLogChart p n S)
    (C' : StrictLogChart p n S') (L : LogLift p C C') (f₀ : S) (γ : Fin n → ℕ) (I : Finset (Fin n))
    (h : PolydiscFactorsThroughLift V C C' L γ I) : NormBoundOnPolydiscOfMemSpan V C C' L f₀ γ I := by
  intro j' τ' hj' hd' j'' τ'' hj'' hd'' hpoly e M N he
  obtain ⟨σ, hσ⟩ := h j' τ' hj' hd' j'' τ'' hj'' hd'' hpoly
  obtain ⟨-, hmul, hadd, -, hzero, hle1, hcong, -, -, hunit, -⟩ := ChartDistanceProperties.untiltNormIsValuation V _ hd''
  have hc : ∀ s, untiltNorm V (j'' (C.definingEquation p)) (σ (L.Φ s)) = untiltNorm V (j'' (C.definingEquation p)) (j'' s) := fun s => hcong _ _ (hσ s)
  have hFF' : untiltNorm V (j'' (C.definingEquation p)) (σ (C'.definingEquation p)) = 0 := by
    have h1 := hc (C.definingEquation p)
    rw [L.map_equation_eq_unit_mul, map_mul, hmul, (hzero _).2 (Ideal.subset_span rfl), hunit _ (L.v_unit.map σ), one_mul] at h1
    exact h1
  have hx : untiltNorm V (j'' (C.definingEquation p)) (σ C'.monomial) = untiltNorm V (j'' (C.definingEquation p)) (j'' C.monomial) := by
    have h1 := hc C.monomial
    have hπ : L.Φ C.monomial = C'.monomial * L.wπ := L.hπ
    rw [hπ, map_mul, hmul, hunit _ (L.wπ_unit.map σ), mul_one] at h1
    exact h1
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp he
  rw [← hc e, ← hab, map_add, map_mul, map_mul, map_mul, map_pow, map_pow]
  refine le_trans (hadd _ _) (max_le ?_ ?_)
  · rw [hmul, hFF', mul_zero]; positivity
  · rw [hmul, hmul, ChartDistance.untiltNorm_pow V hd'', ChartDistance.untiltNorm_pow V hd'', hc, hx]
    calc untiltNorm V (j'' (C.definingEquation p)) (σ b) * (untiltNorm V (j'' (C.definingEquation p)) (j'' f₀) ^ M * untiltNorm V (j'' (C.definingEquation p)) (j'' C.monomial) ^ N)
        ≤ 1 * (untiltNorm V (j'' (C.definingEquation p)) (j'' f₀) ^ M * untiltNorm V (j'' (C.definingEquation p)) (j'' C.monomial) ^ N) :=
          mul_le_mul_of_nonneg_right (hle1 _) (by positivity)
      _ = _ := one_mul _

theorem untiltRingNorm_mk {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (a : WittVector p O) :
    untiltRingNorm V ξ (Ideal.Quotient.mk _ a) = untiltNorm V ξ a := by
  unfold untiltRingNorm
  obtain ⟨-, -, -, -, -, -, hcong, -⟩ := ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  apply hcong
  rw [← Ideal.Quotient.eq]
  exact Function.surjInv_eq _ _

theorem untiltRingNorm_mul {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (x y : UntiltRing V ξ) :
    untiltRingNorm V ξ (x * y) = untiltRingNorm V ξ x * untiltRingNorm V ξ y := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨-, hmul, -⟩ := ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  rw [← map_mul, untiltRingNorm_mk V hξ, untiltRingNorm_mk V hξ, untiltRingNorm_mk V hξ, hmul]

theorem untiltRingNorm_eq_zero_iff {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (x : UntiltRing V ξ) : untiltRingNorm V ξ x = 0 ↔ x = 0 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨-, -, -, -, hzero, -⟩ := ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  rw [untiltRingNorm_mk V hξ, hzero, Ideal.Quotient.eq_zero_iff_mem]

theorem untiltRingNorm_le_one {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (x : UntiltRing V ξ) : untiltRingNorm V ξ x ≤ 1 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨-, -, -, -, -, hle1, -⟩ := ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  rw [untiltRingNorm_mk V hξ]; exact hle1 a

theorem exists_isLift_of_untiltRing_point (hAC : MonicPolynomialsHaveRoots V) {n : ℕ} {S' : Type u} [CommRing S'] (C' : StrictLogChart p n S')
    {ξ : WittVector p O}
    (hξ : IsDistinguished V ξ) (η : S' →+* UntiltRing V ξ) (hFF : η (C'.definingEquation p) = 0) (hne : η C'.monomial ≠ 0)
    (hlt : untiltRingNorm V ξ (η C'.monomial) < 1) :
    ∃ (j : S' →+* WittVector p O) (τ₀ : Fin n → O), IsLift V C' j τ₀ ∧ IsDistinguished V (j (C'.definingEquation p)) ∧
      ∀ s, untiltNorm V (j (C'.definingEquation p)) (j s) = untiltRingNorm V ξ (η s) := by
  have hne' : ∀ i ∈ C'.xs, η (C'.coord i) ≠ 0 := by
    intro i hi h0
    apply hne
    show η (∏ l, C'.coord l ^ C'.α l) = 0
    rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [map_pow, h0, zero_pow]
    have := C'.α_pos i hi
    omega
  obtain ⟨j, τ₀, hj, hjη, hspan⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsLiftOfPoint V n S' hAC C' ξ η hξ hFF hne' hlt
  refine ⟨j, τ₀, hj, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.liftEquationIsDistinguished V n S' C' j τ₀ hj, fun s => ?_⟩
  rw [ChartDistance.untiltNorm_congr V hspan, ← hjη s, untiltRingNorm_mk V hξ]

theorem untiltRingNorm_one {ξ : WittVector p O} (hξ : IsDistinguished V ξ) : untiltRingNorm V ξ 1 = 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hunit, -⟩ := ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  rw [← map_one (Ideal.Quotient.mk (Ideal.span {ξ})), untiltRingNorm_mk V hξ, hunit _ isUnit_one]

theorem untiltRingNorm_eq_one_of_isUnit {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {x : UntiltRing V ξ} (hx : IsUnit x) : untiltRingNorm V ξ x = 1 := by
  obtain ⟨u, rfl⟩ := hx
  have h1 : untiltRingNorm V ξ (↑u) * untiltRingNorm V ξ (↑u⁻¹) = 1 := by rw [← untiltRingNorm_mul V hξ, u.mul_inv, untiltRingNorm_one V hξ]
  have h2 := untiltRingNorm_le_one V hξ (↑u : UntiltRing V ξ)
  have h3 := untiltRingNorm_le_one V hξ (↑u⁻¹ : UntiltRing V ξ)
  by_contra hne
  have h4 : untiltRingNorm V ξ (↑u) < 1 := lt_of_le_of_ne h2 hne
  have : untiltRingNorm V ξ (↑u) * untiltRingNorm V ξ (↑u⁻¹) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) h3) h4
  rw [h1] at this
  exact lt_irrefl _ this

def PolydiscFactorsThroughUntiltRing {n : ℕ} {S S' : Type u} [CommRing S] [CommRing S'] (C : StrictLogChart p n S)
    (C' : StrictLogChart p n S') (L : LogLift p C C') (γ : Fin n → ℕ) (I : Finset (Fin n)) : Prop :=
  ∀ (j' : S' →+* WittVector p O) (τ' : Fin n → O), IsLift V C' j' τ' → IsDistinguished V (j' (C'.definingEquation p)) →
  ∀ (j'' : S →+* WittVector p O) (τ'' : Fin n → O), IsLift V C j'' τ'' → IsDistinguished V (j'' (C.definingEquation p)) →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.InOpenPolydiscUntilt (V := V) C (j'.comp L.Φ) j''
      (fun i => if i ∈ I then (untiltNorm V ((j'.comp L.Φ) (C.definingEquation p)) ((j'.comp L.Φ) (∏ l, C.coord l ^ γ l)) : ℝ) else 1) →
    ∃ η : S' →+* UntiltRing V (j'' (C.definingEquation p)), ∀ s, η (L.Φ s) = Ideal.Quotient.mk _ (j'' s)

theorem polydiscFactorsThroughLift_of_polydiscFactorsThroughUntiltRing (hAC : MonicPolynomialsHaveRoots V) {n : ℕ} {S S' : Type u} [CommRing S] [CommRing S']
    (C : StrictLogChart p n S) (C' : StrictLogChart p n S') (L : LogLift p C C') (γ : Fin n → ℕ) (I : Finset (Fin n))
    (h : PolydiscFactorsThroughUntiltRing V C C' L γ I) : PolydiscFactorsThroughLift V C C' L γ I := by
  intro j' τ' hj' hd' j'' τ'' hj'' hd'' hpoly
  obtain ⟨η, hη⟩ := h j' τ' hj' hd' j'' τ'' hj'' hd'' hpoly
  have hFF : η (C'.definingEquation p) = 0 := by
    have h1 := hη (C.definingEquation p)
    rw [L.map_equation_eq_unit_mul, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)] at h1
    exact ((L.v_unit.map η).mul_right_eq_zero).mp h1
  have hx : η C'.monomial * η L.wπ = Ideal.Quotient.mk _ (j'' C.monomial) := by
    rw [← map_mul, ← hη]
    exact congrArg η L.hπ.symm
  have hxn : untiltRingNorm V (j'' (C.definingEquation p)) (η C'.monomial) = V.v (∏ i, τ'' i ^ C.α i) := by
    have h1 := congrArg (untiltRingNorm V (j'' (C.definingEquation p))) hx
    rw [untiltRingNorm_mul V hd'', untiltRingNorm_eq_one_of_isUnit V hd'' ((L.wπ_unit).map η), mul_one, untiltRingNorm_mk V hd''] at h1
    rw [h1]
    exact ChartDistance.untiltNorm_monomial_of_isLift V hj'' hd''
  have hne : η C'.monomial ≠ 0 := by
    intro h0
    rw [h0, (untiltRingNorm_eq_zero_iff V hd'' 0).2 rfl] at hxn
    exact hj''.2.1 (V.eq_zero _ hxn.symm)
  have hne' : ∀ i ∈ C'.xs, η (C'.coord i) ≠ 0 := by
    intro i hi h0
    apply hne
    show η (∏ l, C'.coord l ^ C'.α l) = 0
    rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [map_pow, h0, zero_pow]
    have := C'.α_pos i hi
    omega
  have hlt : untiltRingNorm V (j'' (C.definingEquation p)) (η (∏ i, C'.coord i ^ C'.α i)) < 1 := by
    change untiltRingNorm V (j'' (C.definingEquation p)) (η C'.monomial) < 1
    rw [hxn]; exact hj''.2.2
  obtain ⟨σ, τ₀, -, hσ, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsLiftOfPoint V n S' hAC C' _ η hd'' hFF hne' hlt
  exact ⟨σ, fun s => by rw [← Ideal.Quotient.eq, hσ, hη]⟩

theorem exists_extend_to_chartRing_of_isAdicComplete {n : ℕ} {S' R₁ : Type u} [CommRing S'] [CommRing R₁] (C' : StrictLogChart p n S')
    (πI : Ideal R₁) (fc : ChartOfAffine C' R₁ πI) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (η₁ : R₁ →+* UntiltRing V ξ)
    (ϖ : O) (h0 : ϖ ≠ 0)
    (h1 : V.v ϖ < 1)
    (hπ : ∀ r ∈ πI, η₁ r ∈ Ideal.span {Ideal.Quotient.mk (Ideal.span {ξ}) (WittVector.teichmuller p ϖ)}) :
    ∃ η : S' →+* UntiltRing V ξ, η (C'.definingEquation p) = 0 ∧ ∀ (N : ℕ) (r : R₁) (s y : S'),
      Ideal.Quotient.mk _ s - fc.ι r = Ideal.Quotient.mk _ (C'.monomial ^ N * y) →
      η s - η₁ r ∈ (Ideal.span {Ideal.Quotient.mk (Ideal.span {ξ}) (WittVector.teichmuller p ϖ)}) ^ N := by
  classical
  set J : Ideal (UntiltRing V ξ) := Ideal.span {Ideal.Quotient.mk (Ideal.span {ξ}) (WittVector.teichmuller p ϖ)} with hJ
  haveI : IsAdicComplete J (UntiltRing V ξ) :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltPointConstruction.untiltRing_isAdicComplete V (ChartDistanceProperties.untiltNormIsValuation V) (wittIsAdicComplete V) hξ ϖ h0 h1
  set Q : S' →+* S' ⧸ Ideal.span {C'.definingEquation p} := Ideal.Quotient.mk _ with hQ
  set q : ∀ N : ℕ, R₁ →+* (S' ⧸ Ideal.span {C'.definingEquation p}) ⧸ Ideal.span {Q C'.monomial ^ N} :=
    fun N => (Ideal.Quotient.mk _).comp fc.ι with hqdef
  have hmkQ : ∀ (N : ℕ) (r : R₁) (s y : S'), Q s - fc.ι r = Q (C'.monomial ^ N * y) → q N r = Ideal.Quotient.mk _ (Q s) := by
    intro N r s y h
    show Ideal.Quotient.mk _ (fc.ι r) = _
    rw [Ideal.Quotient.eq]
    have : fc.ι r - Q s = -(Q C'.monomial ^ N * Q y) := by rw [← map_pow, ← map_mul, ← h]; ring
    rw [this]
    exact neg_mem (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  have hq_surj : ∀ N, Function.Surjective (q N) := by
    intro N w
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective w
    obtain ⟨r, y, h⟩ := (fc.modπ N).1 s
    exact ⟨r, hmkQ N r s y h⟩
  have hker : ∀ N, ∀ a ∈ RingHom.ker (q N), (Ideal.Quotient.mk (J ^ N)).comp η₁ a = 0 := by
    intro N a ha
    rw [RingHom.mem_ker] at ha
    have ha' : fc.ι a ∈ Ideal.span {Q C'.monomial ^ N} := Ideal.Quotient.eq_zero_iff_mem.mp ha
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp ha'
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective c
    have hmem : a ∈ πI ^ N := (fc.modπ N).2 a ⟨y, by rw [← hc, map_mul, map_pow, mul_comm]⟩
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    have hle : πI.map η₁ ≤ J := Ideal.map_le_iff_le_comap.mpr fun r hr => hπ r hr
    have : (πI ^ N).map η₁ ≤ J ^ N := by rw [Ideal.map_pow]; exact Ideal.pow_right_mono hle N
    exact this (Ideal.mem_map_of_mem _ hmem)
  let f : ∀ N : ℕ, S' →+* UntiltRing V ξ ⧸ J ^ N := fun N =>
    ((Ideal.Quotient.lift (RingHom.ker (q N)) ((Ideal.Quotient.mk (J ^ N)).comp η₁) (hker N)).comp
      (RingHom.quotientKerEquivOfSurjective (hq_surj N)).symm.toRingHom).comp
      ((Ideal.Quotient.mk (Ideal.span {Q C'.monomial ^ N})).comp Q)
  have hf : ∀ (N : ℕ) (s : S') (r : R₁), q N r = Ideal.Quotient.mk _ (Q s) →
      f N s = Ideal.Quotient.mk (J ^ N) (η₁ r) := by
    intro N s r h
    have h2 : (RingHom.quotientKerEquivOfSurjective (hq_surj N)).symm (Ideal.Quotient.mk _ (Q s)) =
        Ideal.Quotient.mk (RingHom.ker (q N)) r := by
      rw [RingEquiv.symm_apply_eq, ← h]; rfl
    simp only [f, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    rw [h2, Ideal.Quotient.lift_mk]
    rfl
  have hcompat : ∀ {m N : ℕ} (hle : m ≤ N), (Ideal.Quotient.factorPow J hle).comp (f N) = f m := by
    intro m N hle
    ext s
    obtain ⟨r, hr⟩ := hq_surj N (Ideal.Quotient.mk _ (Q s))
    have hr' : q m r = Ideal.Quotient.mk _ (Q s) := by
      have h3 : fc.ι r - Q s ∈ Ideal.span {Q C'.monomial ^ N} := Ideal.Quotient.eq.mp hr
      show Ideal.Quotient.mk _ (fc.ι r) = _
      rw [Ideal.Quotient.eq]
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h3
      rw [← hc, ← Nat.sub_add_cancel hle, pow_add, ← mul_assoc]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    rw [RingHom.comp_apply, hf N s r hr, hf m s r hr']
    rfl
  have hhaus : ∀ x : UntiltRing V ξ, (∀ N, x ∈ J ^ N) → x = 0 := fun x hx =>
    IsHausdorff.haus (inferInstance : IsHausdorff J (UntiltRing V ξ)) x fun N => by
      rw [SModEq.zero, Ideal.smul_eq_mul, Ideal.mul_top]; exact hx N
  have hlev : ∀ (N : ℕ) (s : S') (r : R₁), q N r = Ideal.Quotient.mk _ (Q s) →
      IsAdicComplete.liftRingHom J f hcompat s - η₁ r ∈ J ^ N := by
    intro N s r h
    rw [← Ideal.Quotient.eq, IsAdicComplete.mk_liftRingHom, hf N s r h]
  refine ⟨IsAdicComplete.liftRingHom J f hcompat, ?_, fun N r s y h => hlev N s r (hmkQ N r s y h)⟩
  apply hhaus
  intro N
  have hQ0 : Q (C'.definingEquation p) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have h0 : Ideal.Quotient.mk (J ^ N) (IsAdicComplete.liftRingHom J f hcompat (C'.definingEquation p)) = 0 := by
    rw [IsAdicComplete.mk_liftRingHom]
    simp only [f, RingHom.comp_apply, hQ0, map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mp h0

theorem untiltRingNorm_pow {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (x : UntiltRing V ξ) (k : ℕ) :
    untiltRingNorm V ξ (x ^ k) = untiltRingNorm V ξ x ^ k := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_pow, untiltRingNorm_mk V hξ, untiltRingNorm_mk V hξ, ChartDistance.untiltNorm_pow V hξ]

theorem exists_untiltRingHom_centered_monomial_ne_zero (hAC : MonicPolynomialsHaveRoots V) {Λ κ : Type u} [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p]
    {red : Λ →+* κ} {e m : ℕ} {s₀ : Fin e → Λ} {t₀ : Fin m → Λ} {φ : Λ →+* Λ} (hB : FrobeniusLiftBase Λ p κ red s₀ t₀ φ)
    (hF1 : BoundedSeminormsArePullbacks V κ) {n : ℕ} {S' : Type u} [CommRing S'] (C' : StrictLogChart p n S') (z : Ideal S') [z.IsPrime]
    (hxz : C'.monomial ∈ z) [IsNoetherianRing (ChartQuotient C')] (cc : Ideal (ChartQuotient C')) (hpc : (p : ChartQuotient C') ∈ cc)
    (hcomp : IsAdicComplete cc (ChartQuotient C')) [Algebra κ (ChartQuotient C' ⧸ cc)] [Algebra.EssFiniteType κ (ChartQuotient C' ⧸ cc)]
    (hcz : cc ≤ quotientPrime C' z) [(quotientPrime C' z).IsPrime] [IsRegularLocalRing (Localization.AtPrime (quotientPrime C' z))]
    (hx0 : algebraMap (ChartQuotient C') (Localization.AtPrime (quotientPrime C' z)) (Ideal.Quotient.mk _ C'.monomial) ≠ 0) :
    ∃ (ξ : WittVector p O) (η₀ : ChartQuotient C' →+* UntiltRing V ξ), IsDistinguished V ξ ∧ (∀ b, b ∈ quotientPrime C' z ↔ untiltRingNorm V ξ (η₀ b) < 1) ∧
      η₀ (Ideal.Quotient.mk _ C'.monomial) ≠ 0 := by
  haveI : IsDomain (Localization.AtPrime (quotientPrime C' z)) :=
    Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain (Localization.AtPrime (quotientPrime C' z))
  haveI : IsIntegrallyClosed (Localization.AtPrime (quotientPrime C' z)) :=
    Desingularization.LogResolution.SchemeModels.IsIntegrallyClosedOfIsRegular.isIntegrallyClosed_of_isRegularLocalRing (Localization.AtPrime (quotientPrime C' z))
  have hVAL := memSpanOfNormLeAtPoints_of_completeSeminormIsUntiltNorm V Λ κ hB (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceBallPoints.completeSeminormIsUntiltNorm V Λ κ red s₀ t₀ φ) hAC hF1 (ChartQuotient C') cc hpc
    hcomp (quotientPrime C' z) hcz inferInstance inferInstance
  set q : S' →+* ChartQuotient C' := Ideal.Quotient.mk (Ideal.span {C'.definingEquation p}) with hq
  set ι := algebraMap (ChartQuotient C') (Localization.AtPrime (quotientPrime C' z)) with hι
  have hxm : ι (q C'.monomial) ∈ IsLocalRing.maximalIdeal (Localization.AtPrime (quotientPrime C' z)) :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime (quotientPrime C' z)) (quotientPrime C' z) _).mpr
      (Ideal.mem_map_of_mem _ hxz)
  by_contra hno
  push_neg at hno
  have hg : ι (q (C'.monomial * C'.monomial)) ≠ 0 := by rw [map_mul, map_mul]; exact mul_ne_zero hx0 hx0
  have hmem := hVAL (q C'.monomial) (q (C'.monomial * C'.monomial)) hg (fun ξ η₀ hd hc => by
    rw [hno ξ η₀ hd hc, (untiltRingNorm_eq_zero_iff V hd 0).2 rfl]; exact bot_le)
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hmem
  rw [map_mul, map_mul] at hb
  have h1 : ι (q C'.monomial) * (b * ι (q C'.monomial)) = ι (q C'.monomial) * 1 :=
    calc ι (q C'.monomial) * (b * ι (q C'.monomial)) = b * (ι (q C'.monomial) * ι (q C'.monomial)) := by ring
      _ = ι (q C'.monomial) := hb
      _ = ι (q C'.monomial) * 1 := (mul_one _).symm
  have hX1 : ι (q C'.monomial) * b = 1 := by rw [mul_comm]; exact mul_left_cancel₀ hx0 h1
  exact ((IsLocalRing.mem_maximalIdeal _).mp hxm) ⟨Units.mkOfMulEqOne _ b hX1, rfl⟩

theorem ne_zero_and_pow_mem_span_of_untiltNorm_le (hAC : MonicPolynomialsHaveRoots V) {Λ κ : Type u} [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p]
    {red : Λ →+* κ} {e m : ℕ} {s₀ : Fin e → Λ} {t₀ : Fin m → Λ} {φ : Λ →+* Λ} (hB : FrobeniusLiftBase Λ p κ red s₀ t₀ φ)
    (hF1 : BoundedSeminormsArePullbacks V κ) {n : ℕ} {S S' : Type u} [CommRing S] [CommRing S'] (C : StrictLogChart p n S) (C' : StrictLogChart p n S')
    (L : LogLift p C C') (Del : S') (γ : Fin n → ℕ) (r k : ℕ) (hr : 1 ≤ r) (hα : ∀ i, C.α i = r * γ i)
    (z : Ideal S') [z.IsPrime] (hxz : C'.monomial ∈ z) [IsNoetherianRing (ChartQuotient C')]
    (cc : Ideal (ChartQuotient C')) (hpc : (p : ChartQuotient C') ∈ cc) (hcomp : IsAdicComplete cc (ChartQuotient C'))
    [Algebra κ (ChartQuotient C' ⧸ cc)] [Algebra.EssFiniteType κ (ChartQuotient C' ⧸ cc)] (hcz : cc ≤ quotientPrime C' z) [(quotientPrime C' z).IsPrime]
    [IsRegularLocalRing (Localization.AtPrime (quotientPrime C' z))]
    (hx0 : algebraMap (ChartQuotient C') (Localization.AtPrime (quotientPrime C' z)) (Ideal.Quotient.mk _ C'.monomial) ≠ 0)
    (hbound : ∀ (j' : S' →+* WittVector p O) (τ' : Fin n → O), IsLift V C' j' τ' → IsDistinguished V (j' (C'.definingEquation p)) →
      untiltNorm V (j' (C'.definingEquation p)) (j' (L.Φ (∏ l, C.coord l ^ γ l))) ^ k ≤ untiltNorm V (j' (C'.definingEquation p)) (j' Del)) :
    algebraMap (ChartQuotient C') (Localization.AtPrime (quotientPrime C' z)) (Ideal.Quotient.mk _ Del) ≠ 0 ∧
    algebraMap (ChartQuotient C') (Localization.AtPrime (quotientPrime C' z)) (Ideal.Quotient.mk _ (L.Φ (∏ l, C.coord l ^ γ l) ^ k)) ∈
      Ideal.span {algebraMap (ChartQuotient C') (Localization.AtPrime (quotientPrime C' z)) (Ideal.Quotient.mk _ Del)} := by
  classical
  haveI : IsDomain (Localization.AtPrime (quotientPrime C' z)) :=
    Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain (Localization.AtPrime (quotientPrime C' z))
  haveI : IsIntegrallyClosed (Localization.AtPrime (quotientPrime C' z)) :=
    Desingularization.LogResolution.SchemeModels.IsIntegrallyClosedOfIsRegular.isIntegrallyClosed_of_isRegularLocalRing (Localization.AtPrime (quotientPrime C' z))
  have hVAL := memSpanOfNormLeAtPoints_of_completeSeminormIsUntiltNorm V Λ κ hB (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceBallPoints.completeSeminormIsUntiltNorm V Λ κ red s₀ t₀ φ) hAC hF1 (ChartQuotient C') cc hpc
    hcomp (quotientPrime C' z) hcz inferInstance inferInstance
  set q : S' →+* ChartQuotient C' := Ideal.Quotient.mk (Ideal.span {C'.definingEquation p}) with hq
  set ι := algebraMap (ChartQuotient C') (Localization.AtPrime (quotientPrime C' z)) with hι
  have hxz' : q C'.monomial ∈ quotientPrime C' z := Ideal.mem_map_of_mem _ hxz
  have hFFq : ∀ {ξ : WittVector p O} (η₀ : ChartQuotient C' →+* UntiltRing V ξ), (η₀.comp q) (C'.definingEquation p) = 0 := fun η₀ => by
    show η₀ (q (C'.definingEquation p)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), map_zero]
  have hpt : ∀ {ξ : WittVector p O} (η₀ : ChartQuotient C' →+* UntiltRing V ξ), IsDistinguished V ξ →
      (∀ b, b ∈ quotientPrime C' z ↔ untiltRingNorm V ξ (η₀ b) < 1) →
      η₀ (q C'.monomial) ≠ 0 →
      untiltRingNorm V ξ (η₀ (q (L.Φ (∏ l, C.coord l ^ γ l)))) ^ k ≤ untiltRingNorm V ξ (η₀ (q Del)) ∧
      untiltRingNorm V ξ (η₀ (q (L.Φ (∏ l, C.coord l ^ γ l)))) ≠ 0 := by
    intro ξ η₀ hd hc hne
    obtain ⟨j, τ₀, hj, hjd, hjn⟩ := exists_isLift_of_untiltRing_point V hAC C' hd (η₀.comp q) (hFFq η₀) hne ((hc _).1 hxz')
    have h1 := hbound j τ₀ hj hjd
    rw [hjn, hjn] at h1
    refine ⟨h1, fun h0 => ?_⟩
    have hxa : C.monomial = (∏ l, C.coord l ^ γ l) ^ r := by
      show ∏ l, C.coord l ^ C.α l = _
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [hα, ← pow_mul, mul_comm]
    have hπ : L.Φ C.monomial = C'.monomial * L.wπ := L.hπ
    have h0' : η₀ (q (L.Φ (∏ l, C.coord l ^ γ l))) = 0 := (untiltRingNorm_eq_zero_iff V hd _).1 h0
    have h2 : η₀ (q (L.Φ C.monomial)) = 0 := by
      rw [hxa, map_pow, map_pow, map_pow, h0', zero_pow (by omega)]
    rw [hπ, map_mul, map_mul] at h2
    have hu : IsUnit (η₀ (q L.wπ)) := (L.wπ_unit.map q).map η₀
    exact hne (hu.mul_left_eq_zero.mp h2)
  obtain ⟨ξ, η₀, hξ, hcent, hne⟩ := exists_untiltRingHom_centered_monomial_ne_zero V hAC hB hF1 C' z hxz cc hpc hcomp hcz hx0
  have hdel : ι (q Del) ≠ 0 := by
    intro h0
    obtain ⟨⟨mm, hmm⟩, hm⟩ := (IsLocalization.map_eq_zero_iff (quotientPrime C' z).primeCompl _ _).mp h0
    obtain ⟨hb, hnz⟩ := hpt η₀ hξ hcent hne
    have hmm1 : untiltRingNorm V ξ (η₀ mm) = 1 :=
      le_antisymm (untiltRingNorm_le_one V hξ _) (not_lt.mp fun h => hmm ((hcent mm).2 h))
    have h3 : untiltRingNorm V ξ (η₀ (q Del)) = 0 := by
      have h4 := congrArg (fun x => untiltRingNorm V ξ (η₀ x)) hm
      simp only at h4
      rw [map_mul, untiltRingNorm_mul V hξ, hmm1, one_mul, map_zero, (untiltRingNorm_eq_zero_iff V hξ 0).2 rfl] at h4
      exact h4
    rw [h3] at hb
    exact hnz (pow_eq_zero_iff'.mp (le_antisymm hb bot_le)).1
  refine ⟨hdel, ?_⟩
  have hg : ι (q (Del * C'.monomial)) ≠ 0 := by rw [map_mul, map_mul]; exact mul_ne_zero hdel hx0
  have hmem := hVAL (q (L.Φ (∏ l, C.coord l ^ γ l) ^ k * C'.monomial)) (q (Del * C'.monomial)) hg (fun ξ η₀ hd hc => by
    by_cases h0 : η₀ (q C'.monomial) = 0
    · rw [map_mul, map_mul, h0, mul_zero, (untiltRingNorm_eq_zero_iff V hd 0).2 rfl]; exact bot_le
    · obtain ⟨hb, -⟩ := hpt η₀ hd hc h0
      rw [map_mul, map_mul, untiltRingNorm_mul V hd, map_mul, map_mul, untiltRingNorm_mul V hd, map_pow, map_pow, untiltRingNorm_pow V hd]
      exact mul_le_mul_of_nonneg_right hb (by positivity))
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hmem
  refine Ideal.mem_span_singleton'.mpr ⟨b, ?_⟩
  rw [map_mul, map_mul, map_mul, map_mul, ← mul_assoc] at hb
  exact mul_right_cancel₀ hx0 hb

theorem prod_finset_eq_prod_equivFin_symm {M : Type*} [CommMonoid M] {n : ℕ} (Lz : Finset (Fin n)) (f : Fin n → M) :
    ∏ l ∈ Lz, f l = ∏ k : Fin Lz.card, f (Lz.equivFin.symm k) := by
  rw [← Finset.prod_coe_sort]
  exact Fintype.prod_equiv Lz.equivFin _ _ (fun x => by simp)

theorem prod_dite_mem_eq_prod_equivFin_symm {M : Type*} [CommMonoid M] {n : ℕ} (Lz : Finset (Fin n)) (g : Fin Lz.card → ℕ)
    (F : Fin n → ℕ → M) (hF : ∀ l, F l 0 = 1) :
    ∏ l, F l (if h : l ∈ Lz then g (Lz.equivFin ⟨l, h⟩) else 0) =
      ∏ j : Fin Lz.card, F (Lz.equivFin.symm j) (g j) := by
  classical
  have h1 : ∏ l ∈ Lzᶜ, F l (if h : l ∈ Lz then g (Lz.equivFin ⟨l, h⟩) else 0) = 1 :=
    Finset.prod_eq_one fun l hl => by rw [dif_neg (Finset.mem_compl.mp hl), hF]
  rw [← Finset.prod_mul_prod_compl Lz, h1, mul_one,
    prod_finset_eq_prod_equivFin_symm Lz (fun l => F l (if h : l ∈ Lz then g (Lz.equivFin ⟨l, h⟩) else 0))]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [dif_pos (Lz.equivFin.symm j).2]
  simp

theorem exists_toRingHom_monomial_eq_monomial_mul_unit {n : ℕ} {S S' : Type u} [CommRing S] [CommRing S'] (C : StrictLogChart p n S) (C' : StrictLogChart p n S')
    (L : LogLift p C C') (γ : Fin n → ℕ) (hγ : ∀ i, i ∉ C.xs → γ i = 0) :
    ∃ U : S', IsUnit U ∧ L.Φ (∏ i, C.coord i ^ γ i) = (∏ l, C'.coord l ^ (∑ i, γ i * L.a i l)) * U := by
  classical
  have h1 : ∀ i, L.Φ (C.coord i) ^ γ i = ((∏ l, C'.coord l ^ L.a i l) * L.u i) ^ γ i := by
    intro i
    by_cases hi : i ∈ C.xs
    · rw [L.hx i hi]
    · rw [hγ i hi, pow_zero, pow_zero]
  have h2 : (∏ i, (∏ l, C'.coord l ^ L.a i l) ^ γ i) = ∏ l, C'.coord l ^ (∑ i, γ i * L.a i l) := by
    simp_rw [← Finset.prod_pow, ← pow_mul]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  refine ⟨∏ i, L.u i ^ γ i,
    Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one (fun i _ => (L.u_unit i).pow _), ?_⟩
  rw [map_prod]
  simp_rw [map_pow, h1, mul_pow]
  rw [Finset.prod_mul_distrib, h2]

theorem eq_unit_mul_monomial_of_pow_mem_span {n : ℕ} {S S' R' : Type u} [CommRing S] [CommRing S'] [CommRing R'] [IsLocalRing R']
    [IsRegularLocalRing R'] (C : StrictLogChart p n S) (C' : StrictLogChart p n S') (L : LogLift p C C') (Del : S') (γ : Fin n → ℕ)
    (k : ℕ) (hγ : ∀ i, i ∉ C.xs → γ i = 0) (ι : S' →+* R') (Lz : Finset (Fin n))
    (hunit : ∀ l ∈ C'.xs, l ∉ Lz → IsUnit (ι (C'.coord l)))
    (hrsp : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters (fun j : Fin Lz.card => ι (C'.coord (Lz.equivFin.symm j : Fin n))))
    (hmem : ι (L.Φ (∏ l, C.coord l ^ γ l) ^ k) ∈ Ideal.span {ι Del}) :
    ∃ (μ : Fin n → ℕ) (w : R'), IsUnit w ∧ ι Del = w * ι (∏ l, C'.coord l ^ μ l) := by
  classical
  obtain ⟨U, hU, hΦ⟩ := exists_toRingHom_monomial_eq_monomial_mul_unit C C' L γ hγ
  have hc0 : ∀ l, l ∉ C'.xs → k * ∑ i, γ i * L.a i l = 0 := by
    intro l hl
    rw [Finset.sum_eq_zero fun i _ => by rw [L.a_zero i l hl, mul_zero], mul_zero]
  set P := ∏ l ∈ Lz, ι (C'.coord l) ^ (k * ∑ i, γ i * L.a i l) with hP
  set W := (∏ l ∈ Lzᶜ, ι (C'.coord l) ^ (k * ∑ i, γ i * L.a i l)) * ι U ^ k with hW'
  have hsplit : ι (L.Φ (∏ l, C.coord l ^ γ l) ^ k) = P * W := by
    rw [hP, hW', ← mul_assoc, Finset.prod_mul_prod_compl, hΦ, mul_pow, map_mul, map_pow, map_pow, map_prod,
      ← Finset.prod_pow]
    congr 1
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [map_pow, ← pow_mul]
    congr 1
    ring
  have hW : IsUnit W := by
    refine IsUnit.mul (Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one fun l hl => ?_)
      ((hU.map ι).pow _)
    by_cases hx : l ∈ C'.xs
    · exact (hunit l hx (Finset.mem_compl.mp hl)).pow _
    · rw [hc0 l hx, pow_zero]; exact isUnit_one
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hmem
  have hdvd : ι Del ∣ P := by
    refine ⟨b * ↑hW.unit⁻¹, ?_⟩
    calc P = P * (W * ↑hW.unit⁻¹) := by rw [hW.mul_val_inv, mul_one]
      _ = (b * ι Del) * ↑hW.unit⁻¹ := by rw [← mul_assoc, ← hsplit, hb]
      _ = ι Del * (b * ↑hW.unit⁻¹) := by ring
  rw [hP, prod_finset_eq_prod_equivFin_symm Lz (fun l => ι (C'.coord l) ^ (k * ∑ i, γ i * L.a i l))] at hdvd
  obtain ⟨μk, w, hw, hDel, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.dvdMonomialIsUnitMulMonomial R' Lz.card
    (fun j => ι (C'.coord (Lz.equivFin.symm j : Fin n)))
    (fun j => k * ∑ i, γ i * L.a i (Lz.equivFin.symm j : Fin n)) (ι Del) hrsp hdvd
  refine ⟨fun l => if h : l ∈ Lz then μk (Lz.equivFin ⟨l, h⟩) else 0, w, hw, ?_⟩
  rw [hDel, map_prod]
  congr 1
  simp_rw [map_pow]
  exact (prod_dite_mem_eq_prod_equivFin_symm Lz μk (fun l m => ι (C'.coord l) ^ m) (fun l => pow_zero _)).symm

end PolydiscFactorization

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
