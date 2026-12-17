import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.TeichmullerEquivalence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.LogLiftChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.ChartEquationQuotientRegular
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.KunzRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.PrincipalSncRegularMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.RegularParametersCotangent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence.UnitBall
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.PolydiscFactorization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.ChartDistance NNReal IsLocalRing
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (IsPartOfRegularSystemOfParameters)
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O}

theorem isUnit_of_not_untiltRingNorm_lt_one {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {x : UntiltRing V ξ} (h : ¬ untiltRingNorm V ξ x < 1) : IsUnit x := by
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [untiltRingNorm_mk V hξ] at h
  obtain ⟨z, hz⟩ := (ChartDistanceProperties.untiltNormIsValuation V ξ hξ).2.2.2.2.2.2.2.1 1 w ((untiltNorm_one V hξ).le.trans (not_lt.1 h))
  exact IsUnit.of_mul_eq_one (Ideal.Quotient.mk _ z) (by rw [← map_mul, ← map_one (Ideal.Quotient.mk _), eq_comm, Ideal.Quotient.eq]; exact hz)

theorem exists_factor_of_mul_eq_mul_prod_pow {R : Type u} [CommRing R] [IsDomain R] {s : ℕ} {x : Fin s → R} (hp : ∀ i, Prime (x i)) (β : Fin s → ℕ)
    (t : Finset (Fin s)) : ∀ m y a : R, m * y = a * ∏ i ∈ t, x i ^ β i →
      ∃ (γ : Fin s → ℕ) (b c : R), a = b * c ∧ m = (∏ i ∈ t, x i ^ γ i) * b := by
  induction t using Finset.induction_on with
  | empty => exact fun m y a h => ⟨β, m, y, by simpa using h.symm, by simp⟩
  | insert i t hi ih =>
    intro m y a h
    rw [Finset.prod_insert hi, mul_comm (x i ^ β i), ← mul_assoc] at h
    obtain ⟨e, -, b, c, -, h1, rfl, -⟩ := mul_eq_mul_prime_pow (hp i) h
    obtain ⟨γ, b', c', h2, rfl⟩ := ih b c a h1.symm
    refine ⟨Function.update γ i e, b', c', h2, ?_⟩
    rw [Finset.prod_insert hi, Function.update_self, show ∏ j ∈ t, x j ^ Function.update γ i e j = ∏ j ∈ t, x j ^ γ j from
      Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]]
    ring

def untiltMaximalIdeal {ξ : WittVector p O} (hξ : IsDistinguished V ξ) : Ideal (UntiltRing V ξ) where
  carrier := {x | untiltRingNorm V ξ x < 1}
  add_mem' {a b} ha hb := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    simp only [Set.mem_ofPred_eq, ← map_add, untiltRingNorm_mk V hξ] at ha hb ⊢
    exact ((ChartDistanceProperties.untiltNormIsValuation V ξ hξ).2.2.1 a b).trans_lt (max_lt ha hb)
  zero_mem' := by rw [Set.mem_ofPred_eq, (untiltRingNorm_eq_zero_iff V hξ 0).2 rfl]; exact zero_lt_one
  smul_mem' c x hx := by
    show untiltRingNorm V ξ (c * x) < 1
    rw [untiltRingNorm_mul V hξ]; exact (mul_le_of_le_one_left' (untiltRingNorm_le_one V hξ c)).trans_lt hx

instance instIsPrimeUntiltMaximalIdeal {ξ : WittVector p O} (hξ : IsDistinguished V ξ) : (untiltMaximalIdeal hξ).IsPrime :=
  ⟨fun h => by
    have : untiltRingNorm V ξ 1 < 1 := (Ideal.eq_top_iff_one _).1 h
    rw [untiltRingNorm_one V hξ] at this; exact lt_irrefl _ this, fun {x y} h => by
    by_contra hn
    rw [not_or] at hn
    have : untiltRingNorm V ξ (x * y) < 1 := h
    rw [untiltRingNorm_eq_one_of_isUnit V hξ ((isUnit_of_not_untiltRingNorm_lt_one hξ hn.1).mul (isUnit_of_not_untiltRingNorm_lt_one hξ hn.2))] at this
    exact lt_irrefl _ this⟩

section
variable {n : ℕ} {S' : Type u} [CommRing S'] (C : StrictLogChart p n S')

noncomputable def evalOfSpanEq {ξ : WittVector p O} (j : S' →+* WittVector p O) (h : Ideal.span {j (C.definingEquation p)} = Ideal.span {ξ}) : ChartQuotient C →+* UntiltRing V ξ :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp j) fun _ ha => Ideal.Quotient.eq_zero_iff_mem.2 (h ▸ map_mem_span_singleton j ha)

theorem exists_ringHom_localization_comp_eq_evalOfSpanEq (z : Ideal (ChartQuotient C)) [z.IsPrime] {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (j : S' →+* WittVector p O)
    (h : Ideal.span {j (C.definingEquation p)} = Ideal.span {ξ}) (hz : ∀ s, untiltNorm V ξ (j s) < 1 → Ideal.Quotient.mk _ s ∈ z) :
    ∃ η : Localization.AtPrime z →+* UntiltRing V ξ, ∀ b, η (algebraMap (ChartQuotient C) _ b) = evalOfSpanEq C j h b :=
  ⟨IsLocalization.lift (M := z.primeCompl) (g := evalOfSpanEq C j h) fun y => isUnit_of_not_untiltRingNorm_lt_one hξ fun hy => by
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (y : ChartQuotient C)
    rw [← hs] at hy
    exact y.2 (hs ▸ hz s ((untiltRingNorm_mk V hξ _).symm.trans_lt hy)), fun b => IsLocalization.lift_eq _ b⟩

theorem mk_mem_quotientPrime_iff {z : Ideal S'} (hz : C.definingEquation p ∈ z) (s : S') : Ideal.Quotient.mk _ s ∈ quotientPrime C z ↔ s ∈ z := by
  rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
    sup_eq_left.2 ((Ideal.span_singleton_le_iff_mem z).2 hz)]

end

section
variable {n : ℕ} {S : Type u} [CommRing S] {C : StrictLogChart p n S} {κ k K : Type u} [Field κ] [CommRing k] [Field K] [Algebra k K]
  {sd : DoubleChartSide p C κ k K}

theorem untiltRingNorm_lt_one_iff_not_isUnitIn (po : sd.HasCenters V) {j : S →+* WittVector p O} {R' : Subalgebra k K} (hj : LiesOnChart V C j) (hc : sd.IsCenter V j R')
    {η : R' →+* UntiltRing V (j (C.definingEquation p))} (he : sd.IsExtension V j η) (a : R') : untiltRingNorm V _ (η a) < 1 ↔ ¬ IsUnitIn R' (a : K) := by
  obtain ⟨w, hw, hwc⟩ := hc.2
  rw [← (hwc.2 a a.2).2, po.extVal j R' η hj hc he w hw a]; exact_mod_cast Iff.rfl

theorem one_notMem_boundaryIdeal (po : sd.HasCenters V) {j : S →+* WittVector p O} {R' : Subalgebra k K} (hj : LiesOnChart V C j) (hc : sd.IsCenter V j R') : (1 : K) ∉ sd.boundaryIdeal R' := by
  obtain ⟨R₂, h1, h2⟩ := po.cen j hj
  rwa [po.uniq j _ _ hj hc h1]

theorem side_inUnitBall_iff_isNear_and_monomial_equiv (po : sd.HasCenters V) {j₁ j₂ : S →+* WittVector p O} {R' : Subalgebra k K} (h₁ : LiesOnChart V C j₁) (h₂ : LiesOnChart V C j₂)
    (c₁ : sd.IsCenter V j₁ R') (c₂ : sd.IsCenter V j₂ R') {η₁ : R' →+* UntiltRing V (j₁ (C.definingEquation p))} {η₂ : R' →+* UntiltRing V (j₂ (C.definingEquation p))}
    (e₁ : sd.IsExtension V j₁ η₁) (e₂ : sd.IsExtension V j₂ η₂) :
    sd.InUnitBall V R' j₁ j₂ ↔ IsNear V η₁ η₂ ∧ ∀ m : R', (m : K) ∈ boundaryMonoid sd.boundaryIdeal R' → IsTeichmullerEquivUntilt V (η₁ m) (η₂ m) := by
  constructor
  · rintro ⟨-, -, η₁', η₂', a₁, a₂, ⟨ϖ, hϖ, -, -, hn⟩, hm⟩
    obtain rfl := po.extUniq _ _ _ _ h₁ c₁ e₁ a₁
    obtain rfl := po.extUniq _ _ _ _ h₂ c₂ e₂ a₂
    exact ⟨⟨_, hϖ, fun a w₁ w₂ b₁ b₂ => v_le_of_mem_span_singleton V (hn a w₁ w₂ b₁ b₂)⟩, hm⟩
  · rintro ⟨⟨r, hr, hn⟩, hm⟩
    let π' : R' := ⟨sd.π, po.le R' c₁.1 sd.π.2⟩
    have hu : ¬ IsUnitIn R' (π' : K) := fun hu => one_notMem_boundaryIdeal po h₁ c₁ (by
      rw [po.pi R' c₁.1]
      exact Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial.mem_spanIn_singleton.2 ⟨⟨_, hu.2.2⟩, (inv_mul_cancel₀ hu.2.1).symm⟩)
    have hI : Ideal.span {x : R' | (x : K) ∈ sd.boundaryIdeal R'} ≤ Ideal.span {π'} := Ideal.span_le.2 fun x hx => by
      rw [Set.mem_ofPred_eq, po.pi R' c₁.1] at hx
      obtain ⟨t, ht⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial.mem_spanIn_singleton.1 hx
      exact Ideal.mem_span_singleton'.2 ⟨t, Subtype.ext ht.symm⟩
    have b₁ := (untiltRingNorm_lt_one_iff_not_isUnitIn po h₁ c₁ e₁ π').2 hu
    have b₂ := (untiltRingNorm_lt_one_iff_not_isUnitIn po h₂ c₂ e₂ π').2 hu
    have hlt : max (max r (1 / 2)) (max (untiltRingNorm V _ (η₁ π')) (untiltRingNorm V _ (η₂ π'))) < 1 :=
      max_lt (max_lt hr (by norm_num)) (max_lt b₁ b₂)
    obtain ⟨ϖ, hϖ⟩ := V.exists_val _ (by positivity) hlt.le
    refine ⟨c₁, c₂, η₁, η₂, e₁, e₂, ⟨ϖ, hϖ ▸ hlt, fun x hx => ?_, fun x hx => ?_, fun a w₁ w₂ a₁ a₂ =>
      Ideal.mem_span_singleton.2 (V.dvd_of_le _ _ ((hn a w₁ w₂ a₁ a₂).trans (hϖ ▸ (le_max_left _ _).trans (le_max_left _ _))))⟩, hm⟩
    · obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 (hI hx)
      rw [map_mul, untiltRingNorm_mul V h₁.isDistinguished_definingEquation, hϖ]
      exact (mul_le_of_le_one_left' (untiltRingNorm_le_one V h₁.isDistinguished_definingEquation _)).trans ((le_max_left _ _).trans (le_max_right _ _))
    · obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 (hI hx)
      rw [map_mul, untiltRingNorm_mul V h₂.isDistinguished_definingEquation, hϖ]
      exact (mul_le_of_le_one_left' (untiltRingNorm_le_one V h₂.isDistinguished_definingEquation _)).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem exists_monomial_mul_unit_of_mem_boundaryMonoid {π : IdealSheaf k K} {R' : Subalgebra k K} [IsRegularLocalRing R'] {s : ℕ} {x : Fin s → R'} (hx : IsPartOfRegularSystemOfParameters x)
    {α : Fin s → ℕ} (hα : ∀ i, 1 ≤ α i) (hπ : π R' = spanIn R' {((∏ i, x i ^ α i : R') : K)}) :
    (∀ m : R', (m : K) ∈ boundaryMonoid π R' → ∃ (a : Fin s → ℕ) (u : R'), IsUnit u ∧ m = (∏ i, x i ^ a i) * u) ∧
      ∀ i, (x i : K) ∈ boundaryMonoid π R' := by
  obtain ⟨hp, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial.prime_and_not_dvd_of_isPartOfRegularSystemOfParameters x hx
  have : IsDomain R' := inferInstance
  refine ⟨fun m hm => ?_, fun i => ⟨(x i).2, fun h => (hp i).ne_zero (Subtype.ext h), fun f hf => ?_⟩⟩
  · obtain ⟨-, N, hN⟩ := hm.2.2 (hπ ▸ Submodule.subset_span rfl : ((∏ i, x i ^ α i : R') : K) ∈ π R')
    obtain ⟨t, ht⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial.mem_spanIn_singleton.1 hN
    obtain ⟨γ, b, c, h1, h2⟩ := exists_factor_of_mul_eq_mul_prod_pow hp (fun i => α i * N) Finset.univ m t 1 (Subtype.ext (by
      simp only [pow_mul, Finset.prod_pow, one_mul]
      exact ((mul_comm _ _).trans ht.symm :)))
    exact ⟨γ, b, IsUnit.of_mul_eq_one c h1.symm, h2⟩
  · obtain ⟨t, rfl⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial.mem_spanIn_singleton.1 (hπ ▸ hf)
    obtain ⟨d, hd⟩ := (dvd_pow_self (x i) (by have := hα i; omega : α i ≠ 0)).trans
      (Finset.dvd_prod_of_mem (fun i => x i ^ α i) (Finset.mem_univ i))
    exact ⟨mul_mem t.2 (Subtype.prop _), 1, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial.mem_spanIn_singleton.2 ⟨t * d, by rw [hd]; push_cast; ring⟩⟩

variable {Rs : Subalgebra k K} (sc : LogLiftChart sd Rs)

theorem monomial_mem_centerIdeal : sc.C'.monomial ∈ sc.z := sc.ccz (Ideal.subset_span (by simp))
theorem natCast_mem_centerIdeal : (p : sc.S') ∈ sc.z := sc.ccz (Ideal.subset_span (by simp))

instance instIsPrimeCenterIdeal : (quotientPrime sc.C' sc.z).IsPrime := quotientPrime_isPrime _ _ (definingEquation_mem_of_mem _ _ (natCast_mem_centerIdeal sc) (monomial_mem_centerIdeal sc))

theorem exists_localRingHom_and_regular_coords [FaithfulSMul k K] (ps : sd.HasCenters V) (hs : IsSncAt sd.boundaryIdeal Rs) {s : ℕ} {ι : Fin s → Fin n} (hι : Function.Injective ι)
    (hι' : ∀ l, l ∈ sc.C'.xs ↔ ∃ i, ι i = l) :
    ∃ (h : sc.A' ≤ Rs) (_ : IsRegularLocalRing Rs) (ρs : Rs →+* Localization.AtPrime (quotientPrime sc.C' sc.z)),
      (∀ a : sc.A', ρs (Subalgebra.inclusion h a) = algebraMap _ _ (sc.familyProperties.ι a)) ∧
      (maximalIdeal Rs).map ρs = maximalIdeal _ ∧ (∀ y, ∃ r, y - ρs r ∈ maximalIdeal _) ∧
      IsPartOfRegularSystemOfParameters (fun i => Subalgebra.inclusion h (sc.x' (ι i))) ∧
      sd.boundaryIdeal Rs = spanIn Rs {((∏ i, Subalgebra.inclusion h (sc.x' (ι i)) ^ sc.C'.α (ι i) : Rs) : K)} := by
  classical
  have hb := sd.b0.base
  have h : sc.A' ≤ Rs := (hb.spec_iff.1 sc.mem).2.1
  have hreg := sd.b0.sncReg K _ Rs ⟨_, sc.chart, sc.mem⟩ hs
  obtain ⟨q, hq, hqU, -, hloc⟩ := hb.atPrime h sc.mem
  let _ : Algebra sc.A' Rs := (Subalgebra.inclusion h).toRingHom.toAlgebra
  have hF := definingEquation_mem_of_mem _ _ (natCast_mem_centerIdeal sc) (monomial_mem_centerIdeal sc)
  have hzq : ∀ a : sc.A', sc.familyProperties.ι a ∈ quotientPrime sc.C' sc.z ↔ a ∈ q := fun a => by
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (sc.familyProperties.ι a)
    rw [hqU, ← sc.hz a s hs, ← hs, mk_mem_quotientPrime_iff _ hF]
  have mm := fun b => IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime (quotientPrime sc.C' sc.z)) (quotientPrime sc.C' sc.z) b
  have uu := fun b => IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime (quotientPrime sc.C' sc.z)) (quotientPrime sc.C' sc.z) b
  let ρs : Rs →+* Localization.AtPrime (quotientPrime sc.C' sc.z) := IsLocalization.lift (M := q.primeCompl)
    (g := (algebraMap _ _).comp sc.familyProperties.ι) fun y => (uu _).2 fun hy => y.2 ((hzq _).1 hy)
  have hρ : ∀ a : sc.A', ρs (algebraMap sc.A' Rs a) = algebraMap _ _ (sc.familyProperties.ι a) := fun a => IsLocalization.lift_eq _ a
  have hx := MonomialUniformizer.toQuotient_prod_pow_exponent_eq_monomial sc.familyProperties sc.x' fun i _ => sc.hx i
  have hxz : Ideal.Quotient.mk _ sc.C'.monomial ∈ quotientPrime sc.C' sc.z := (mk_mem_quotientPrime_iff _ hF _).2 (monomial_mem_centerIdeal sc)
  have ap : ∀ b : ChartQuotient sc.C', ∃ a y, b = sc.familyProperties.ι a + sc.familyProperties.ι (∏ i, sc.x' i ^ sc.C'.α i) * y := fun b => by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨a, y, e⟩ := (sc.familyProperties.modπ 1).1 s
    exact ⟨a, Ideal.Quotient.mk _ y, by rw [hx, ← map_mul, ← pow_one sc.C'.monomial, ← e]; ring⟩
  have hmq : ∀ a ∈ q, algebraMap _ _ (sc.familyProperties.ι a) ∈ (maximalIdeal Rs).map ρs := fun a ha =>
    hρ a ▸ Ideal.mem_map_of_mem _ ((IsLocalization.AtPrime.to_map_mem_maximal_iff Rs q a).2 ha)
  have hm : (maximalIdeal Rs).map ρs = maximalIdeal _ := by
    refine le_antisymm ?_ ?_
    · rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q Rs, Ideal.map_map, Ideal.map_le_iff_le_comap]
      exact fun a ha => show ρs (algebraMap _ _ a) ∈ _ from hρ a ▸ (mm _).2 ((hzq a).2 ha)
    · rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
      intro b hb'
      obtain ⟨a, y, rfl⟩ := ap b
      rw [Ideal.mem_comap, map_add, map_mul]
      exact add_mem (hmq a ((hzq a).1 ((Ideal.add_mem_iff_left _ (Ideal.mul_mem_right _ _ (hx ▸ hxz))).1 hb')))
        (Ideal.mul_mem_right _ _ (hmq _ ((hzq _).1 (hx ▸ hxz))))
  refine ⟨h, hreg, ρs, hρ, hm, fun y => ?_, ?_, ?_⟩
  · obtain ⟨⟨b, c⟩, e⟩ := IsLocalization.surj (quotientPrime sc.C' sc.z).primeCompl y
    obtain ⟨a, y₁, e₁⟩ := ap b
    obtain ⟨a', y₂, e₂⟩ := ap c
    have ha' : a' ∉ q := fun hh => c.2 (e₂ ▸ add_mem ((hzq _).2 hh) (Ideal.mul_mem_right _ _ (hx ▸ hxz)))
    obtain ⟨v, hv⟩ := ((IsLocalization.AtPrime.isUnit_to_map_iff Rs q a').2 ha').exists_right_inv
    have hv' := congrArg ρs hv
    rw [map_mul, hρ, map_one] at hv'
    refine ⟨algebraMap _ _ a * v, ?_⟩
    have := Ideal.mul_mem_right ((algebraMap _ _ y₁ - y * algebraMap _ _ y₂) * ρs v) _ ((mm _).2 (hx ▸ hxz))
    convert this using 1
    simp only [e₁, e₂, map_add, map_mul] at e
    rw [map_mul, hρ]
    linear_combination (ρs v) * e - y * hv'
  · obtain ⟨-, -, _, -, hr⟩ := chartEquationQuotientIsRegularComplete (FlatnessAndRegularity.kunzRegularity p) n _ sc.C' sc.C'.g sc.z (natCast_mem_centerIdeal sc) (monomial_mem_centerIdeal sc)
    have hxq : ∀ i, sc.C'.coord (ι i) ∈ sc.z := fun i => (sc.hz _ _ (sc.hx _).symm).2 (sc.small _ ((hι' _).2 ⟨i, rfl⟩))
    obtain ⟨-, h2⟩ := (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.GradedChartRing.isPartOfRegularSystemOfParameters_iff _).1 (hr s ι hι fun i => ⟨(hι' _).2 ⟨i, rfl⟩, hxq i⟩)
    refine (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.GradedChartRing.isPartOfRegularSystemOfParameters_iff _).2 ⟨fun i => (IsLocalization.AtPrime.to_map_mem_maximal_iff Rs q _).2
      ((hqU _).2 (sc.small _ ((hι' _).2 ⟨i, rfl⟩))), fun c hc l => ?_⟩
    have h3 := Ideal.mem_map_of_mem ρs hc
    rw [Ideal.map_pow, hm, map_sum] at h3
    rw [Finset.sum_congr rfl fun i _ => show ρs (c i * Subalgebra.inclusion h (sc.x' (ι i))) =
      ρs (c i) * algebraMap (ChartQuotient sc.C') _ (Ideal.Quotient.mk _ (sc.C'.coord (ι i))) by
        rw [map_mul]; exact congrArg _ ((hρ _).trans (congrArg _ (sc.hx _)))] at h3
    have h4 := h2 (fun i => ρs (c i)) h3 l
    exact fun hu => h4 (hu.map ρs)
  · have e : (∏ i, sc.x' (ι i) ^ sc.C'.α (ι i)) = ∏ l, sc.x' l ^ sc.C'.α l := by
      rw [← Finset.prod_image (s := Finset.univ) (f := fun l => sc.x' l ^ sc.C'.α l) fun _ _ _ _ h => hι h]
      exact Finset.prod_subset (Finset.subset_univ _) fun l _ hl => by
        rw [sc.C'.α_zero l fun hh => hl (by simpa using (hι' l).1 hh), pow_zero]
    obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.1 sc.pi
    have e2 : ((∏ i, Subalgebra.inclusion h (sc.x' (ι i)) ^ sc.C'.α (ι i) : Rs) : K) = (sd.π : K) * (u : sc.A') := by
      have := congrArg (fun a : sc.A' => (a : K)) (e.trans hu.symm)
      simpa using this
    rw [ps.pi Rs (sc.sub sc.mem), e2]
    ext f
    simp only [Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial.mem_spanIn_singleton]
    have e3 : (((u⁻¹ : sc.A'ˣ) : sc.A') : K) * ((u : sc.A') : K) = 1 := by
      rw [← Subalgebra.coe_mul, Units.inv_mul]; rfl
    exact ⟨fun ⟨t, ht⟩ => ⟨t * Subalgebra.inclusion h ↑u⁻¹, by
        rw [ht]; show _ = (t : K) * ((u⁻¹ : sc.A'ˣ) : sc.A') * _; linear_combination (-(t : K) * sd.π) * e3⟩,
      fun ⟨t, ht⟩ => ⟨t * Subalgebra.inclusion h ↑u, by rw [ht]; show _ = (t : K) * (u : sc.A') * _; ring⟩⟩

end

section
variable {n : ℕ} {S : Type u} [CommRing S] {Co Cs : StrictLogChart p n S} {κ ko Ko ks Ks : Type u} [Field κ] [CommRing ko] [Field Ko]
  [Algebra ko Ko] [CommRing ks] [Field Ks] [Algebra ks Ks] {so : DoubleChartSide p Co κ ko Ko} {ss : DoubleChartSide p Cs κ ks Ks}
  {Ro : Subalgebra ko Ko} {Rs : Subalgebra ks Ks} {sc : LogLiftChart ss Rs}

theorem isExtension_evalOfSpanEq_comp_toRingHom (rd : ChartMapData so Ro sc) {jo : S →+* WittVector p O} {jo' : sc.S' →+* WittVector p O} (ho : LiesOver Co (sc.twistedChart Co) sc.L.Φ jo' jo) :
    so.IsExtension V jo ((evalOfSpanEq (sc.twistedChart Co) jo' ho.1).comp rd.ρ) := fun a h s hs => by
  rw [RingHom.comp_apply, show (⟨a, h⟩ : rd.R₁) = Subalgebra.inclusion rd.le a from rfl, rd.compat a s hs]
  exact Ideal.Quotient.eq.2 (ho.2 s)

theorem exists_isExtension_comp_chartMap_of_liesOver (po : so.HasCenters V) {rd : ChartMapData so Ro sc} (hf : ChartMapProperties rd) [(quotientPrime (sc.twistedChart Co) sc.z).IsPrime]
    (ρz : Ro →+* Localization.AtPrime (quotientPrime (sc.twistedChart Co) sc.z))
    (hρ : ∀ (a : rd.R₁) (h : (a : Ko) ∈ Ro), ρz ⟨a, h⟩ = algebraMap _ _ (rd.ρ a)) {jo : S →+* WittVector p O} {jo' : sc.S' →+* WittVector p O}
    (hj : LiesOnChart V Co jo) (hc : so.IsCenter V jo Ro) (ho : LiesOver Co (sc.twistedChart Co) sc.L.Φ jo' jo) :
    ∃ η : Localization.AtPrime (quotientPrime (sc.twistedChart Co) sc.z) →+* UntiltRing V (jo (Co.definingEquation p)),
      (∀ s, η (algebraMap (ChartQuotient (sc.twistedChart Co)) _ (Ideal.Quotient.mk _ s)) = Ideal.Quotient.mk _ (jo' s)) ∧
      so.IsExtension V jo (η.comp ρz) := by
  obtain ⟨R', -, h2, h3, -⟩ := po.ofExt jo rd.R₁ _ hj rd.chart rd.sub rd.le (isExtension_evalOfSpanEq_comp_toRingHom rd ho)
  obtain rfl : R' = Ro := po.uniq jo _ _ hj h2 hc
  obtain ⟨w, hw, hwc⟩ := hc.2
  have hle : rd.R₁ ≤ R' := MonomialUniformizer.le_of_mem_spec hf.mem
  have hx : rd.ρ (Subalgebra.inclusion rd.le so.π) ∈ quotientPrime (sc.twistedChart Co) sc.z :=
    (Ideal.span_singleton_le_iff_mem _).1 (hf.pi ▸ (Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_map_of_mem _ (monomial_mem_centerIdeal sc)))
  have hz := hf.inj _ ((untiltMaximalIdeal hj.isDistinguished_definingEquation).comap (evalOfSpanEq (sc.twistedChart Co) jo' ho.1)) inferInstance inferInstance hx (Ideal.ext fun a => by
    rw [Ideal.mem_comap, hf.hz, ← (hwc.2 a (hle a.2)).2, h3 w hw a]
    exact_mod_cast Iff.rfl)
  obtain ⟨η, hη⟩ := exists_ringHom_localization_comp_eq_evalOfSpanEq (sc.twistedChart Co) (quotientPrime (sc.twistedChart Co) sc.z) hj.isDistinguished_definingEquation jo' ho.1 fun s hs => by
    rw [hz]; exact (untiltRingNorm_mk V hj.isDistinguished_definingEquation _).trans_lt hs
  refine ⟨η, fun s => hη _, fun a h s hs => ?_⟩
  exact ((congrArg η (hρ ⟨a, rd.le a.2⟩ h)).trans (hη _)).trans (isExtension_evalOfSpanEq_comp_toRingHom rd ho a (rd.le a.2) s hs)

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence.UnitBall
