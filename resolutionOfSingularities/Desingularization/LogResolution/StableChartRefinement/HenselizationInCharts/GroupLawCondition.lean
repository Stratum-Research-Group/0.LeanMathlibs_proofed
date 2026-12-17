import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.RegularLogChart
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.AdditiveLawExpansion
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows
namespace FormalGroupLawCoefficients
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {D : ℕ}

section
variable {R : Type*} [CommRing R]

noncomputable def lawPolynomialOption (c : R) : MvPolynomial (Option Unit) R :=
  MvPolynomial.X none + MvPolynomial.X (some ()) + MvPolynomial.C c * MvPolynomial.X none * MvPolynomial.X (some ())

noncomputable def lawPolynomialFinTwo (c : R) : MvPolynomial (Fin 2) R :=
  MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.C c * MvPolynomial.X 0 * MvPolynomial.X 1

def finTwoToOptionUnit : Fin 2 → Option Unit := fun i => if i = 0 then none else some ()

theorem finTwoToOptionUnit_injective : Function.Injective finTwoToOptionUnit := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all [finTwoToOptionUnit]

theorem rename_lawPolynomialFinTwo (c : R) : MvPolynomial.rename finTwoToOptionUnit (lawPolynomialFinTwo c) = lawPolynomialOption c := by
  simp [lawPolynomialFinTwo, lawPolynomialOption, finTwoToOptionUnit]

theorem groupLawCoeff_eq_coeff_pow {F : Type*} [Field F] (c : F) (e e₁ e₂ : ℕ) : groupLawCoeff c e e₁ e₂ =
    MvPolynomial.coeff ((Finsupp.single () e₂).optionElim e₁) (lawPolynomialOption c ^ e) := by
  have hy : (Finsupp.single () e₂).optionElim e₁ = (Finsupp.single (0 : Fin 2) e₁ + Finsupp.single (1 : Fin 2) e₂).mapDomain finTwoToOptionUnit := by
    ext i
    rcases i with _ | ⟨⟩
    · simp [Finsupp.mapDomain_add, Finsupp.mapDomain_single, finTwoToOptionUnit]
    · simp [Finsupp.mapDomain_add, Finsupp.mapDomain_single, finTwoToOptionUnit]
  rw [hy, ← rename_lawPolynomialFinTwo, ← map_pow, MvPolynomial.coeff_rename_mapDomain finTwoToOptionUnit finTwoToOptionUnit_injective]
  rfl

noncomputable def lawPowerSeries (c : R) : MvPowerSeries (Option Unit) R := (lawPolynomialOption c : MvPowerSeries (Option Unit) R)

theorem constantCoeff_lawPowerSeries (c : R) : MvPowerSeries.constantCoeff (lawPowerSeries c) = 0 := by
  simp [lawPowerSeries, lawPolynomialOption]

theorem hasSubst_lawPowerSeries (c : R) : PowerSeries.HasSubst (lawPowerSeries c) := PowerSeries.HasSubst.of_constantCoeff_zero (constantCoeff_lawPowerSeries c)

theorem coeff_lawPowerSeries_pow (c : R) (d : ℕ) (y : Option Unit →₀ ℕ) :
    MvPowerSeries.coeff y (lawPowerSeries c ^ d) = MvPolynomial.coeff y (lawPolynomialOption c ^ d) := by
  rw [lawPowerSeries, ← MvPolynomial.coe_pow, MvPolynomial.coeff_coe]

theorem coeff_lawPowerSeries_pow_eq_zero_of_degree_lt (c : R) {d : ℕ} {y : Option Unit →₀ ℕ} (h : y.degree < d) :
    MvPowerSeries.coeff y (lawPowerSeries c ^ d) = 0 :=
  MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast h)
    (MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero d (constantCoeff_lawPowerSeries c)))

theorem degree_optionElim_single (e₁ e₂ : ℕ) : ((Finsupp.single () e₂).optionElim e₁).degree = e₁ + e₂ := by
  rw [Finsupp.degree_eq_sum, Fintype.sum_option]; simp

end

theorem map_coeff_lawPolynomialOption_pow {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (c : R) (d : ℕ) (y : Option Unit →₀ ℕ) :
    φ (MvPolynomial.coeff y (lawPolynomialOption c ^ d)) = MvPolynomial.coeff y (lawPolynomialOption (φ c) ^ d) := by
  rw [← MvPolynomial.coeff_map, map_pow]; congr 2; simp [lawPolynomialOption]

def coeffSubring (U : Subalgebra k Ω) : Subring (PowerSeries K) where
  carrier := {p | ∀ e, ((PowerSeries.coeff e p : K) : Ω) ∈ U}
  mul_mem' {a b} ha hb e := by
    change K.val (PowerSeries.coeff e (a * b)) ∈ U
    rw [PowerSeries.coeff_mul, map_sum]
    exact sum_mem fun x _ => by rw [map_mul]; exact mul_mem (ha _) (hb _)
  one_mem' e := by
    simp only [Set.mem_ofPred_eq, PowerSeries.coeff_one]
    split_ifs
    · simp [one_mem]
    · simp [zero_mem]
  add_mem' {a b} ha hb e := by
    simp only [Set.mem_ofPred_eq, map_add, IntermediateField.coe_add] at *; exact add_mem (ha e) (hb e)
  zero_mem' e := by simp [zero_mem]
  neg_mem' {a} ha e := by
    simp only [Set.mem_ofPred_eq, map_neg, IntermediateField.coe_neg] at *; exact neg_mem (ha e)

def SatisfiesLawAt (τ : K →ₐ[k] PowerSeries K) (c : K) (x : K) : Prop :=
  ∀ e₁ e₂, expansionCoeff τ e₂ (PowerSeries.coeff e₁ (τ x)) =
    ∑ e ∈ Finset.range (e₁ + e₂ + 1), expansionCoeff τ e x * groupLawCoeff (c : Ω) e e₁ e₂

theorem expansionCoeff_of_eq_C (τ : K →ₐ[k] PowerSeries K) {z : K} (hz : τ z = PowerSeries.C z) (e : ℕ) :
    expansionCoeff τ e z = if e = 0 then (z : Ω) else 0 := by
  simp only [expansionCoeff, hz, PowerSeries.coeff_C]
  split_ifs <;> simp

theorem satisfiesLawAt_of_eq_C (τ : K →ₐ[k] PowerSeries K) (c : K) {z : K} (hz : τ z = PowerSeries.C z) : SatisfiesLawAt τ c z := by
  intro n e2
  rw [Finset.sum_eq_single 0]
  · rw [expansionCoeff_of_eq_C τ hz, if_pos rfl, hz, PowerSeries.coeff_C]
    simp only [groupLawCoeff, pow_zero, MvPolynomial.coeff_one]
    by_cases hn : n = 0
    · subst hn; rw [if_pos rfl, expansionCoeff_of_eq_C τ hz]
      by_cases he : e2 = 0
      · subst he; simp
      · rw [if_neg he, if_neg]; · simp
        intro h; apply he
        have := congrArg (fun x => x 1) h; simpa using this.symm
    · rw [if_neg hn]
      have : expansionCoeff τ e2 0 = 0 := by simp [expansionCoeff]
      rw [this, if_neg]; · simp
      intro h; apply hn
      have := congrArg (fun x => x 0) h; simpa using this.symm
  · intro e _ he; rw [expansionCoeff_of_eq_C τ hz, if_neg he, zero_mul]
  · intro h; simp at h

theorem satisfiesLawAt_of_satisfiesLawAt_pBasis (τ : K →ₐ[k] PowerSeries K) (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f)
    (p : ℕ) [Fact p.Prime] [CharP K p] (tt : Fin D → K)
    (hpb : ∀ f : K, ∃! a : (Fin D → Fin p) → K, f = ∑ I, (∏ i, tt i ^ (I i : ℕ)) * a I ^ p)
    (c : K) (htt : ∀ i, SatisfiesLawAt τ c (tt i)) (f : K) : SatisfiesLawAt τ c f := by
  set T := τ with hT
  let Lh : K →+* PowerSeries (PowerSeries K) := (PowerSeries.map T.toRingHom).comp T.toRingHom
  let Rh : K →+* PowerSeries (PowerSeries K) :=
    (MvPowerSeries.optionEquivLeft Unit K).toRingHom.comp
      ((PowerSeries.substAlgHom (hasSubst_lawPowerSeries c)).toRingHom.comp T.toRingHom)
  have hL : ∀ x n e2, ((PowerSeries.coeff e2 (PowerSeries.coeff n (Lh x)) : K) : Ω) =
      expansionCoeff T e2 (PowerSeries.coeff n (T x)) := by
    intro x n e2; simp [Lh, PowerSeries.coeff_map, expansionCoeff]
  have hR : ∀ x n e2, ((PowerSeries.coeff e2 (PowerSeries.coeff n (Rh x)) : K) : Ω) =
      ∑ e ∈ Finset.range (n + e2 + 1), expansionCoeff T e x * groupLawCoeff (c : Ω) e n e2 := by
    intro x n e2
    change ((MvPowerSeries.coeff (Finsupp.single () e2) (PowerSeries.coeff n
      (MvPowerSeries.optionEquivLeft Unit K (PowerSeries.substAlgHom (hasSubst_lawPowerSeries c) (T x)))) : K) : Ω) = _
    rw [MvPowerSeries.coeff_coeff_optionEquivLeft, PowerSeries.coe_substAlgHom,
      PowerSeries.coeff_subst (hasSubst_lawPowerSeries c)]
    rw [finsum_eq_sum_of_support_subset (s := Finset.range (n + e2 + 1))]
    · refine (map_sum K.val _ _).trans ?_
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [smul_eq_mul, map_mul, coeff_lawPowerSeries_pow, groupLawCoeff_eq_coeff_pow]
      congr 1
      exact map_coeff_lawPolynomialOption_pow K.val.toRingHom c d _
    · intro d hd
      rw [Function.mem_support] at hd
      rw [Finset.coe_range, Set.mem_Iio]
      by_contra hn
      apply hd
      rw [coeff_lawPowerSeries_pow_eq_zero_of_degree_lt c (by rw [degree_optionElim_single]; omega), smul_zero]
  have hLR : ∀ x, SatisfiesLawAt T c x → Lh x = Rh x := by
    intro x hx
    ext n e2
    change ((PowerSeries.coeff e2 (PowerSeries.coeff n (Lh x)) : K) : Ω) =
      ((PowerSeries.coeff e2 (PowerSeries.coeff n (Rh x)) : K) : Ω)
    rw [hL, hR]; exact hx n e2
  have hEq : Lh = Rh := by
    let E := MvPowerSeries.optionEquivLeft Unit K
    have hc : ∀ F : PowerSeries (PowerSeries K), MvPowerSeries.constantCoeff (E.symm F) =
        PowerSeries.coeff 0 (PowerSeries.coeff 0 F) := fun F => by
      have h := MvPowerSeries.coeff_coeff_optionEquivLeft (E.symm F) 0 0
      rw [show MvPowerSeries.optionEquivLeft Unit K (E.symm F) = F from E.apply_symm_apply F] at h
      have h0 : (0 : Unit →₀ ℕ).optionElim 0 = 0 := by ext i; rcases i with _ | i <;> simp
      rw [h0, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_zero_eq_constantCoeff_apply] at h
      rw [← h, PowerSeries.coeff_zero_eq_constantCoeff_apply (PowerSeries.coeff 0 F)]; rfl
    have h := Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.AdditiveFormalGroupLaw.ringHom_ext_of_pBasis p tt hpb (E.symm.toRingEquiv.toRingHom.comp Lh)
      (E.symm.toRingEquiv.toRingHom.comp Rh) (fun x => by
        change MvPowerSeries.constantCoeff (E.symm (Lh x)) = MvPowerSeries.constantCoeff (E.symm (Rh x))
        rw [hc, hc]
        apply Subtype.ext
        rw [hL x 0 0, hR x 0 0]
        simp [groupLawCoeff, expansionCoeff, hτ0]) (fun i => by
        change E.symm (Lh (tt i)) = E.symm (Rh (tt i))
        rw [hLR _ (htt i)])
    refine RingHom.ext fun x => E.symm.injective ?_
    exact RingHom.congr_fun h x
  intro e₁ e₂
  have key := congrArg (fun F => ((PowerSeries.coeff e₂ (PowerSeries.coeff e₁ F) : K) : Ω)) (RingHom.congr_fun hEq f)
  beta_reduce at key
  rw [hL, hR] at key
  exact key

theorem single_add_single_eq_iff_fin_two (n e2 a b : ℕ) :
    (Finsupp.single (0 : Fin 2) n + Finsupp.single 1 e2 = Finsupp.single 0 a + Finsupp.single 1 b) ↔ n = a ∧ e2 = b := by
  constructor
  · intro h
    have h0 := DFunLike.congr_fun h 0
    have h1 := DFunLike.congr_fun h 1
    simp at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem groupLawCoeff_zero (c : Ω) (n e2 : ℕ) : groupLawCoeff c 0 n e2 = if n = 0 ∧ e2 = 0 then 1 else 0 := by
  simp only [groupLawCoeff, pow_zero, MvPolynomial.coeff_one]
  have : (0 : Fin 2 →₀ ℕ) = Finsupp.single 0 0 + Finsupp.single 1 0 := by simp
  rw [this]
  by_cases h : n = 0 ∧ e2 = 0
  · rw [if_pos ((single_add_single_eq_iff_fin_two _ _ _ _).2 ⟨h.1.symm, h.2.symm⟩), if_pos h]
  · rw [if_neg (fun h' => h (by have := (single_add_single_eq_iff_fin_two _ _ _ _).1 h'; omega)), if_neg h]

theorem groupLawCoeff_one (c : Ω) (n e2 : ℕ) : groupLawCoeff c 1 n e2 =
    (if n = 1 ∧ e2 = 0 then 1 else 0) + (if n = 0 ∧ e2 = 1 then 1 else 0) + c * (if n = 1 ∧ e2 = 1 then 1 else 0) := by
  have hX0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) Ω) = MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 0) 1 := by
    simp [MvPolynomial.X]
  have hX1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) Ω) = MvPolynomial.monomial (Finsupp.single 0 0 + Finsupp.single 1 1) 1 := by
    simp [MvPolynomial.X]
  have hX01 : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) Ω) =
      MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    simp [MvPolynomial.X, MvPolynomial.monomial_mul]
  simp only [groupLawCoeff, pow_one, mul_assoc, MvPolynomial.coeff_add_apply, MvPolynomial.coeff_C_mul]
  rw [hX01, hX0, hX1]
  simp only [MvPolynomial.coeff_monomial, single_add_single_eq_iff_fin_two]
  congr 1
  · congr 1
    · by_cases h : n = 1 ∧ e2 = 0
      · rw [if_pos ⟨h.1.symm, h.2.symm⟩, if_pos h]
      · rw [if_neg (fun h' => h ⟨h'.1.symm, h'.2.symm⟩), if_neg h]
    · by_cases h : n = 0 ∧ e2 = 1
      · rw [if_pos ⟨h.1.symm, h.2.symm⟩, if_pos h]
      · rw [if_neg (fun h' => h ⟨h'.1.symm, h'.2.symm⟩), if_neg h]
  · by_cases h : n = 1 ∧ e2 = 1
    · rw [if_pos ⟨h.1.symm, h.2.symm⟩, if_pos h]
    · rw [if_neg (fun h' => h ⟨h'.1.symm, h'.2.symm⟩), if_neg h]

theorem coeff_C_add_C_mul_X (f ν : K) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.C f + PowerSeries.C ν * PowerSeries.X) =
      if n = 0 then f else if n = 1 then ν else 0 := by
  rcases n with _ | _ | n <;> simp [PowerSeries.coeff_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]

theorem satisfiesLawAt_of_eq_C_add_C_mul_X (τ : K →ₐ[k] PowerSeries K) (c f ν : K)
    (hf : τ f = PowerSeries.C f + PowerSeries.C ν * PowerSeries.X)
    (hν : τ ν = PowerSeries.C ν + PowerSeries.C (c * ν) * PowerSeries.X) : SatisfiesLawAt τ c f := by
  have cf : ∀ e, expansionCoeff τ e f = if e = 0 then (f : Ω) else if e = 1 then (ν : Ω) else 0 := by
    intro e; simp only [expansionCoeff, hf, coeff_C_add_C_mul_X]; split_ifs <;> rfl
  have cν : ∀ e, expansionCoeff τ e ν = if e = 0 then (ν : Ω) else if e = 1 then (c : Ω) * ν else 0 := by
    intro e; simp only [expansionCoeff, hν, coeff_C_add_C_mul_X]; split_ifs <;> simp
  intro n e2
  rw [Finset.sum_eq_add 0 1 zero_ne_one]
  · rw [cf, cf, if_pos rfl, if_neg one_ne_zero, if_pos rfl, groupLawCoeff_zero, groupLawCoeff_one, hf, coeff_C_add_C_mul_X]
    rcases n with _ | _ | n
    · rw [if_pos rfl, cf]
      rcases e2 with _ | _ | e2 <;> simp
    · have h1 : (if (0:ℕ) + 1 = 0 then f else if 0 + 1 = 1 then ν else 0) = ν := by simp
      rw [h1, cν]
      rcases e2 with _ | _ | e2 <;> simp [mul_comm]
    · rw [if_neg (by omega), if_neg (by omega)]
      simp [expansionCoeff]
  · intro e _ he
    rw [cf, if_neg he.1, if_neg he.2, zero_mul]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  · intro h
    have : n = 0 ∧ e2 = 0 := by rw [Finset.mem_range] at h; omega
    rw [this.1, this.2, groupLawCoeff_one]; simp

end FormalGroupLawCoefficients
end Desingularization.LogResolution.FormalFlows
