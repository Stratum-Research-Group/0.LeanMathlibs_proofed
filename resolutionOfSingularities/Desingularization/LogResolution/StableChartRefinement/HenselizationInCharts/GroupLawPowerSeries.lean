import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.ExtendedTaylorMap
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace ExpansionCoefficients
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

section
variable {R : Type*} [CommRing R]

noncomputable def lawPolynomialOption (c : R) : MvPolynomial (Option Unit) R :=
  MvPolynomial.X none + MvPolynomial.X (some ()) + MvPolynomial.C c * MvPolynomial.X none * MvPolynomial.X (some ())

noncomputable def lawPolynomialFinTwo (c : R) : MvPolynomial (Fin 2) R :=
  MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.C c * MvPolynomial.X 0 * MvPolynomial.X 1

def finTwoToOptionUnit : Fin 2 → Option Unit := fun i => if i = 0 then none else some ()

theorem finTwoToOptionUnit_injective : Function.Injective finTwoToOptionUnit := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [finTwoToOptionUnit]

theorem rename_lawPolynomialFinTwo (c : R) : MvPolynomial.rename finTwoToOptionUnit (lawPolynomialFinTwo c) = lawPolynomialOption c := by
  simp [lawPolynomialFinTwo, lawPolynomialOption, finTwoToOptionUnit]

theorem groupLawCoeff_eq {F : Type*} [Field F] (c : F) (e e₁ e₂ : ℕ) : groupLawCoeff c e e₁ e₂ =
    MvPolynomial.coeff ((Finsupp.single () e₂).optionElim e₁) (lawPolynomialOption c ^ e) := by
  have hy : (Finsupp.single () e₂).optionElim e₁ =
      (Finsupp.single (0 : Fin 2) e₁ + Finsupp.single (1 : Fin 2) e₂).mapDomain finTwoToOptionUnit := by
    ext i
    rcases i with _ | ⟨⟩
    · simp [Finsupp.mapDomain_add, Finsupp.mapDomain_single, finTwoToOptionUnit]
    · simp [Finsupp.mapDomain_add, Finsupp.mapDomain_single, finTwoToOptionUnit]
  rw [hy, ← rename_lawPolynomialFinTwo, ← map_pow, MvPolynomial.coeff_rename_mapDomain finTwoToOptionUnit finTwoToOptionUnit_injective]
  rfl

noncomputable def lawPowerSeries (c : R) : MvPowerSeries (Option Unit) R := (lawPolynomialOption c : MvPowerSeries (Option Unit) R)

theorem constantCoeff_lawPowerSeries (c : R) : MvPowerSeries.constantCoeff (lawPowerSeries c) = 0 := by
  simp [lawPowerSeries, lawPolynomialOption]

theorem hasSubst_lawPowerSeries (c : R) : PowerSeries.HasSubst (lawPowerSeries c) :=
  PowerSeries.HasSubst.of_constantCoeff_zero (constantCoeff_lawPowerSeries c)

theorem coeff_lawPowerSeries_pow (c : R) (d : ℕ) (y : Option Unit →₀ ℕ) :
    MvPowerSeries.coeff y (lawPowerSeries c ^ d) = MvPolynomial.coeff y (lawPolynomialOption c ^ d) := by
  rw [lawPowerSeries, ← MvPolynomial.coe_pow, MvPolynomial.coeff_coe]

theorem coeff_lawPowerSeries_pow_eq_zero (c : R) {d : ℕ} {y : Option Unit →₀ ℕ} (h : y.degree < d) :
    MvPowerSeries.coeff y (lawPowerSeries c ^ d) = 0 :=
  MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast h)
    (MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero d (constantCoeff_lawPowerSeries c)))

theorem degree_optionElim_single (e₁ e₂ : ℕ) : ((Finsupp.single () e₂).optionElim e₁).degree = e₁ + e₂ := by
  rw [Finsupp.degree_eq_sum, Fintype.sum_option]
  simp

end

theorem map_coeff_lawPolynomialOption {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (c : R) (d : ℕ) (y : Option Unit →₀ ℕ) :
    φ (MvPolynomial.coeff y (lawPolynomialOption c ^ d)) = MvPolynomial.coeff y (lawPolynomialOption (φ c) ^ d) := by
  rw [← MvPolynomial.coeff_map, map_pow]
  congr 2
  simp [lawPolynomialOption]

section
variable {L : IntermediateField k Ω} {m : ℕ} {b : Fin m → Ω} {r : Fin m → ℝ≥0}

theorem extendedTaylorAlgHom_inclusion (A : PowerSeriesFlow L) (hr : ∀ i, 0 < r i) (hG : IsGaussPoint (normValuation Ω) L.val b r) (f : L) :
    extendedTaylorAlgHom A.τ hr hG A.τ0 (inclusion b f) = PowerSeries.map (inclusion b) (A.τ f) := extendedTaylorRingHom_inclusion A.τ hr hG A.τ0 f

theorem extendedTaylorAlgHom_familyElem (A : PowerSeriesFlow L) (hr : ∀ i, 0 < r i) (hG : IsGaussPoint (normValuation Ω) L.val b r) (i : Fin m) :
    extendedTaylorAlgHom A.τ hr hG A.τ0 (familyElem (L := L) b i) = PowerSeries.C (familyElem b i) := extendedTaylorRingHom_familyElem A.τ hr hG A.τ0 i

theorem expansionCoeff_extendedTaylorAlgHom_inclusion (A : PowerSeriesFlow L) (hr : ∀ i, 0 < r i) (hG : IsGaussPoint (normValuation Ω) L.val b r) (e : ℕ) (f : L) :
    expansionCoeff (extendedTaylorAlgHom A.τ hr hG A.τ0) e (inclusion b f) = expansionCoeff A.τ e f := by
  simp [expansionCoeff, extendedTaylorAlgHom_inclusion, PowerSeries.coeff_map]

theorem expansionCoeff_extendedTaylorAlgHom_familyElem (A : PowerSeriesFlow L) (hr : ∀ i, 0 < r i) (hG : IsGaussPoint (normValuation Ω) L.val b r) (e : ℕ) (i : Fin m) :
    expansionCoeff (extendedTaylorAlgHom A.τ hr hG A.τ0) e (familyElem (L := L) b i) = if e = 0 then b i else 0 := by
  simp only [expansionCoeff, extendedTaylorAlgHom_familyElem, PowerSeries.coeff_C]
  split_ifs <;> simp

theorem expansionCoeff_coeff_extendedTaylorAlgHom_eq_sum (A : PowerSeriesFlow L) (hr : ∀ i, 0 < r i) (hG : IsGaussPoint (normValuation Ω) L.val b r) (f : adjoinFamily L b) (e₁ e₂ : ℕ) :
    expansionCoeff (extendedTaylorAlgHom A.τ hr hG A.τ0) e₂ (PowerSeries.coeff e₁ (extendedTaylorAlgHom A.τ hr hG A.τ0 f)) =
      ∑ e ∈ Finset.range (e₁ + e₂ + 1), expansionCoeff (extendedTaylorAlgHom A.τ hr hG A.τ0) e f * groupLawCoeff ((inclusion b A.lawc : adjoinFamily L b) : Ω) e e₁ e₂ := by
  set T := extendedTaylorAlgHom A.τ hr hG A.τ0 with hT
  set c : adjoinFamily L b := inclusion b A.lawc with hc
  let Lh : adjoinFamily L b →+* PowerSeries (PowerSeries (adjoinFamily L b)) := (PowerSeries.map T.toRingHom).comp T.toRingHom
  let Rh : adjoinFamily L b →+* PowerSeries (PowerSeries (adjoinFamily L b)) :=
    (MvPowerSeries.optionEquivLeft Unit (adjoinFamily L b)).toRingHom.comp
      ((PowerSeries.substAlgHom (hasSubst_lawPowerSeries c)).toRingHom.comp T.toRingHom)
  have hL : ∀ x n e2, ((PowerSeries.coeff e2 (PowerSeries.coeff n (Lh x)) : adjoinFamily L b) : Ω) =
      expansionCoeff T e2 (PowerSeries.coeff n (T x)) := by
    intro x n e2
    simp [Lh, PowerSeries.coeff_map, expansionCoeff]
  have hR : ∀ x n e2, ((PowerSeries.coeff e2 (PowerSeries.coeff n (Rh x)) : adjoinFamily L b) : Ω) =
      ∑ e ∈ Finset.range (n + e2 + 1), expansionCoeff T e x * groupLawCoeff (c : Ω) e n e2 := by
    intro x n e2
    change ((MvPowerSeries.coeff (Finsupp.single () e2) (PowerSeries.coeff n
      (MvPowerSeries.optionEquivLeft Unit (adjoinFamily L b) (PowerSeries.substAlgHom (hasSubst_lawPowerSeries c) (T x)))) : adjoinFamily L b) : Ω) = _
    rw [MvPowerSeries.coeff_coeff_optionEquivLeft, PowerSeries.coe_substAlgHom,
      PowerSeries.coeff_subst (hasSubst_lawPowerSeries c)]
    rw [finsum_eq_sum_of_support_subset (s := Finset.range (n + e2 + 1))]
    · refine (map_sum (adjoinFamily L b).val _ _).trans ?_
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [smul_eq_mul, map_mul, coeff_lawPowerSeries_pow, groupLawCoeff_eq]
      congr 1
      exact map_coeff_lawPolynomialOption (adjoinFamily L b).val.toRingHom c d _
    · intro d hd
      rw [Function.mem_support] at hd
      rw [Finset.coe_range, Set.mem_Iio]
      by_contra hn
      apply hd
      rw [coeff_lawPowerSeries_pow_eq_zero c (by rw [degree_optionElim_single]; omega), smul_zero]
  have hEq : Lh = Rh := by
    apply ringHom_ext_adjoinFamily
    · intro g
      ext n e2
      change ((PowerSeries.coeff e2 (PowerSeries.coeff n (Lh (inclusion b g))) : adjoinFamily L b) : Ω) =
        ((PowerSeries.coeff e2 (PowerSeries.coeff n (Rh (inclusion b g))) : adjoinFamily L b) : Ω)
      rw [hL, hR]
      have h1 : PowerSeries.coeff n (T (inclusion b g)) = inclusion b (PowerSeries.coeff n (A.τ g)) := by
        rw [hT, extendedTaylorAlgHom_inclusion, PowerSeries.coeff_map]
      rw [h1, expansionCoeff_extendedTaylorAlgHom_inclusion, A.law g n e2]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [expansionCoeff_extendedTaylorAlgHom_inclusion]
      rfl
    · intro i
      ext n e2
      change ((PowerSeries.coeff e2 (PowerSeries.coeff n (Lh (familyElem b i))) : adjoinFamily L b) : Ω) =
        ((PowerSeries.coeff e2 (PowerSeries.coeff n (Rh (familyElem b i))) : adjoinFamily L b) : Ω)
      rw [hL, hR, Finset.sum_eq_single 0]
      · rw [expansionCoeff_extendedTaylorAlgHom_familyElem, if_pos rfl, hT, extendedTaylorAlgHom_familyElem, PowerSeries.coeff_C]
        simp only [groupLawCoeff, pow_zero, MvPolynomial.coeff_one]
        by_cases hn : n = 0
        · subst hn
          rw [if_pos rfl, expansionCoeff_extendedTaylorAlgHom_familyElem]
          by_cases he : e2 = 0
          · subst he
            simp
          · rw [if_neg he, if_neg]
            · simp
            intro h
            apply he
            have := congrArg (fun x => x 1) h
            simpa using this.symm
        · rw [if_neg hn]
          have : expansionCoeff T e2 0 = 0 := by simp [expansionCoeff]
          rw [this, if_neg]
          · simp
          intro h
          apply hn
          have := congrArg (fun x => x 0) h
          simpa using this.symm
      · intro e _ he
        rw [expansionCoeff_extendedTaylorAlgHom_familyElem, if_neg he, zero_mul]
      · intro h
        simp at h
  have key := congrArg (fun F => ((PowerSeries.coeff e₂ (PowerSeries.coeff e₁ F) : adjoinFamily L b) : Ω))
    (RingHom.congr_fun hEq f)
  rw [hL, hR] at key
  exact key

end

end ExpansionCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
