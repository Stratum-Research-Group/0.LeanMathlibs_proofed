import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.StableCharts.SeriesExtension
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
namespace LawPowerSeries
open Desingularization.SemistableReduction.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

section
variable {R : Type*} [CommRing R]

noncomputable def lawPolynomialOption (c : R) : MvPolynomial (Option Unit) R :=
  MvPolynomial.X none + MvPolynomial.X (some ()) + MvPolynomial.C c * MvPolynomial.X none * MvPolynomial.X (some ())

noncomputable def lawPolynomialFin (c : R) : MvPolynomial (Fin 2) R :=
  MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.C c * MvPolynomial.X 0 * MvPolynomial.X 1

def finTwoToOption : Fin 2 → Option Unit := fun i => if i = 0 then none else some ()

theorem finTwoToOption_injective : Function.Injective finTwoToOption := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [finTwoToOption]

theorem rename_lawPolynomialFin (c : R) : MvPolynomial.rename finTwoToOption (lawPolynomialFin c) = lawPolynomialOption c := by
  simp [lawPolynomialFin, lawPolynomialOption, finTwoToOption]

theorem groupLawCoeff_eq_coeff_lawPolynomialOption_pow {F : Type*} [Field F] (c : F) (e e₁ e₂ : ℕ) : groupLawCoeff c e e₁ e₂ =
    MvPolynomial.coeff ((Finsupp.single () e₂).optionElim e₁) (lawPolynomialOption c ^ e) := by
  have hy : (Finsupp.single () e₂).optionElim e₁ =
      (Finsupp.single (0 : Fin 2) e₁ + Finsupp.single (1 : Fin 2) e₂).mapDomain finTwoToOption := by
    ext i
    rcases i with _ | ⟨⟩
    · simp [Finsupp.mapDomain_add, Finsupp.mapDomain_single, finTwoToOption]
    · simp [Finsupp.mapDomain_add, Finsupp.mapDomain_single, finTwoToOption]
  rw [hy, ← rename_lawPolynomialFin, ← map_pow, MvPolynomial.coeff_rename_mapDomain finTwoToOption finTwoToOption_injective]
  rfl

noncomputable def lawPowerSeries (c : R) : MvPowerSeries (Option Unit) R := (lawPolynomialOption c : MvPowerSeries (Option Unit) R)

theorem constantCoeff_lawPowerSeries (c : R) : MvPowerSeries.constantCoeff (lawPowerSeries c) = 0 := by
  simp [lawPowerSeries, lawPolynomialOption]

theorem hasSubst_lawPowerSeries (c : R) : PowerSeries.HasSubst (lawPowerSeries c) :=
  PowerSeries.HasSubst.of_constantCoeff_zero (constantCoeff_lawPowerSeries c)

theorem coeff_lawPowerSeries_pow (c : R) (d : ℕ) (y : Option Unit →₀ ℕ) :
    MvPowerSeries.coeff y (lawPowerSeries c ^ d) = MvPolynomial.coeff y (lawPolynomialOption c ^ d) := by
  rw [lawPowerSeries, ← MvPolynomial.coe_pow, MvPolynomial.coeff_coe]

theorem coeff_lawPowerSeries_pow_eq_zero_of_degree_lt (c : R) {d : ℕ} {y : Option Unit →₀ ℕ} (h : y.degree < d) :
    MvPowerSeries.coeff y (lawPowerSeries c ^ d) = 0 :=
  MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast h)
    (MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero d (constantCoeff_lawPowerSeries c)))

theorem degree_optionElim_single (e₁ e₂ : ℕ) :
    ((Finsupp.single () e₂).optionElim e₁).degree = e₁ + e₂ := by
  rw [Finsupp.degree_eq_sum, Fintype.sum_option]
  simp

end

theorem map_coeff_lawPolynomialOption_pow {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (c : R) (d : ℕ)
    (y : Option Unit →₀ ℕ) :
    φ (MvPolynomial.coeff y (lawPolynomialOption c ^ d)) = MvPolynomial.coeff y (lawPolynomialOption (φ c) ^ d) := by
  rw [← MvPolynomial.coeff_map, map_pow]
  congr 2
  simp [lawPolynomialOption]

section
variable {L : IntermediateField k Ω} {m : ℕ} {b : Fin m → Ω} {r : Fin m → ℝ≥0}

theorem seriesExtensionAlgHom_baseInclusion (A : FormalFlow L) (hr : ∀ i, 0 < r i) (hG : IsGaussTuple (normValuation Ω) L.val b r) (f : L) :
    seriesExtensionAlgHom A.τ hr hG A.τ0 (baseInclusion b f) = PowerSeries.map (baseInclusion b) (A.τ f) :=
  seriesExtensionRingHom_baseInclusion A.τ hr hG A.τ0 f

theorem seriesExtensionAlgHom_adjoinedElement (A : FormalFlow L) (hr : ∀ i, 0 < r i) (hG : IsGaussTuple (normValuation Ω) L.val b r) (i : Fin m) :
    seriesExtensionAlgHom A.τ hr hG A.τ0 (adjoinedElement (L := L) b i) = PowerSeries.C (adjoinedElement b i) :=
  seriesExtensionRingHom_adjoinedElement A.τ hr hG A.τ0 i

theorem powerSeriesCoeff_seriesExtensionAlgHom_baseInclusion (A : FormalFlow L) (hr : ∀ i, 0 < r i) (hG : IsGaussTuple (normValuation Ω) L.val b r) (e : ℕ)
    (f : L) :
    powerSeriesCoeff (seriesExtensionAlgHom A.τ hr hG A.τ0) e (baseInclusion b f) = powerSeriesCoeff A.τ e f := by
  simp [powerSeriesCoeff, seriesExtensionAlgHom_baseInclusion, PowerSeries.coeff_map]

theorem powerSeriesCoeff_seriesExtensionAlgHom_adjoinedElement (A : FormalFlow L) (hr : ∀ i, 0 < r i) (hG : IsGaussTuple (normValuation Ω) L.val b r) (e : ℕ)
    (i : Fin m) :
    powerSeriesCoeff (seriesExtensionAlgHom A.τ hr hG A.τ0) e (adjoinedElement (L := L) b i) = if e = 0 then b i else 0 := by
  simp only [powerSeriesCoeff, seriesExtensionAlgHom_adjoinedElement, PowerSeries.coeff_C]
  split_ifs <;> simp

theorem powerSeriesCoeff_coeff_seriesExtensionAlgHom_eq_sum (A : FormalFlow L) (hr : ∀ i, 0 < r i) (hG : IsGaussTuple (normValuation Ω) L.val b r) (f : adjoinTuple L b)
    (e₁ e₂ : ℕ) :
    powerSeriesCoeff (seriesExtensionAlgHom A.τ hr hG A.τ0) e₂ (PowerSeries.coeff e₁ (seriesExtensionAlgHom A.τ hr hG A.τ0 f)) =
      ∑ e ∈ Finset.range (e₁ + e₂ + 1), powerSeriesCoeff (seriesExtensionAlgHom A.τ hr hG A.τ0) e f *
        groupLawCoeff ((baseInclusion b A.lawc : adjoinTuple L b) : Ω) e e₁ e₂ := by
  set T := seriesExtensionAlgHom A.τ hr hG A.τ0 with hT
  set c : adjoinTuple L b := baseInclusion b A.lawc with hc
  let Lh : adjoinTuple L b →+* PowerSeries (PowerSeries (adjoinTuple L b)) :=
    (PowerSeries.map T.toRingHom).comp T.toRingHom
  let Rh : adjoinTuple L b →+* PowerSeries (PowerSeries (adjoinTuple L b)) :=
    (MvPowerSeries.optionEquivLeft Unit (adjoinTuple L b)).toRingHom.comp
      ((PowerSeries.substAlgHom (hasSubst_lawPowerSeries c)).toRingHom.comp T.toRingHom)
  have hL : ∀ x n e2, ((PowerSeries.coeff e2 (PowerSeries.coeff n (Lh x)) : adjoinTuple L b) : Ω) =
      powerSeriesCoeff T e2 (PowerSeries.coeff n (T x)) := by
    intro x n e2
    simp [Lh, PowerSeries.coeff_map, powerSeriesCoeff]
  have hR : ∀ x n e2, ((PowerSeries.coeff e2 (PowerSeries.coeff n (Rh x)) : adjoinTuple L b) : Ω) =
      ∑ e ∈ Finset.range (n + e2 + 1), powerSeriesCoeff T e x * groupLawCoeff (c : Ω) e n e2 := by
    intro x n e2
    change ((MvPowerSeries.coeff (Finsupp.single () e2) (PowerSeries.coeff n
      (MvPowerSeries.optionEquivLeft Unit (adjoinTuple L b)
        (PowerSeries.substAlgHom (hasSubst_lawPowerSeries c) (T x)))) : adjoinTuple L b) : Ω) = _
    rw [MvPowerSeries.coeff_coeff_optionEquivLeft, PowerSeries.coe_substAlgHom,
      PowerSeries.coeff_subst (hasSubst_lawPowerSeries c)]
    rw [finsum_eq_sum_of_support_subset (s := Finset.range (n + e2 + 1))]
    · refine (map_sum (adjoinTuple L b).val _ _).trans ?_
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [smul_eq_mul, map_mul, coeff_lawPowerSeries_pow, groupLawCoeff_eq_coeff_lawPolynomialOption_pow]
      congr 1
      exact map_coeff_lawPolynomialOption_pow (adjoinTuple L b).val.toRingHom c d _
    · intro d hd
      rw [Function.mem_support] at hd
      rw [Finset.coe_range, Set.mem_Iio]
      by_contra hn
      apply hd
      rw [coeff_lawPowerSeries_pow_eq_zero_of_degree_lt c (by rw [degree_optionElim_single]; omega), smul_zero]
  have hEq : Lh = Rh := by
    apply adjoinTuple_ringHom_ext
    · intro g
      ext n e2
      change ((PowerSeries.coeff e2 (PowerSeries.coeff n (Lh (baseInclusion b g))) : adjoinTuple L b) : Ω) =
        ((PowerSeries.coeff e2 (PowerSeries.coeff n (Rh (baseInclusion b g))) : adjoinTuple L b) : Ω)
      rw [hL, hR]
      have h1 : PowerSeries.coeff n (T (baseInclusion b g)) = baseInclusion b (PowerSeries.coeff n (A.τ g)) := by
        rw [hT, seriesExtensionAlgHom_baseInclusion, PowerSeries.coeff_map]
      rw [h1, powerSeriesCoeff_seriesExtensionAlgHom_baseInclusion, A.law g n e2]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [powerSeriesCoeff_seriesExtensionAlgHom_baseInclusion]
      rfl
    · intro i
      ext n e2
      change ((PowerSeries.coeff e2 (PowerSeries.coeff n (Lh (adjoinedElement b i))) : adjoinTuple L b) : Ω) =
        ((PowerSeries.coeff e2 (PowerSeries.coeff n (Rh (adjoinedElement b i))) : adjoinTuple L b) : Ω)
      rw [hL, hR, Finset.sum_eq_single 0]
      · rw [powerSeriesCoeff_seriesExtensionAlgHom_adjoinedElement, if_pos rfl, hT, seriesExtensionAlgHom_adjoinedElement, PowerSeries.coeff_C]
        simp only [groupLawCoeff, pow_zero, MvPolynomial.coeff_one]
        by_cases hn : n = 0
        · subst hn
          rw [if_pos rfl, powerSeriesCoeff_seriesExtensionAlgHom_adjoinedElement]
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
          have : powerSeriesCoeff T e2 0 = 0 := by simp [powerSeriesCoeff]
          rw [this, if_neg]
          · simp
          intro h
          apply hn
          have := congrArg (fun x => x 0) h
          simpa using this.symm
      · intro e _ he
        rw [powerSeriesCoeff_seriesExtensionAlgHom_adjoinedElement, if_neg he, zero_mul]
      · intro h
        simp at h
  have key := congrArg (fun F => ((PowerSeries.coeff e₂ (PowerSeries.coeff e₁ F) : adjoinTuple L b) : Ω))
    (RingHom.congr_fun hEq f)
  rw [hL, hR] at key
  exact key

end

end LawPowerSeries
end Desingularization.SemistableReduction.FormalFlows
