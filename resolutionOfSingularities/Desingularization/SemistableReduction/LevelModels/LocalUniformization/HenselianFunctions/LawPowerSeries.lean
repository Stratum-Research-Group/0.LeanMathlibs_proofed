import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ExtendedSeries
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace LawPowerSeriesCoefficients
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

section
variable {R : Type*} [CommRing R]

noncomputable def lawPolyOption (c : R) : MvPolynomial (Option Unit) R :=
  MvPolynomial.X none + MvPolynomial.X (some ()) + MvPolynomial.C c * MvPolynomial.X none * MvPolynomial.X (some ())

noncomputable def lawPolyFinTwo (c : R) : MvPolynomial (Fin 2) R :=
  MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.C c * MvPolynomial.X 0 * MvPolynomial.X 1

def finTwoToOptionUnit : Fin 2 → Option Unit := fun i => if i = 0 then none else some ()

theorem finTwoToOptionUnit_injective : Function.Injective finTwoToOptionUnit := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [finTwoToOptionUnit]

theorem rename_lawPolyFinTwo (c : R) : MvPolynomial.rename finTwoToOptionUnit (lawPolyFinTwo c) = lawPolyOption c := by
  simp [lawPolyFinTwo, lawPolyOption, finTwoToOptionUnit]

theorem lawCoeff_eq_coeff_lawPolyOption_pow {F : Type*} [Field F] (c : F) (e e₁ e₂ : ℕ) : lawCoeff c e e₁ e₂ =
    MvPolynomial.coeff ((Finsupp.single () e₂).optionElim e₁) (lawPolyOption c ^ e) := by
  have hy : (Finsupp.single () e₂).optionElim e₁ = (Finsupp.single (0 : Fin 2) e₁ + Finsupp.single (1 : Fin 2) e₂).mapDomain finTwoToOptionUnit := by
    ext i
    rcases i with _ | ⟨⟩
    · simp [Finsupp.mapDomain_add, Finsupp.mapDomain_single, finTwoToOptionUnit]
    · simp [Finsupp.mapDomain_add, Finsupp.mapDomain_single, finTwoToOptionUnit]
  rw [hy, ← rename_lawPolyFinTwo, ← map_pow, MvPolynomial.coeff_rename_mapDomain finTwoToOptionUnit finTwoToOptionUnit_injective]
  rfl

noncomputable def lawPowerSeries (c : R) : MvPowerSeries (Option Unit) R := (lawPolyOption c : MvPowerSeries (Option Unit) R)

theorem constantCoeff_lawPowerSeries (c : R) : MvPowerSeries.constantCoeff (lawPowerSeries c) = 0 := by
  simp [lawPowerSeries, lawPolyOption]

theorem hasSubst_lawPowerSeries (c : R) : PowerSeries.HasSubst (lawPowerSeries c) := PowerSeries.HasSubst.of_constantCoeff_zero (constantCoeff_lawPowerSeries c)

theorem coeff_lawPowerSeries_pow (c : R) (d : ℕ) (y : Option Unit →₀ ℕ) :
    MvPowerSeries.coeff y (lawPowerSeries c ^ d) = MvPolynomial.coeff y (lawPolyOption c ^ d) := by
  rw [lawPowerSeries, ← MvPolynomial.coe_pow, MvPolynomial.coeff_coe]

theorem coeff_lawPowerSeries_pow_eq_zero_of_degree_lt (c : R) {d : ℕ} {y : Option Unit →₀ ℕ} (h : y.degree < d) :
    MvPowerSeries.coeff y (lawPowerSeries c ^ d) = 0 :=
  MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast h)
    (MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero d (constantCoeff_lawPowerSeries c)))

theorem degree_optionElim_single (e₁ e₂ : ℕ) : ((Finsupp.single () e₂).optionElim e₁).degree = e₁ + e₂ := by
  rw [Finsupp.degree_eq_sum, Fintype.sum_option]; simp

end

theorem map_coeff_lawPolyOption_pow {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (c : R) (d : ℕ) (y : Option Unit →₀ ℕ) :
    φ (MvPolynomial.coeff y (lawPolyOption c ^ d)) = MvPolynomial.coeff y (lawPolyOption (φ c) ^ d) := by
  rw [← MvPolynomial.coeff_map, map_pow]; congr 2; simp [lawPolyOption]

section
variable {L : IntermediateField k Ω} {m : ℕ} {b : Fin m → Ω} {r : Fin m → ℝ≥0}

theorem extendedSeriesAlgHom_baseInclusion (A : FormalFlow L) (hr : ∀ i, 0 < r i) (hG : IsGaussTuple (normValuation Ω) L.val b r) (f : L) :
    extendedSeriesAlgHom A.τ hr hG A.τ0 (baseInclusion b f) = PowerSeries.map (baseInclusion b) (A.τ f) := extendedSeriesRingHom_baseInclusion A.τ hr hG A.τ0 f

theorem extendedSeriesAlgHom_adjoinedElem (A : FormalFlow L) (hr : ∀ i, 0 < r i) (hG : IsGaussTuple (normValuation Ω) L.val b r) (i : Fin m) :
    extendedSeriesAlgHom A.τ hr hG A.τ0 (adjoinedElem (L := L) b i) = PowerSeries.C (adjoinedElem b i) := extendedSeriesRingHom_adjoinedElem A.τ hr hG A.τ0 i

theorem seriesCoeff_extendedSeriesAlgHom_baseInclusion (A : FormalFlow L) (hr : ∀ i, 0 < r i) (hG : IsGaussTuple (normValuation Ω) L.val b r) (e : ℕ) (f : L) :
    seriesCoeff (extendedSeriesAlgHom A.τ hr hG A.τ0) e (baseInclusion b f) = seriesCoeff A.τ e f := by
  simp [seriesCoeff, extendedSeriesAlgHom_baseInclusion, PowerSeries.coeff_map]

theorem seriesCoeff_extendedSeriesAlgHom_adjoinedElem (A : FormalFlow L) (hr : ∀ i, 0 < r i) (hG : IsGaussTuple (normValuation Ω) L.val b r) (e : ℕ) (i : Fin m) :
    seriesCoeff (extendedSeriesAlgHom A.τ hr hG A.τ0) e (adjoinedElem (L := L) b i) = if e = 0 then b i else 0 := by
  simp only [seriesCoeff, extendedSeriesAlgHom_adjoinedElem, PowerSeries.coeff_C]
  split_ifs <;> simp

theorem seriesCoeff_coeff_extendedSeriesAlgHom_eq_sum (A : FormalFlow L) (hr : ∀ i, 0 < r i) (hG : IsGaussTuple (normValuation Ω) L.val b r) (f : adjoinParams L b) (e₁ e₂ : ℕ) :
    seriesCoeff (extendedSeriesAlgHom A.τ hr hG A.τ0) e₂ (PowerSeries.coeff e₁ (extendedSeriesAlgHom A.τ hr hG A.τ0 f)) =
      ∑ e ∈ Finset.range (e₁ + e₂ + 1), seriesCoeff (extendedSeriesAlgHom A.τ hr hG A.τ0) e f * lawCoeff ((baseInclusion b A.lawc : adjoinParams L b) : Ω) e e₁ e₂ := by
  set T := extendedSeriesAlgHom A.τ hr hG A.τ0 with hT
  set c : adjoinParams L b := baseInclusion b A.lawc with hc
  let Lh : adjoinParams L b →+* PowerSeries (PowerSeries (adjoinParams L b)) := (PowerSeries.map T.toRingHom).comp T.toRingHom
  let Rh : adjoinParams L b →+* PowerSeries (PowerSeries (adjoinParams L b)) :=
    (MvPowerSeries.optionEquivLeft Unit (adjoinParams L b)).toRingHom.comp
      ((PowerSeries.substAlgHom (hasSubst_lawPowerSeries c)).toRingHom.comp T.toRingHom)
  have hL : ∀ x n e2, ((PowerSeries.coeff e2 (PowerSeries.coeff n (Lh x)) : adjoinParams L b) : Ω) =
      seriesCoeff T e2 (PowerSeries.coeff n (T x)) := by
    intro x n e2; simp [Lh, PowerSeries.coeff_map, seriesCoeff]
  have hR : ∀ x n e2, ((PowerSeries.coeff e2 (PowerSeries.coeff n (Rh x)) : adjoinParams L b) : Ω) =
      ∑ e ∈ Finset.range (n + e2 + 1), seriesCoeff T e x * lawCoeff (c : Ω) e n e2 := by
    intro x n e2
    change ((MvPowerSeries.coeff (Finsupp.single () e2) (PowerSeries.coeff n
      (MvPowerSeries.optionEquivLeft Unit (adjoinParams L b) (PowerSeries.substAlgHom (hasSubst_lawPowerSeries c) (T x)))) : adjoinParams L b) : Ω) = _
    rw [MvPowerSeries.coeff_coeff_optionEquivLeft, PowerSeries.coe_substAlgHom,
      PowerSeries.coeff_subst (hasSubst_lawPowerSeries c)]
    rw [finsum_eq_sum_of_support_subset (s := Finset.range (n + e2 + 1))]
    · refine (map_sum (adjoinParams L b).val _ _).trans ?_
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [smul_eq_mul, map_mul, coeff_lawPowerSeries_pow, lawCoeff_eq_coeff_lawPolyOption_pow]
      congr 1
      exact map_coeff_lawPolyOption_pow (adjoinParams L b).val.toRingHom c d _
    · intro d hd
      rw [Function.mem_support] at hd
      rw [Finset.coe_range, Set.mem_Iio]
      by_contra hn
      apply hd
      rw [coeff_lawPowerSeries_pow_eq_zero_of_degree_lt c (by rw [degree_optionElim_single]; omega), smul_zero]
  have hEq : Lh = Rh := by
    apply ringHom_ext_adjoinParams
    · intro g
      ext n e2
      change ((PowerSeries.coeff e2 (PowerSeries.coeff n (Lh (baseInclusion b g))) : adjoinParams L b) : Ω) =
        ((PowerSeries.coeff e2 (PowerSeries.coeff n (Rh (baseInclusion b g))) : adjoinParams L b) : Ω)
      rw [hL, hR]
      have h1 : PowerSeries.coeff n (T (baseInclusion b g)) = baseInclusion b (PowerSeries.coeff n (A.τ g)) := by
        rw [hT, extendedSeriesAlgHom_baseInclusion, PowerSeries.coeff_map]
      rw [h1, seriesCoeff_extendedSeriesAlgHom_baseInclusion, A.law g n e2]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [seriesCoeff_extendedSeriesAlgHom_baseInclusion]; rfl
    · intro i
      ext n e2
      change ((PowerSeries.coeff e2 (PowerSeries.coeff n (Lh (adjoinedElem b i))) : adjoinParams L b) : Ω) =
        ((PowerSeries.coeff e2 (PowerSeries.coeff n (Rh (adjoinedElem b i))) : adjoinParams L b) : Ω)
      rw [hL, hR, Finset.sum_eq_single 0]
      · rw [seriesCoeff_extendedSeriesAlgHom_adjoinedElem, if_pos rfl, hT, extendedSeriesAlgHom_adjoinedElem, PowerSeries.coeff_C]
        simp only [lawCoeff, pow_zero, MvPolynomial.coeff_one]
        by_cases hn : n = 0
        · subst hn; rw [if_pos rfl, seriesCoeff_extendedSeriesAlgHom_adjoinedElem]
          by_cases he : e2 = 0
          · subst he; simp
          · rw [if_neg he, if_neg]; · simp
            intro h; apply he
            have := congrArg (fun x => x 1) h; simpa using this.symm
        · rw [if_neg hn]
          have : seriesCoeff T e2 0 = 0 := by simp [seriesCoeff]
          rw [this, if_neg]; · simp
          intro h; apply hn
          have := congrArg (fun x => x 0) h; simpa using this.symm
      · intro e _ he; rw [seriesCoeff_extendedSeriesAlgHom_adjoinedElem, if_neg he, zero_mul]
      · intro h; simp at h
  have key := congrArg (fun F => ((PowerSeries.coeff e₂ (PowerSeries.coeff e₁ F) : adjoinParams L b) : Ω)) (RingHom.congr_fun hEq f)
  rw [hL, hR] at key
  exact key

end

end LawPowerSeriesCoefficients
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
