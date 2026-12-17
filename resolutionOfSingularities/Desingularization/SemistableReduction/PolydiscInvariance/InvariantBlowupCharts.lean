import Desingularization.SemistableReduction.PolydiscInvariance.BlowupChartDomination
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations.ChartComesFromInvariantBlowup
universe u

namespace ChartComesFromInvariantBlowup
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem isMonomial_monomialCoord {η : Desingularization.LogRegularModels.SeminormPoint k K} (C0 : LogCoordinateSystem η) (l : Fin C0.r) : C0.IsMonomial (C0.x l) := by
  refine ⟨fun i => if l = i then 1 else 0, ?_⟩
  have hprod : ∏ i, C0.x i ^ (if l = i then (1 : ℤ) else 0) = C0.x l := by
    rw [Finset.prod_eq_single l]
    · simp
    · intro j _ hj
      rw [if_neg (Ne.symm hj), zpow_zero]
    · intro h
      exact absurd (Finset.mem_univ l) h
  rw [hprod, div_self (C0.x_ne l)]
  exact isUnitIn_one _

end ChartComesFromInvariantBlowup

variable (k : Type u) [Field k]

theorem chartComesFromInvariantBlowup_of_coeffSpanProperties (hB : SubalgebraSpectrumProperties k) (hPt : SeminormPointProperties k) (hG : GaussNormProperties k) (hK : CoeffPreservationProperties k) (hSA : CoeffSpanProperties k) (hN : NormalizedBlowupChartDescription k)
    (hR : RegularChartLogCoordCorrespondence k) (hGD : GoodDescendsFromGenericTranslate k) (hMonomialDivisorUnitTimesMonomial : LogCharts.MonomialDivisorUnitTimesMonomial k) (hMonomialUnitExponentZero : LogCharts.MonomialUnitExponentZero k) : ChartComesFromInvariantBlowup k := by
  intro K _ _ η η₁ R₀ P φ C p h1 h2 h3 _h4 h5 h6 h7 h8 h9 h10 h11 h12
  obtain ⟨T, j, z, hTfin, hTR, hjT, hj0, hpT, hkeepT, hzs, hcz, hzpt, hkz, hCz, hgen, hR₀z, hzC, hpj, hden⟩ :=
    exists_normalizedBlowupChart_localization_le_ring hB hPt hG hK hSA hN hR C h1 h2 h3 h5 h6 h7 h8 h9 h10 h12
  have hpz : p ∈ z := hR₀z h10
  have hp0 : p ≠ 0 := ((hR.mon C).2.2.2.1 p p h11 h11).2.2
  have hpC : p ∈ C.R := h9.1 h10
  have hP0 : ∏ i, C.x i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => C.x_ne i
  have hpq : p ∈ Desingularization.LogRegularModels.radical C.R {∏ i, C.x i} :=
    mem_radical_singleton_iff.2 ⟨hpC, 1, p / ∏ i, C.x i, h12, by rw [pow_one, div_mul_cancel₀ _ hP0]⟩
  obtain ⟨N', hN'⟩ := exists_pow_div_mem_of_isMonomial hR C h11 (p := ∏ i, C.x i) (by rw [div_self hP0]; exact C.R.one_mem)
  have hqp : ∏ i, C.x i ∈ Desingularization.LogRegularModels.radical C.R {p} :=
    mem_radical_singleton_iff.2 ⟨C.R.prod_mem fun i _ => ((hR.mon C).1 i).1, N', _, hN', by rw [div_mul_cancel₀ _ hp0]⟩
  have hradC := radical_spanIn_eq_of_mem_radical hpq hqp
  obtain ⟨L, hr, -, -, hLQ, hLe, -, -⟩ := hR.toLog C (Desingularization.LogRegularModels.spanIn C.R {p}) hradC
  have hpiz : principalIdeal p z ⊆ z := spanIn_subset (Set.singleton_subset_iff.2 hpz)
  have hne : ∃ f ∈ principalIdeal p z, f ≠ 0 := ⟨p, mem_spanIn_singleton_iff.2 ⟨1, z.one_mem, (one_mul p).symm⟩, hp0⟩
  have hxi : principalIdeal p C.R = Desingularization.LogRegularModels.spanIn C.R (principalIdeal p z) := by
    show Desingularization.LogRegularModels.spanIn C.R {p} = Desingularization.LogRegularModels.spanIn C.R (Desingularization.LogRegularModels.spanIn z {p})
    apply Set.Subset.antisymm
    · exact Submodule.span_mono (Set.singleton_subset_iff.2 (mem_spanIn_singleton_iff.2 ⟨1, z.one_mem, (one_mul p).symm⟩))
    · refine Submodule.span_le.2 fun x hx => ?_
      obtain ⟨r, hr', rfl⟩ := mem_spanIn_singleton_iff.1 hx
      exact mem_spanIn_singleton_iff.2 ⟨r, hzC hr', rfl⟩
  have hcoef : ∀ f ∈ principalIdeal p z, HasCoeffsIn (Desingularization.LogRegularModels.radical z (principalIdeal p z)) (φ.τ f) :=
    hasCoeffsIn_radical_of_mem_spanIn hSA φ.τ hR₀z hpz (hkz φ h5) (h6 φ h5).2.1
  obtain ⟨hGD1, hGD2, -, hGD4⟩ := hGD φ.τ z C.R (principalIdeal p) φ.id0 hzpt (hkz φ h5) hgen hpiz hne hxi hcoef
  obtain ⟨c', hc'r, hc'Q⟩ := hGD4 L
  have hQ' : ∀ a, a ∈ c'.Q ↔ ∀ i, 0 ≤ a i := by
    intro a
    rw [hc'Q a, hLQ]
    constructor
    · intro h i
      have := h (Fin.cast hc'r i)
      simpa using this
    · intro h i
      exact h _
  obtain ⟨C'', hr'', -, -, hC''R, hrad'', hc'e, -, -⟩ := hR.ofLog c' hzpt hcz hQ'
  have hmonz : ∀ m ∈ z, C''.IsMonomial m ↔ m ∈ Desingularization.LogRegularModels.monomials (principalIdeal p) z := by
    have := isMonomial_iff_mem_monomials_of_radical_eq hR C'' (p := p) (by rw [hC''R]; exact hpz) (by rw [hC''R]; exact hrad'')
    rw [hC''R] at this
    exact this
  have hmonC : ∀ m ∈ C.R, C.IsMonomial m ↔ m ∈ Desingularization.LogRegularModels.monomials (principalIdeal p) C.R := isMonomial_iff_mem_monomials_of_radical_eq hR C hpC hradC
  have hexpC := eq_zero_of_isUnitIn_prod_pow_of_monomialBase_eq hMonomialUnitExponentZero C.pt (π := principalIdeal p) L C.x hr hLe
  have hformC := exists_isUnitIn_div_prod_pow_of_mem_monomials hMonomialDivisorUnitTimesMonomial C.pt (π := principalIdeal p) L hLQ C.x hr hLe
  have hformz := exists_isUnitIn_div_prod_pow_of_mem_monomials hMonomialDivisorUnitTimesMonomial hzpt (π := principalIdeal p) c' hQ' C''.x hr'' hc'e
  have hx''z : ∀ l, C''.x l ∈ z := fun l => hC''R ▸ ((hR.mon C'').1 l).1
  have hx''nz : ∀ l, ¬ Desingularization.LogRegularModels.IsUnitIn z (C''.x l) := fun l => hC''R ▸ ((hR.mon C'').1 l).2
  have hx''mono : ∀ l, C''.x l ∈ Desingularization.LogRegularModels.monomials (principalIdeal p) z := fun l => (hmonz _ (hx''z l)).1 (ChartComesFromInvariantBlowup.isMonomial_monomialCoord C'' l)
  have hx''nu : ∀ l, ¬ Desingularization.LogRegularModels.IsUnitIn C.R (C''.x l) := fun l h => hx''nz l ((hGD2 _ (hx''mono l)).2.1 h)
  have hprime'' : ∀ l, ∀ f ∈ z, ∀ g ∈ z, f * g / C''.x l ∈ z → f / C''.x l ∈ z ∨ g / C''.x l ∈ z := by
    have := (hR.mon C'').2.2.1
    rw [hC''R] at this
    exact this
  have hnm : C''.r = C.r := hr''.symm.trans (hc'r.trans hr)
  obtain ⟨σ, hσ⟩ := exists_perm_isUnitIn_div_of_monomials hzC C.x C''.x hnm C.x_ne hexpC
    (fun l => hformC _ (hGD2 _ (hx''mono l)).1)
    (fun i => by
      obtain ⟨m', hm'z, hu, -⟩ := hGD1 _ ((hmonC _ ((hR.mon C).1 i).1).1 (ChartComesFromInvariantBlowup.isMonomial_monomialCoord C i))
      exact ⟨m', hu, hformz m' hm'z⟩)
  have hlocz : IsLocalizationOf z C.R := ((hB.spec_iff).1 hCz).2
  refine ⟨T, normalizedBlowupChart R₀ T j, z, j, permuteBoundary C'' σ, hTfin, hTR, hjT, hj0, hpT, hkeepT, rfl, hzs, hC''R, hCz, hgen,
    ?_, ?_, ⟨hnm, hσ⟩, ?_, ?_⟩
  · intro q hq
    show PreservesCoeffs q.τ (C''.R : Set K) ∧ ∀ i, MapsToUnitMultiple (C''.R : Set K) q.τ (C''.x (σ i))
    rw [hC''R]
    refine ⟨hkz q hq, fun i => ?_⟩
    have hm := hx''mono (σ i)
    refine hK.kmono q.τ q.id0 hzpt (hkz q hq) hpiz hne (hasCoeffsIn_radical_of_mem_spanIn hSA q.τ hR₀z hpz (hkz q hq) (h6 q hq).2.1)
      (hx''z _) (C''.x_ne _) ?_
    exact (spanIn_singleton_subset_radical_iff hpz).2 ((mem_monomials_principalIdeal_iff hpz).1 hm).2.2
  · show R₀ ≤ C''.R ∧ ∀ f ∈ C''.R, ∃ b ∈ R₀, (permuteBoundary C'' σ).IsMonomial b ∧ f * b ∈ R₀
    rw [hC''R]
    refine ⟨hR₀z, fun f hf => ?_⟩
    obtain ⟨b, hbR, hbm, hfb⟩ := hden f hf
    exact ⟨b, hbR, (isMonomial_permuteBoundary_iff C'' σ b).2 ((hmonz b (hR₀z hbR)).2 hbm), hfb⟩
  · intro f hf n hpf
    obtain ⟨c, hcu⟩ := hformz p ((mem_monomials_principalIdeal_iff hpz).2 ⟨hpz, hp0, self_mem_radical_singleton hpz⟩)
    set Pm := ∏ l, C''.x l ^ c l with hPm
    have hPm0 : Pm ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (C''.x_ne l)
    have h1 : (∏ l, C''.x l ^ (c l * n)) * f = ((p / Pm)⁻¹) ^ n * (p ^ n * f) := by
      simp only [pow_mul, Finset.prod_pow]
      rw [← hPm, inv_div, div_pow]
      field_simp
    refine mem_of_prod_pow_mul_mem_of_prime_div hlocz Finset.univ C''.x (fun l => c l * n) hx''z hx''nu hprime'' C''.x_ne f hf ?_
    rw [h1]
    exact z.mul_mem (z.pow_mem (isUnitIn_inv hcu).1 n) hpf
  · intro m hm
    rw [isMonomial_permuteBoundary_iff]
    exact (hmonz m hm).symm

end Desingularization.SemistableReduction.CubeTranslations
