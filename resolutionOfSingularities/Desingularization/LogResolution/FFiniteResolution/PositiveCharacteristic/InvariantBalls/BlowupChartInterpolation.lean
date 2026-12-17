import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.BlowupChartMonomialMembership
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ChartFromBlowup
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem preserves_setOf_div_mem (hR : RegularChartLogCoord k) {η₁ : SeminormPoint k K} (C : LogRegularLocalRing η₁) {R₀ : Subalgebra k K} {b : K} (hbM : C.IsMonomial b)
    (hb0 : b ≠ 0) {σ : Type} (τ : PowerSeriesHom k K σ) (hmv : IsConstantCoeffSection τ) (hR₀ : Preserves τ (R₀ : Set K)) (hC : C.PreservesRingAndMonomials τ) :
    Preserves τ {f | f ∈ R₀ ∧ f / b ∈ C.R} := by
  intro f hf d
  refine ⟨hR₀ f hf.1 d, ?_⟩
  obtain ⟨u, hu, -, hτb⟩ := (hR.mon C).2.2.2.2 τ hmv hC b hbM
  have h1 : τ f = MvPowerSeries.C b * (u * τ (f / b)) := by
    rw [← mul_assoc, ← hτb, ← map_mul, mul_div_cancel₀ _ hb0]
  rw [h1, MvPowerSeries.coeff_C_mul, mul_div_cancel_left₀ _ hb0]
  exact hasCoeffsIn_mul (S := C.R) hu (hC.1 _ hf.2) d

theorem exists_normalizedBlowupChart_between (hB : SubalgebraSpecProperties k) (hPt : ValuativePointProperties k) (hG : GaussNormProperties k) (hK : PreservationProperties k) (hSA : PowerSeriesMapProperties k) (hN : NormalizedBlowupProperties k)
    (hR : RegularChartLogCoord k) {η η₁ : SeminormPoint k K} {R₀ : Subalgebra k K} {P : List (LocalPresentation k K)} {φ : LocalPresentation k K} (C : LogRegularLocalRing η₁)
    {p : K} (h1 : IsPoint R₀) (h2 : η.HasCenterOn R₀) (h3 : IsUnitIn η.R p) (h5 : φ ∈ P)
    (h6 : ∀ q ∈ P, Preserves q.τ (R₀ : Set K) ∧ IsUnitMultiple (R₀ : Set K) q.τ p ∧ C.PreservesRingAndMonomials q.τ) (h7 : η₁.R = ⊤)
    (h8 : ∀ f ∈ R₀, η₁.v f = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm η (φ.τ f)) (h9 : C.HasMonomialDenominators R₀) (h10 : p ∈ R₀)
    (h12 : p / ∏ i, C.x i ∈ C.R) :
    ∃ (T : Set K) (j : K) (z : Subalgebra k K), T.Finite ∧ T ⊆ R₀ ∧ j ∈ T ∧ j ≠ 0 ∧ (∃ n : ℕ, p ^ n ∈ T) ∧
      (∀ q ∈ P, Preserves q.τ (spanIn R₀ T)) ∧ z ∈ spec (normalizedBlowupChart R₀ T j) ∧ η.HasCenterOn z ∧ IsPoint z ∧
      (∀ q ∈ P, Preserves q.τ (z : Set K)) ∧ C.R ∈ spec z ∧ IsGenericTranslate φ.τ z C.R ∧ R₀ ≤ z ∧ z ≤ C.R ∧
      p ∈ radicalIn z {j} ∧ (∀ f ∈ z, ∃ b ∈ R₀, b ∈ monomials (principalIdeal p) z ∧ f * b ∈ R₀) := by
  obtain ⟨A, G, b, hA, hCA, hGA, hbR, hbM, hGb⟩ := exists_isAffineChart_isMonomial_mul_mem hB hR C h9
  have hb0 : b ≠ 0 := ((hR.mon C).2.2.2.1 b b hbM hbM).2.2
  obtain ⟨N, hpN⟩ := exists_pow_div_mem_localRing_of_isMonomial hR C hbM h12
  set I : Set K := {f | f ∈ R₀ ∧ f / b ∈ C.R} with hIdef
  have hspanI : spanIn R₀ I = I := spanIn_setOf_div_mem_eq h9.1 b
  have hIdealSubsetRing : I ⊆ R₀ := fun f hf => hf.1
  have hnoeth : IsNoetherianRing R₀ := (hB.pt h1).2.2.2.1
  obtain ⟨T₀, hT₀I, hT₀fin, hT₀span⟩ := hB.fin_span hnoeth hIdealSubsetRing
  set T : Set K := insert (p ^ N) T₀ with hTdef
  have hpNI : p ^ N ∈ I := ⟨R₀.pow_mem h10 N, hpN⟩
  have hTSubIdeal : T ⊆ I := Set.insert_subset hpNI hT₀I
  have hspanT : spanIn R₀ T = I := by
    apply Set.Subset.antisymm
    · rw [← hspanI]; exact Submodule.span_mono hTSubIdeal
    · rw [← hspanI, ← hT₀span]; exact Submodule.span_mono (Set.subset_insert _ _)
  have hTfin : T.Finite := hT₀fin.insert _
  have hTR : T ⊆ R₀ := hTSubIdeal.trans hIdealSubsetRing
  obtain ⟨j, hjT, hjmax⟩ := Set.exists_max_image T η.v hTfin ⟨_, Set.mem_insert _ _⟩
  have hvpN : 0 < η.v (p ^ N) := by rw [apply_pow η h3.1]; exact pow_pos (apply_pos_of_isUnitIn h3) N
  have hvj : 0 < η.v j := lt_of_lt_of_le hvpN (hjmax _ (Set.mem_insert _ _))
  have hjR : j ∈ R₀ := hTR hjT
  have hju : IsUnitIn η.R j := isUnitIn_of_apply_ne_zero (h2.1 hjR) hvj.ne'
  have hj0 : j ≠ 0 := hju.2.1
  have hkeepT : ∀ q ∈ P, Preserves q.τ (spanIn R₀ T) := fun q hq => by
    rw [hspanT]; exact preserves_setOf_div_mem hR C hbM hb0 q.τ q.id0 (h6 q hq).1 (h6 q hq).2.2
  have hbI : b ∈ I := ⟨hbR, by rw [div_self hb0]; exact C.R.one_mem⟩
  obtain ⟨hjbu, -⟩ := isUnitIn_div_and_gaussNorm_eq hG h2 h7 C.cen h8 hTR hjT hjmax (hkeepT φ h5) (by rw [hspanT]; exact hbI) hb0
    (fun f hf => by rw [hspanT] at hf; exact hf.2)
  have hR₀n : IsNormal R₀ := (hB.pt h1).2.1
  obtain ⟨z, hzs, hcz⟩ := exists_mem_spec_normalizedBlowupChart_hasCenter hB hPt hR₀n h2 hTR hjR hju hjmax
  have hzpt : IsPoint z := isPoint_of_mem_spec_normalizedBlowupChart hB hN h1 hTfin hTR hzs
  have hzN : IsNoetherianRing z := (hB.pt hzpt).2.2.2.1
  have hzn : IsNormal z := (hB.pt hzpt).2.1
  have hsz : IsLocalizationOf (normalizedBlowupChart R₀ T j) z := ((hB.spec_iff).1 hzs).2
  have hBz : adjoinQuotientsBy R₀ T j ≤ z := (le_normalization _).trans hsz.1
  have hR₀z : R₀ ≤ z := (le_adjoinQuotientsBy _ _ _).trans hBz
  have haway : ∀ g ∈ normalizedBlowupChart R₀ T j, ∃ m : ℕ, j ^ m * g ∈ R₀ := fun g hg =>
    (hB.mem_away hjR hj0).1 (normalizedBlowupChart_le_localizationAway hB hR₀n hTR hjR hj0 hg)
  have hkz : ∀ q ∈ P, Preserves q.τ (z : Set K) := fun q hq =>
    preserves_of_isLocalizationOf hSA q.τ q.id0 hsz
      (hasCoeffsIn_of_mem_normalizedBlowupChart hSA hK q.τ hjT hj0 hjR (h6 q hq).1 (hkeepT q hq) q.id0 hzN hzn hBz haway)
  have hformz := apply_eq_gaussNorm_expansion_of_le hB hG h1 hR₀z hzN hcz h7 (hkz φ h5) h8
  have hsC : normalizedBlowupChart R₀ T j ≤ C.R := normalizedBlowupChart_le_localRing hB C h9.1 (fun t ht => (hTSubIdeal ht).2) hjbu hb0
  have hzC : z ≤ C.R := le_localRing_of_isLocalizationOf hG C hsz hsC hcz (hkz φ h5) hformz
  have hAC : A ≤ C.R := ((hB.spec_iff).1 hCA).2.1
  have hdivs : ∀ c ∈ I, c / j ∈ normalizedBlowupChart R₀ T j := fun c hc =>
    le_normalization _ (div_mem_adjoin_of_mem_spanIn (T := T) j (by rw [hspanT]; exact hc))
  have hlocC : IsLocalizationOf (normalizedBlowupChart R₀ T j) C.R := by
    refine isLocalizationOf_localRing hB C hCA hGA (u := b / j) (fun g hg => ?_) (hdivs b hbI) ?_ hsC
    · rw [← mul_div_assoc]
      refine hdivs _ ⟨hGb g hg, ?_⟩
      rw [mul_div_cancel_right₀ _ hb0]
      exact hAC (by rw [← hGA]; exact Algebra.subset_adjoin (Finset.mem_coe.2 hg))
    · rw [← inv_div]; exact isUnitIn_inv hjbu
  have hCz := localRing_mem_spec hB C hsz.1 hzC hlocC
  have hgen : IsGenericTranslate φ.τ z C.R := hG.gen φ.τ hzN (hkz φ h5) hcz C.cen hCz hformz
  have hpj : p ∈ radicalIn z {j} := by
    refine mem_radicalIn_singleton_iff.2 ⟨hR₀z h10, N, p ^ N / j, hBz (div_mem_adjoinQuotientsBy (Set.mem_insert _ _)), ?_⟩
    rw [div_mul_cancel₀ _ hj0]
  have hden := exists_monomial_mul_mem_of_normalizedBlowupChart hB hR₀n hTR hjR hj0 hsz (hR₀z h10) hpj
  exact ⟨T, j, z, hTfin, hTR, hjT, hj0, ⟨N, Set.mem_insert _ _⟩, hkeepT, hzs, hcz, hzpt, hkz, hCz, hgen,
    hR₀z, hzC, hpj, hden⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ChartFromBlowup
