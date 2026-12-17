import Desingularization.SemistableReduction.PolydiscInvariance.NormalizedBlowupChart
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.ChartComesFromInvariantBlowup
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

def closedUnitBall (w : Desingularization.LogRegularModels.SeminormPoint k K) : Subalgebra k K where
  carrier := {f | f ∈ w.R ∧ w.v f ≤ 1}
  mul_mem' := fun {a b} ha hb => ⟨w.R.mul_mem ha.1 hb.1, by
    rw [w.mul _ ha.1 _ hb.1]; exact mul_le_one₀ ha.2 (w.nonneg b) hb.2⟩
  add_mem' := fun {a b} ha hb => ⟨w.R.add_mem ha.1 hb.1, (w.add _ ha.1 _ hb.1).trans (max_le ha.2 hb.2)⟩
  algebraMap_mem' := fun c => ⟨w.R.algebraMap_mem c, w.triv c⟩

theorem exists_mem_spec_normalizedBlowupChart_hasCenter (hB : SubalgebraSpectrumProperties k) (hPt : SeminormPointProperties k) {η : Desingularization.LogRegularModels.SeminormPoint k K} {R₀ : Subalgebra k K} {T : Set K} {j : K}
    (hR₀n : IsNormal R₀) (hcen : η.HasCenter R₀) (hTR : T ⊆ R₀) (hjR : j ∈ R₀) (hju : Desingularization.LogRegularModels.IsUnitIn η.R j)
    (hjmax : ∀ t ∈ T, η.v t ≤ η.v j) :
    ∃ z ∈ Desingularization.LogRegularModels.spec (normalizedBlowupChart R₀ T j), η.HasCenter z := by
  have hj0 : j ≠ 0 := hju.2.1
  have hRη : R₀ ≤ η.R := hcen.1
  have hvj : 0 < η.v j := apply_pos_of_isUnitIn hju
  have haway : away R₀ j ≤ η.R := Algebra.adjoin_le (by
    rintro x (hx | hx)
    · exact hRη hx
    · rw [Set.mem_singleton_iff.1 hx]; exact hju.2.2)
  have hsη : normalizedBlowupChart R₀ T j ≤ η.R := (normalizedBlowupChart_le_away hB hR₀n hTR hjR hj0).trans haway
  have hBV : adjoinDiv R₀ T j ≤ closedUnitBall η := Algebra.adjoin_le (by
    rintro x (hx | ⟨t, ht, rfl⟩)
    · exact ⟨hRη hx, (hcen.2 x hx).1⟩
    · have htR : t ∈ η.R := hRη (hTR ht)
      have htj : t / j ∈ η.R := by rw [div_eq_mul_inv]; exact η.R.mul_mem htR hju.2.2
      refine ⟨htj, ?_⟩
      show η.v (t / j) ≤ 1
      have h1 : η.v j * η.v j⁻¹ = 1 := by
        rw [← η.mul _ hju.1 _ hju.2.2, mul_inv_cancel₀ hj0, η.one]
      have h2 : η.v (t / j) * η.v j = η.v t := by
        rw [← η.mul _ htj _ hju.1, div_mul_cancel₀ _ hj0]
      have := hjmax t ht
      nlinarith)
  refine hPt.cen_ex hsη fun f hf => ?_
  exact apply_le_one_of_isIntegral η (fun b hb => hBV hb) (hsη hf) (isIntegral_of_mem_normalization hf)

theorem adjoinDiv_mono {A R : Subalgebra k K} (h : A ≤ R) (T : Set K) (j : K) : adjoinDiv A T j ≤ adjoinDiv R T j :=
  Algebra.adjoin_mono (Set.union_subset_union_left _ h)

theorem exists_unit_mul_mem_adjoinDiv_of_isLocalizationOf {A₁ R₀ : Subalgebra k K} (hloc : IsLocalizationOf A₁ R₀) (T : Set K) (j : K) :
    ∀ c ∈ adjoinDiv R₀ T j, ∃ H, (H ∈ A₁ ∧ Desingularization.LogRegularModels.IsUnitIn R₀ H) ∧ H * c ∈ adjoinDiv A₁ T j := by
  intro c hc
  have hA : ∀ H ∈ A₁, H ∈ adjoinDiv A₁ T j := fun H h => Algebra.subset_adjoin (Or.inl h)
  induction hc using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨t, ht, rfl⟩
    · obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hloc.2 x hx
      refine ⟨b, ⟨hb, hbu⟩, ?_⟩
      rw [mul_div_cancel₀ _ hbu.2.1]; exact hA a ha
    · exact ⟨1, ⟨A₁.one_mem, isUnitIn_one R₀⟩, by rw [one_mul]; exact Algebra.subset_adjoin (Or.inr ⟨t, ht, rfl⟩)⟩
  | algebraMap r => exact ⟨1, ⟨A₁.one_mem, isUnitIn_one R₀⟩, by rw [one_mul]; exact Subalgebra.algebraMap_mem _ r⟩
  | add x y _ _ hx hy =>
    obtain ⟨H₁, ⟨h1A, h1u⟩, h1⟩ := hx
    obtain ⟨H₂, ⟨h2A, h2u⟩, h2⟩ := hy
    refine ⟨H₁ * H₂, ⟨A₁.mul_mem h1A h2A, isUnitIn_mul h1u h2u⟩, ?_⟩
    have : H₁ * H₂ * (x + y) = H₂ * (H₁ * x) + H₁ * (H₂ * y) := by ring
    rw [this]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (hA _ h2A) h1) (Subalgebra.mul_mem _ (hA _ h1A) h2)
  | mul x y _ _ hx hy =>
    obtain ⟨H₁, ⟨h1A, h1u⟩, h1⟩ := hx
    obtain ⟨H₂, ⟨h2A, h2u⟩, h2⟩ := hy
    refine ⟨H₁ * H₂, ⟨A₁.mul_mem h1A h2A, isUnitIn_mul h1u h2u⟩, ?_⟩
    have : H₁ * H₂ * (x * y) = (H₁ * x) * (H₂ * y) := by ring
    rw [this]
    exact Subalgebra.mul_mem _ h1 h2

theorem isPoint_of_mem_spec_normalizedBlowupChart (hB : SubalgebraSpectrumProperties k) (hN : NormalizedBlowupChartDescription k) {R₀ z : Subalgebra k K} {T : Set K} {j : K}
    (hR₀ : IsPoint R₀) (hT : T.Finite) (hTR : T ⊆ R₀) (hz : z ∈ Desingularization.LogRegularModels.spec (normalizedBlowupChart R₀ T j)) : IsPoint z := by
  obtain ⟨A₀, hA₀, hR₀A₀⟩ := hR₀
  obtain ⟨f, hfA, hfu, -⟩ := hB.spread hR₀A₀ hT hTR
  have hA₁ : Desingularization.LogRegularModels.IsAffineChart (away A₀ f) := (hB.away_chart hA₀ hfA hfu.2.1).1
  have hA₀R : A₀ ≤ R₀ := ((hB.spec_iff).1 hR₀A₀).2.1
  have hA₁R : away A₀ f ≤ R₀ := Algebra.adjoin_le (by
    rintro x (hx | hx)
    · exact hA₀R hx
    · rw [Set.mem_singleton_iff.1 hx]; exact hfu.2.2)
  have hA₀A₁ : A₀ ≤ away A₀ f := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hloc : IsLocalizationOf (away A₀ f) R₀ := ((hB.spec_iff).1 (hB.mid hR₀A₀ hA₀A₁ hA₁R)).2
  set A₁ := away A₀ f
  have hchart : Desingularization.LogRegularModels.IsAffineChart (normalizedBlowupChart A₁ T j) := (hN.blc_chart hA₁ hT).1
  have hzs := (hB.spec_iff).1 hz
  have hsz : normalizedBlowupChart R₀ T j ≤ z := hzs.2.1
  have hle : normalizedBlowupChart A₁ T j ≤ z := (normalization_mono (adjoinDiv_mono hA₁R T j)).trans hsz
  have hR₀z : R₀ ≤ z := (le_normalization _).trans' (le_adjoinDiv R₀ T j) |>.trans hsz
  have hmul : ∀ g ∈ normalizedBlowupChart R₀ T j, ∃ H, (H ∈ A₁ ∧ Desingularization.LogRegularModels.IsUnitIn R₀ H) ∧ H * g ∈ normalizedBlowupChart A₁ T j := by
    intro g hg
    obtain ⟨H, hH, hint⟩ := exists_isIntegral_mul_of_denominators (P := fun H => H ∈ A₁ ∧ Desingularization.LogRegularModels.IsUnitIn R₀ H) ⟨A₁.one_mem, isUnitIn_one R₀⟩
      (fun a b ha hb => ⟨A₁.mul_mem ha.1 hb.1, isUnitIn_mul ha.2 hb.2⟩)
      (fun a ha => Algebra.subset_adjoin (Or.inl ha.1)) (exists_unit_mul_mem_adjoinDiv_of_isLocalizationOf hloc T j)
      (isIntegral_of_mem_normalization hg)
    exact ⟨H, hH, mem_normalization_of_isIntegral hint⟩
  refine ⟨normalizedBlowupChart A₁ T j, hchart, (hB.spec_iff).2 ⟨hzs.1, hle, fun x hx => ?_⟩⟩
  obtain ⟨a, ha, c, hc, hcu, rfl⟩ := hzs.2.2 x hx
  obtain ⟨Ha, ⟨haA, hau⟩, ha'⟩ := hmul a ha
  obtain ⟨Hc, ⟨hcA, hcu'⟩, hc'⟩ := hmul c hc
  have hAb : A₁ ≤ normalizedBlowupChart A₁ T j := (le_normalization _).trans' (le_adjoinDiv A₁ T j)
  refine ⟨Ha * a * Hc, (normalizedBlowupChart A₁ T j).mul_mem ha' (hAb hcA), Hc * c * Ha, (normalizedBlowupChart A₁ T j).mul_mem hc' (hAb haA),
    isUnitIn_mul (isUnitIn_mul (isUnitIn_mono hR₀z hcu') hcu) (isUnitIn_mono hR₀z hau), ?_⟩
  have h1 := hau.2.1
  have h2 := hcu'.2.1
  have h3 := hcu.2.1
  field_simp

end
end Desingularization.SemistableReduction.CubeTranslations.ChartComesFromInvariantBlowup
