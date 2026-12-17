import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ConstUnitMonomial
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LogScale
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall
namespace SecondChartPoints
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem ne_zero_of_isMonomial {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {f : Ω} (hf : C.IsMonomial f) : f ≠ 0 := by
  obtain ⟨γ, hγ, e, -, he1, a, rfl⟩ := hf
  have he0 : e ≠ 0 := by rintro rfl; simp at he1
  exact mul_ne_zero (mul_ne_zero ((map_ne_zero _).2 hγ) he0)
    (Finset.prod_ne_zero_iff.2 fun l _ => zpow_ne_zero _ (MonomialElements.boundaryCoord_ne_zero C l))

theorem base_le_adjoinParams_gaussVar (Z : LaterGaussExtension Y) : K ≤ adjoinParams (adjoinParams K ![Y.u]) Z.b := le_sup_left.trans le_sup_left

theorem radiusVar_mem_adjoinParams : Y.u ∈ adjoinParams K ![Y.u] := (le_sup_right : adjoin k _ ≤ adjoinParams K ![Y.u]) (subset_adjoin k _ ⟨0, rfl⟩)

theorem radiusVar_mem_adjoinParams_gaussVar (Z : LaterGaussExtension Y) : Y.u ∈ adjoinParams (adjoinParams K ![Y.u]) Z.b := (le_sup_left : adjoinParams K ![Y.u] ≤ adjoinParams _ Z.b) radiusVar_mem_adjoinParams

theorem extensionEmbedding_radiusVar (Z : LaterGaussExtension Y) : Z.Qb ⟨Y.u, radiusVar_mem_adjoinParams_gaussVar Z⟩ = Y.u :=
  (Z.Qb_Q ⟨Y.u, radiusVar_mem_adjoinParams⟩ _ rfl).trans (Y.Q_u _ rfl)

theorem extensionEmbedding_base_eq_embedding (Z : LaterGaussExtension Y) (f : K) : Z.Qb ⟨(f : Ω), base_le_adjoinParams_gaussVar Z f.2⟩ =
    Y.Q ⟨(f : Ω), (le_sup_left : K ≤ adjoinParams K ![Y.u]) f.2⟩ := Z.Qb_Q _ _ rfl

theorem norm_radiusVar (Y : PushedValuationData X) : ‖Y.u‖ = Y.ru := by rw [← coe_nnnorm, (MonomialElements.nnnorm_distinguishedVar_and_letterVar Y).1]

theorem radiusVar_ne_zero (Y : PushedValuationData X) : Y.u ≠ 0 := by
  intro h
  have := Y.ru_pos
  have e := norm_radiusVar Y
  rw [h, norm_zero] at e
  exact absurd e (by exact_mod_cast this.ne)

theorem exists_monomial_norm_eq_secondScale_div_radiusVar [CompleteSpace Ω] (Z : LaterGaussExtension Y) :
    ∃ (γ₁ : k) (γ' : Fin Z.R₁.r → ℤ), γ₁ ≠ 0 ∧ algebraMap k Ω γ₁ * ∏ i, Z.R₁.x i ^ γ' i ∈ Z.R₁.R ∧
      ‖((X.ν₂ : K) : Ω) / Y.u‖ = ‖algebraMap k Ω γ₁ * ∏ i, Z.R₁.x i ^ γ' i‖ := by
  set ν2 : Ω := ((X.ν₂ : K) : Ω) with hν2
  set ν3 : Ω := ((X.ν₃ : K) : Ω) with hν3
  have h23 : ν2 ∈ X.C₃.R := (X.h₃ true).le.1.1 X.ν₂.2
  have hm3 : X.C₃.IsMonomial ν3 := (X.h₃ true).mono
  have hm2 : X.C₃.IsMonomial ν2 := MonomialElements.isMonomial_of_isRefinedBy (X.h₃ true).le (X.h₂ true).mono
  have h30 : ν3 ≠ 0 := ne_zero_of_isMonomial X.C₃ hm3
  set n2 : adjoinParams (adjoinParams K ![Y.u]) Z.b := ⟨ν2, base_le_adjoinParams_gaussVar Z (X.ν₂ : K).2⟩ with hn2
  set n3 : adjoinParams (adjoinParams K ![Y.u]) Z.b := ⟨ν3, base_le_adjoinParams_gaussVar Z (X.ν₃ : K).2⟩ with hn3
  set uu : adjoinParams (adjoinParams K ![Y.u]) Z.b := ⟨Y.u, radiusVar_mem_adjoinParams_gaussVar Z⟩ with huu
  have hn30 : n3 ≠ 0 := fun h => h30 (congrArg Subtype.val h)
  have huu0 : uu ≠ 0 := fun h => radiusVar_ne_zero Y (congrArg Subtype.val h)
  have hf1c : ((n2 / n3 : adjoinParams (adjoinParams K ![Y.u]) Z.b) : Ω) = ν2 / ν3 := by simp [hn2, hn3]
  have hA1 := Z.above (n2 / n3) (by rw [hf1c]; exact X.ratio.1)
  have hm1 : X.C₃.IsMonomial (((n2 / n3 : adjoinParams (adjoinParams K ![Y.u]) Z.b) : Ω)) := by
    rw [hf1c, div_eq_mul_inv]; exact MonomialElements.isMonomial_mul _ hm2 (MonomialElements.isMonomial_inv _ hm3)
  have hf2c : ((n3 / uu : adjoinParams (adjoinParams K ![Y.u]) Z.b) : Ω) = ν3 / Y.u := by simp [hn3, huu]
  have hA2 := Z.nu (n3 / uu) hf2c
  have hR2 : Z.Qb (n3 / uu) ∈ Z.R₁.R := hA2.mem_ring
  have hA3 := Z.above n3 X.ν₃.2
  have hM2 : Z.R₁.IsMonomial (Z.Qb (n3 / uu)) := by
    rw [map_div₀, huu, extensionEmbedding_radiusVar, div_eq_mul_inv]
    exact MonomialElements.isMonomial_mul _ (hA3.2.2 hm3) (MonomialElements.isMonomial_inv _ Z.mono.1)
  have hsplit : n2 / uu = (n2 / n3) * (n3 / uu) := by field_simp
  have hR : Z.Qb (n2 / uu) ∈ Z.R₁.R := by rw [hsplit, map_mul]; exact mul_mem hA1.1 hR2
  have hMo : Z.R₁.IsMonomial (Z.Qb (n2 / uu)) := by
    rw [hsplit, map_mul]; exact MonomialElements.isMonomial_mul _ (hA1.2.2 hm1) hM2
  obtain ⟨γ₁, hγ₁, ε, hε, hε1, γ', hγ'⟩ := hMo
  have hε0 : ε ≠ 0 := by rintro rfl; simp at hε1
  have hmem : algebraMap k Ω γ₁ * ∏ i, Z.R₁.x i ^ γ' i ∈ Z.R₁.R := by
    have e : algebraMap k Ω γ₁ * ∏ i, Z.R₁.x i ^ γ' i = Z.Qb (n2 / uu) * ε⁻¹ := by rw [hγ']; field_simp
    rw [e]; exact mul_mem hR (MonomialElements.inv_mem_chart_ring_of_norm_eq_one _ hε hε1)
  refine ⟨γ₁, γ', hγ₁, hmem, ?_⟩
  have hq2 : ‖Z.Qb n2‖ = ‖ν2‖ := by
    rw [hn2, extensionEmbedding_base_eq_embedding Z (X.ν₂ : K)]
    exact MonomialElements.norm_embedding_eq_of_isMonomial Y ⟨(X.ν₂ : K), h23⟩ hm2 _ rfl
  have hε1' : ‖ε‖ = 1 := by have h : ‖ε‖₊ = 1 := hε1; rw [← coe_nnnorm, h]; rfl
  have e1 : ‖Z.Qb (n2 / uu)‖ = ‖ν2 / Y.u‖ := by
    rw [map_div₀, norm_div, norm_div, hq2, huu, extensionEmbedding_radiusVar]
  rw [← e1, hγ', norm_mul, norm_mul, norm_mul, hε1', mul_one]

theorem exists_specialization_mem_localizationAtCenter (Z : LaterGaussExtension Y) (H₀ : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b))
    (hR : (Z.R₁.R : Set Ω) = localizationAtCenter (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((fun f => Z.Qb f) '' (H₀ : Set _))))
    {m : Ω} (hm : m ∈ Z.R₁.R) :
    ∃ h₀ : adjoinParams (adjoinParams K ![Y.u]) Z.b, ∀ (ϑ : adjoinParams (adjoinParams K ![Y.u]) Z.b →ₐ[k] Ω) (R' : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω),
      (R' : Set Ω) = localizationAtCenter (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((fun f => ϑ f) '' (H₀ : Set _))) →
      ‖ϑ h₀‖ = ‖Z.Qb h₀‖ → ∀ f, Z.Qb f = m → ϑ f ∈ R' := by
  have hadj : ∀ φ : adjoinParams (adjoinParams K ![Y.u]) Z.b →ₐ[k] Ω,
      Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((fun f => φ f) '' (H₀ : Set _)) =
        (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (H₀ : Set (adjoinParams (adjoinParams K ![Y.u]) Z.b))).map
          (AlgHom.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) φ) := fun φ => by
    rw [AlgHom.map_adjoin]; rfl
  have hm' : m ∈ (Z.R₁.R : Set Ω) := hm
  rw [hR, hadj] at hm'
  obtain ⟨_, ⟨g₀, hg₀, rfl⟩, _, ⟨h₀, hh₀, rfl⟩, hh1, rfl⟩ := hm'
  refine ⟨h₀, fun ϑ R' hR' hn f hf => ?_⟩
  have hfe : f = g₀ / h₀ := (Z.Qb : _ →+* Ω).injective (by
    change Z.Qb f = Z.Qb (g₀ / h₀)
    rw [map_div₀]; exact hf)
  have h1 : normValuation Ω (ϑ h₀) = 1 := by
    have e : ‖ϑ h₀‖₊ = ‖Z.Qb h₀‖₊ := NNReal.eq hn
    rw [MonomialElements.normValuation_eq_nnnorm, e]; exact hh1
  have : ϑ f ∈ (R' : Set Ω) := by
    rw [hR', hadj, hfe, map_div₀]
    exact ⟨_, ⟨g₀, hg₀, rfl⟩, _, ⟨h₀, hh₀, rfl⟩, h1, rfl⟩
  exact this

end SecondChartPoints
end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
