import Desingularization.LogResolution.StableChartRefinement.InfLogJacobianNormEmbedding
open IntermediateField Matrix
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.DerivationExtension
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem exists_derivation_closureAdjoinParameters_and_fieldRange (hT : PresentedFunctionTateExpansion.{u}) (Y : PushedValuation X) {m : ℕ} (b : Fin m → Ω) (r : Fin m → ℝ≥0) (hr : ∀ i, 0 < r i)
    (hb : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange).val b r)
    (Qb : adjoinTuple (adjoinTuple K ![Y.u]) b →ₐ[k] Ω)
    (hQ : ∀ (f : adjoinTuple K ![Y.u]) (f' : adjoinTuple (adjoinTuple K ![Y.u]) b), (f : Ω) = f' → Qb f' = Y.Q f)
    (hQb : ∀ i (f' : adjoinTuple (adjoinTuple K ![Y.u]) b), (f' : Ω) = b i → Qb f' = b i)
    (D₀ : Derivation k K Ω) (M₁ : ℝ≥0) (hD₀ : ∀ f : K, ‖D₀ f‖₊ ≤ M₁ * ‖(f : Ω)‖₊) (lu : Ω) (hlu : ‖lu‖₊ ≤ M₁)
    (M : ℝ≥0) (hM : M₁ ≤ M) (lb : Fin m → Ω) (hlb : ∀ j, ‖lb j‖₊ ≤ M) :
    ∃ (D₂ : Derivation k (closureAdjoinParameters Y) Ω) (D : Derivation k Qb.fieldRange Ω),
      (∀ (f : K) (g : closureAdjoinParameters Y), (g : Ω) = f → D₂ g = D₀ f) ∧ (∀ g : closureAdjoinParameters Y, (g : Ω) = Y.u → D₂ g = lu * Y.u) ∧
      (∀ i (g : closureAdjoinParameters Y), (g : Ω) = Y.s' i → D₂ g = 0) ∧ (∀ g : closureAdjoinParameters Y, ‖D₂ g‖₊ ≤ M₁ * ‖(g : Ω)‖₊) ∧
      (∀ (g : Qb.fieldRange) (h : closureAdjoinParameters Y), (g : Ω) = h → (h : Ω) ∈ Y.Q.fieldRange → D g = D₂ h) ∧
      (∀ j (g : Qb.fieldRange), (g : Ω) = b j → D g = lb j * b j) ∧
      ∀ g : Qb.fieldRange, ‖D g‖₊ ≤ M * ‖(g : Ω)‖₊ := by
  obtain ⟨D₂, h1, h2, h3, h4⟩ := exists_derivation_closureAdjoinParameters_extend Y D₀ M₁ hD₀ lu hlu
  obtain ⟨D, h5, h6, h7⟩ := exists_derivation_fieldRange_extend_of_isGaussTuple hT Y b r hr hb Qb hQ hQb D₂ M
    (fun g => (h4 g).trans (mul_le_mul_of_nonneg_right hM bot_le)) lb hlb
  exact ⟨D₂, D, h1, h2, h3, h4, h5, h6, h7⟩

theorem gaussVariable_mem_fieldRange_embedding (Y : PushedValuation X) : Y.u ∈ Y.Q.fieldRange :=
  ⟨⟨Y.u, (le_sup_right : adjoin k _ ≤ adjoinTuple K ![Y.u]) (subset_adjoin k _ ⟨0, rfl⟩)⟩, Y.Q_u _ rfl⟩

theorem gaussVariable_ne_zero (Y : PushedValuation X) : Y.u ≠ 0 := fun h => by
  have := (PushedFamilies.nnnorm_gaussVariable_scaledParams_familyParams Y).1
  rw [h, nnnorm_zero] at this
  exact Y.ru_pos.ne this

end Desingularization.LogResolution.PushedBall.DerivationExtension
