import Desingularization.SemistableReduction.StableCharts.EmbeddedLogJacobianBound
open IntermediateField Matrix
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.DerivationExtensionClosure
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

theorem exists_derivations_closureAdjoinUAndS_and_fieldRange (hT : HenselianFunctionsAreRestrictedPowerSeries.{u}) (Y : PushedEmbedding X) {m : ℕ} (b : Fin m → Ω) (r : Fin m → ℝ≥0) (hr : ∀ i, 0 < r i)
    (hb : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange).val b r)
    (Qb : adjoinTuple (adjoinTuple K ![Y.u]) b →ₐ[k] Ω)
    (hQ : ∀ (f : adjoinTuple K ![Y.u]) (f' : adjoinTuple (adjoinTuple K ![Y.u]) b), (f : Ω) = f' → Qb f' = Y.Q f)
    (hQb : ∀ i (f' : adjoinTuple (adjoinTuple K ![Y.u]) b), (f' : Ω) = b i → Qb f' = b i)
    (D₀ : Derivation k K Ω) (M₁ : ℝ≥0) (hD₀ : ∀ f : K, ‖D₀ f‖₊ ≤ M₁ * ‖(f : Ω)‖₊) (lu : Ω) (hlu : ‖lu‖₊ ≤ M₁)
    (M : ℝ≥0) (hM : M₁ ≤ M) (lb : Fin m → Ω) (hlb : ∀ j, ‖lb j‖₊ ≤ M) :
    ∃ (D₂ : Derivation k (closureAdjoinUAndS Y) Ω) (D : Derivation k Qb.fieldRange Ω),
      (∀ (f : K) (g : closureAdjoinUAndS Y), (g : Ω) = f → D₂ g = D₀ f) ∧ (∀ g : closureAdjoinUAndS Y, (g : Ω) = Y.u → D₂ g = lu * Y.u) ∧
      (∀ i (g : closureAdjoinUAndS Y), (g : Ω) = Y.s' i → D₂ g = 0) ∧ (∀ g : closureAdjoinUAndS Y, ‖D₂ g‖₊ ≤ M₁ * ‖(g : Ω)‖₊) ∧
      (∀ (g : Qb.fieldRange) (h : closureAdjoinUAndS Y), (g : Ω) = h → (h : Ω) ∈ Y.Q.fieldRange → D g = D₂ h) ∧
      (∀ j (g : Qb.fieldRange), (g : Ω) = b j → D g = lb j * b j) ∧
      ∀ g : Qb.fieldRange, ‖D g‖₊ ≤ M * ‖(g : Ω)‖₊ := by
  obtain ⟨D₂, h1, h2, h3, h4⟩ := exists_derivation_closureAdjoinUAndS_extending Y D₀ M₁ hD₀ lu hlu
  obtain ⟨D, h5, h6, h7⟩ := exists_derivation_fieldRange_extending hT Y b r hr hb Qb hQ hQb D₂ M
    (fun g => (h4 g).trans (mul_le_mul_of_nonneg_right hM bot_le)) lb hlb
  exact ⟨D₂, D, h1, h2, h3, h4, h5, h6, h7⟩

theorem parameter_mem_fieldRange_embedding (Y : PushedEmbedding X) : Y.u ∈ Y.Q.fieldRange :=
  ⟨⟨Y.u, (le_sup_right : adjoin k _ ≤ adjoinTuple K ![Y.u]) (subset_adjoin k _ ⟨0, rfl⟩)⟩, Y.Q_u _ rfl⟩

theorem parameter_ne_zero (Y : PushedEmbedding X) : Y.u ≠ 0 := fun h => by
  have := (ProductChartPushforward.nnnorm_pushedEmbedding_variables Y).1
  rw [h, nnnorm_zero] at this
  exact Y.ru_pos.ne this

end Desingularization.SemistableReduction.FormalFlows.DerivationExtensionClosure
