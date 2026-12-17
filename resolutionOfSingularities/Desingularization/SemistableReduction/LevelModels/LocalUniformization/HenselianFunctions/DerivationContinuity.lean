import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.DerivationOnFieldRangeAdjoin
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.DerivationMatrixDeterminant
open IntermediateField MvPolynomial Filter Topology Set
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ContinuousDerivations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem mem_closureAdjoinParameters_of_mem_closure (Y : PushedEmbedding X) {z : Ω} (hz : z ∈ closure (K : Set Ω)) : z ∈ closureAdjoinParameters Y :=
  closure_mono (fun _ hx => (le_sup_left : K ≤ adjoinParameters Y) hx) hz

theorem continuous_derivation_of_nnnorm_le {E : IntermediateField k Ω} (D : Derivation k E Ω) (M : ℝ≥0)
    (hD : ∀ g : E, ‖D g‖₊ ≤ M * ‖(g : Ω)‖₊) : Continuous fun g : E => D g := by
  refine (LipschitzWith.of_dist_le_mul (K := M) fun a b => ?_).continuous
  rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm, ← map_sub]
  have := hD (a - b)
  exact_mod_cast this

theorem derivation_mem_closure_of_mem_closure {E : IntermediateField k Ω} (hKE : K ≤ E) (D : Derivation k E Ω) (M : ℝ≥0)
    (hD : ∀ g : E, ‖D g‖₊ ≤ M * ‖(g : Ω)‖₊) (hK : ∀ f : K, D ⟨f, hKE f.2⟩ ∈ K) (z : E)
    (hz : (z : Ω) ∈ closure (K : Set Ω)) : D z ∈ closure (K : Set Ω) := by
  set S : Set E := {g | (g : Ω) ∈ K}
  have hcl : z ∈ closure S := by
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    have h1 : ((↑) : E → Ω) '' S = (K : Set Ω) := by
      ext w; constructor
      · rintro ⟨g, hg, rfl⟩; exact hg
      · intro hw; exact ⟨⟨w, hKE hw⟩, hw, rfl⟩
    show (z : Ω) ∈ closure _
    convert hz using 2
  have himg := image_closure_subset_closure_image (f := fun g : E => D g) (s := S) (continuous_derivation_of_nnnorm_le D M hD)
  have h2 : (fun g : E => D g) '' S ⊆ (K : Set Ω) := by
    rintro _ ⟨g, hg, rfl⟩
    have := hK ⟨g, hg⟩
    exact this
  exact closure_mono h2 (himg ⟨z, hcl, rfl⟩)

theorem derivation_prod_pow_of_eq_mul {E : IntermediateField k Ω} (D : Derivation k E Ω) {e : ℕ} (s : Fin e → E) (κ : Ω)
    (hs : ∀ i, D (s i) = κ * s i) (d : Fin e →₀ ℕ) :
    D (∏ i, s i ^ d i) = (d.degree : Ω) * κ * ∏ i, ((s i : Ω)) ^ d i := by
  have hpow : ∀ i (m : ℕ), D (s i ^ m) = (m : Ω) * κ * (s i : Ω) ^ m := by
    intro i m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, D.leibniz, ih, hs, Algebra.smul_def, Algebra.smul_def]
      simp only [IntermediateField.algebraMap_apply, IntermediateField.coe_pow]
      push_cast; ring
  have key : ∀ t : Finset (Fin e), D (∏ i ∈ t, s i ^ d i) =
      ((∑ i ∈ t, d i : ℕ) : Ω) * κ * ∏ i ∈ t, ((s i : Ω)) ^ d i := by
    intro t
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert j t hj ih =>
      rw [Finset.prod_insert hj, D.leibniz, ih, hpow, Algebra.smul_def, Algebra.smul_def,
        Finset.sum_insert hj, Finset.prod_insert hj]
      simp only [IntermediateField.algebraMap_apply, IntermediateField.coe_pow, IntermediateField.coe_prod]
      push_cast; ring
  rw [key, Finsupp.degree_eq_sum]

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ContinuousDerivations
