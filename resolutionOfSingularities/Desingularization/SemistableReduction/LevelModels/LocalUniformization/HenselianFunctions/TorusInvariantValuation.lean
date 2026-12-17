import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleCriterion
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StabilityProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GroundFieldGaussExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.MonomialDivisor
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.HenselRootMonomial
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace InvariantField
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

def invariantField (g : Ω ≃ₐ[k] Ω) : IntermediateField k Ω where
  carrier := {y | g y = y}
  mul_mem' {x y} hx hy := by simp only [Set.mem_ofPred_eq, map_mul] at *; rw [hx, hy]
  one_mem' := map_one g
  add_mem' {x y} hx hy := by simp only [Set.mem_ofPred_eq, map_add] at *; rw [hx, hy]
  zero_mem' := map_zero g
  algebraMap_mem' c := g.commutes c
  inv_mem' x hx := by simp only [Set.mem_ofPred_eq, map_inv₀] at *; rw [hx]

abbrev adjoinFirstVariables (K₀ : IntermediateField k Ω) {j : ℕ} (T : Fin j → Ω) (m : ℕ) : IntermediateField k Ω :=
  K₀ ⊔ adjoin k (T '' {i | (i : ℕ) < m})

theorem adjoinFirstVariables_succ (K₀ : IntermediateField k Ω) {j : ℕ} (T : Fin j → Ω) {m : ℕ} (hm : m < j) :
    adjoinFirstVariables K₀ T (m + 1) = adjoinFirstVariables K₀ T m ⊔ k⟮T ⟨m, hm⟩⟯ := by
  apply le_antisymm
  · refine sup_le (le_sup_left.trans le_sup_left) ((adjoin_le_iff).2 ?_)
    rintro _ ⟨i, hi, rfl⟩
    simp only [Set.mem_ofPred_eq] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
    · exact (le_sup_left : adjoinFirstVariables K₀ T m ≤ _)
        ((le_sup_right : adjoin k _ ≤ adjoinFirstVariables K₀ T m) (subset_adjoin k _ ⟨i, hi, rfl⟩))
    · have : i = ⟨m, hm⟩ := Fin.ext hi
      subst this
      exact (le_sup_right : k⟮T ⟨m, hm⟩⟯ ≤ _) (mem_adjoin_simple_self k _)
  · refine sup_le (sup_le le_sup_left ((adjoin.mono _ _ _ ?_).trans le_sup_right)) ?_
    · exact Set.image_mono fun i (hi : (i : ℕ) < m) => (Nat.lt_succ_of_lt hi : (i : ℕ) < m + 1)
    · refine adjoin_simple_le_iff.2
        ((le_sup_right : adjoin k _ ≤ adjoinFirstVariables K₀ T (m + 1)) (subset_adjoin k _ ?_))
      exact ⟨⟨m, hm⟩, Nat.lt_succ_self m, rfl⟩

theorem adjoinFirstVariables_zero (K₀ : IntermediateField k Ω) {j : ℕ} (T : Fin j → Ω) : adjoinFirstVariables K₀ T 0 = K₀ := by
  simp [adjoinFirstVariables]

theorem adjoinFirstVariables_eq_sup_adjoin_range (K₀ : IntermediateField k Ω) {j : ℕ} (T : Fin j → Ω) :
    adjoinFirstVariables K₀ T j = K₀ ⊔ adjoin k (Set.range T) := by
  have : T '' {i | (i : ℕ) < j} = Set.range T := by
    rw [← Set.image_univ]; congr 1; ext i; simp
  rw [adjoinFirstVariables, this]

variable [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω]

theorem hasMonomialLocalUniformization_sup_adjoin_of_isGaussVariable (hw : ValuationCharts.GroundFields.IsGround k Ω w) (hDiv : ValuationCharts.DivisorOfMonomialIsMonomial k Ω w) {K₀ : IntermediateField k Ω}
    (hK₀ : Algebra.EssFiniteType k K₀) {j : ℕ} (T : Fin j → Ω)
    (hg : ∀ m (hm : m < j), IsGaussVariable w (adjoinFirstVariables K₀ T m) (T ⟨m, hm⟩)) (hE : HasMonomialLocalUniformization w K₀) :
    HasMonomialLocalUniformization w (K₀ ⊔ adjoin k (Set.range T)) := by
  have key : ∀ m, m ≤ j → Algebra.EssFiniteType k (adjoinFirstVariables K₀ T m) ∧ HasMonomialLocalUniformization w (adjoinFirstVariables K₀ T m) := by
    intro m
    induction m with
    | zero => intro _; rw [adjoinFirstVariables_zero]; exact ⟨hK₀, hE⟩
    | succ m ih =>
      intro hm
      obtain ⟨h1, h2⟩ := ih (by omega)
      rw [adjoinFirstVariables_succ K₀ T (by omega : m < j)]
      exact ⟨ValuationCharts.HenselianInvariance.essFiniteType_sup h1 _,
        (ValuationCharts.GroundFields.localUniformizationGaussExtension_of_isGround hw hDiv _ _ h1 (hg m (by omega)) h2).1⟩
  rw [← adjoinFirstVariables_eq_sup_adjoin_range]; exact (key j le_rfl).2

end InvariantField

open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InvariantField in
theorem torusInvariantValuationIsGauss_of_isGround {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]
    (hw : ValuationCharts.GroundFields.IsGround k Ω (normValuation Ω)) (hDiv : ValuationCharts.DivisorOfMonomialIsMonomial k Ω (normValuation Ω)) : TorusInvariantValuationIsGauss k Ω := by
  intro K₀ j T N a hFiniteTypeExtension hAI hGa hTor
  have key : ∀ i (F : IntermediateField k Ω), F ≤ K₀ ⊔ adjoin k (T '' {i}ᶜ) → ∀ G : Polynomial Ω,
      (∀ e, G.coeff e ∈ F) → ∀ e, normValuation Ω (G.coeff e) * normValuation Ω (T i) ^ e ≤ normValuation Ω (G.eval (T i)) := by
    intro i F hF G hG e
    obtain ⟨Φ, l, hK, hT⟩ := hTor i
    have hg : ∀ z, normValuation Ω (Φ.g z) = normValuation Ω z := fun z => Subtype.ext (Φ.iso z)
    have hFL : K₀ ⊔ adjoin k (T '' {i}ᶜ) ≤ adjoinParams K₀ T :=
      sup_le le_sup_left ((adjoin.mono _ _ _ (Set.image_subset_range _ _)).trans le_sup_right)
    have hfix : ∀ y ∈ K₀ ⊔ adjoin k (T '' {i}ᶜ), Φ.g y = y := by
      have : K₀ ⊔ adjoin k (T '' {i}ᶜ) ≤ invariantField Φ.g := by
        refine sup_le (fun y hy => hK y hy) ((adjoin_le_iff).2 ?_)
        rintro _ ⟨i', hi', rfl⟩
        show Φ.g (T i') = T i'
        rw [hT i', if_neg (fun h => hi' (Set.mem_singleton_iff.2 h))]
      exact fun y hy => this hy
    have hTL : T i ∈ adjoinParams K₀ T :=
      (le_sup_right : adjoin k (Set.range T) ≤ adjoinParams K₀ T) (subset_adjoin k _ ⟨i, rfl⟩)
    have hgt : Φ.g (T i) = T i * (1 + a l) := by rw [hT i, if_pos rfl]
    exact coeff_mul_pow_le_eval_of_apply_eq_mul_one_add hw hGa l Φ.g hg hFL hfix hTL hgt G (fun e => hF (hG e)) e
  refine ⟨isGaussTuple_of_forall_coeff_mul_pow_le_eval T fun i G hG e => key i _ le_rfl G hG e, fun hE => ?_⟩
  refine hasMonomialLocalUniformization_sup_adjoin_of_isGaussVariable hw hDiv hFiniteTypeExtension T (fun m hm => ⟨hAI.ne_zero _, fun G hG e => ?_⟩) hE
  refine key ⟨m, hm⟩ (adjoinFirstVariables K₀ T m) (sup_le_sup_left (adjoin.mono _ _ _ ?_) K₀) G hG e
  rintro _ ⟨i, hi, rfl⟩
  refine ⟨i, fun h => ?_, rfl⟩
  have : (i : ℕ) = m := congrArg Fin.val (Set.mem_singleton_iff.1 h)
  simp only [Set.mem_ofPred_eq] at hi; omega

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
