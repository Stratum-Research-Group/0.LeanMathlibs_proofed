import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TorusInvariantValuation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PushedEmbeddings
open IntermediateField Polynomial
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

namespace AdjoinEmptyPoint

open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InvariantField in
theorem hasMonomialLocalUniformization_adjoinParams_of_isTorusAction {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]
    (hw : ValuationCharts.GroundFields.IsGround k Ω (normValuation Ω)) (hDiv : ValuationCharts.DivisorOfMonomialIsMonomial k Ω (normValuation Ω)) (K₀ : IntermediateField k Ω) {j : ℕ} (T : Fin j → Ω)
    {N : ℕ} (a : Fin N → Ω) (hEssFiniteType : Algebra.EssFiniteType k K₀) (hne : ∀ i, T i ≠ 0)
    (hGa : IsGaussTuple (normValuation Ω) (adjoinParams K₀ T).val a 1) (hTor : ∀ i, ∃ Φ : ParameterFamily (adjoinParams K₀ T) a, Φ.IsTorusAction K₀ T i)
    (hE : HasMonomialLocalUniformization (normValuation Ω) K₀) : HasMonomialLocalUniformization (normValuation Ω) (adjoinParams K₀ T) := by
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
  refine hasMonomialLocalUniformization_sup_adjoin_of_isGaussVariable hw hDiv hEssFiniteType T (fun m hm => ⟨hne _, fun G hG e => ?_⟩) hE
  refine key ⟨m, hm⟩ (adjoinFirstVariables K₀ T m) (sup_le_sup_left (adjoin.mono _ _ _ ?_) K₀) G hG e
  rintro _ ⟨i, hi, rfl⟩
  refine ⟨i, fun h => ?_, rfl⟩
  have : (i : ℕ) = m := congrArg Fin.val (Set.mem_singleton_iff.1 h)
  simp only [Set.mem_ofPred_eq] at hi; omega

theorem nnnorm_det_submatrix_equiv {F : Type*} [NormedField F] {I n : Type*} [Fintype I] [DecidableEq I] [Fintype n]
    [DecidableEq n] (M : Matrix n n F) (σ τ : I ≃ n) : ‖(M.submatrix σ τ).det‖₊ = ‖M.det‖₊ := by
  have h : M.submatrix σ τ = (M.submatrix (τ.symm.trans σ) id).submatrix τ τ := by
    ext i j; simp
  rw [h, Matrix.det_submatrix_equiv_self, Matrix.det_permute, nnnorm_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (τ.symm.trans σ)) with h1 | h1 <;> simp [h1]

theorem algHom_mem_of_mem_sup_adjoin {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {L : IntermediateField k Ω}
    (Q : L →ₐ[k] Ω) (E : IntermediateField k Ω) (M : IntermediateField k Ω) (S : Set Ω)
    (hL' : M ⊔ adjoin k S ≤ L) (hM : ∀ f : L, (f : Ω) ∈ M → Q f ∈ E) (hS : ∀ f : L, (f : Ω) ∈ S → Q f ∈ E) (f : L)
    (hf : (f : Ω) ∈ M ⊔ adjoin k S) : Q f ∈ E := by
  let T' : IntermediateField k Ω := (E.comap Q).map L.val
  have hmem : ∀ g : L, Q g ∈ E → (g : Ω) ∈ T' := fun g hg => ⟨g, hg, rfl⟩
  have hMT : M ⊔ adjoin k S ≤ T' := by
    refine sup_le (fun z hz => ?_) ((adjoin_le_iff).2 fun z hz => ?_)
    · exact hmem ⟨z, hL' (le_sup_left (b := adjoin k S) hz)⟩ (hM _ hz)
    · exact hmem ⟨z, hL' ((le_sup_right : adjoin k S ≤ M ⊔ adjoin k S) (subset_adjoin k _ hz))⟩ (hS _ hz)
  obtain ⟨g, hg, hgf⟩ := hMT hf
  have : g = f := Subtype.ext hgf
  rw [← this]; exact hg

end AdjoinEmptyPoint

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
