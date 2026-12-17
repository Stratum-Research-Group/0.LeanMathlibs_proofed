import Desingularization.LogResolution.StableChartRefinement.TorusActionMonomialization
import Desingularization.LogResolution.StableChartRefinement.PartialMonomialSum
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace TorusGaussTuple

open Desingularization.LogResolution.PushedBall.TorusInvariants in
theorem isGaussTuple_of_isTorusAction {k Ω : Type u} [Field k] [NormedField Ω] {κg : Subfield Ω} [IsUltrametricDist Ω] [Algebra k Ω]
    (hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1) (K₀ : IntermediateField k Ω) {j : ℕ} (T : Fin j → Ω)
    {N : ℕ} (a : Fin N → Ω) (hGa : IsGaussTuple (normValuation Ω) (adjoinTuple K₀ T).val a 1)
    (hTor : ∀ i, ∃ Φ : AutomorphismFamily κg (adjoinTuple K₀ T) a, Φ.IsTorusAction K₀ T i) :
    IsGaussTuple (normValuation Ω) K₀.val T (fun i => normValuation Ω (T i)) := by
  refine isGaussTuple_of_forall_coeff_mul_pow_le T fun i G hG e => ?_
  obtain ⟨Φ, l, hK, hT⟩ := hTor i
  have hg : ∀ z, normValuation Ω (Φ.g z) = normValuation Ω z := fun z => Subtype.ext (Φ.iso z)
  have hFL : K₀ ⊔ adjoin k (T '' {i}ᶜ) ≤ adjoinTuple K₀ T :=
    sup_le le_sup_left ((adjoin.mono _ _ _ (Set.image_subset_range _ _)).trans le_sup_right)
  have hfix : ∀ y ∈ K₀ ⊔ adjoin k (T '' {i}ᶜ), Φ.g y = y := by
    have hle : K₀ ⊔ adjoin k (T '' {i}ᶜ) ≤ invariantField Φ.g := by
      refine sup_le (fun y hy => hK y hy) ((adjoin_le_iff).2 ?_)
      rintro _ ⟨i', hi', rfl⟩
      show Φ.g (T i') = T i'
      rw [hT i', if_neg (fun h => hi' (Set.mem_singleton_iff.2 h))]
    exact fun y hy => hle hy
  have hTL : T i ∈ adjoinTuple K₀ T :=
    (le_sup_right : adjoin k (Set.range T) ≤ adjoinTuple K₀ T) (subset_adjoin k _ ⟨i, rfl⟩)
  have hgt : Φ.g (T i) = T i * (1 + a l) := by rw [hT i, if_pos rfl]
  exact coeff_mul_pow_le_eval_of_apply_eq_mul_one_add (fun c hc => hw c hc) hGa l Φ.g hg hFL hfix hTL hgt G hG e

end TorusGaussTuple
end Desingularization.LogResolution.PushedBall
