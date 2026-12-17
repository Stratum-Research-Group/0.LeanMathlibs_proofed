import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ChartsOfValuations.ResidueMinpolyLift
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.Charts.AlgebraicResidueExtension

theorem chartExtendsAlgebraicResidue_of_chartExists {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1)
    (hM : ChartExistsOfParameters k Ω w) : ChartExtendsAlgebraicResidue k Ω w := by
  classical
  intro l K' C s z h r' c' x' y' R' hK' hR' hz hs hx' hy' hsI hxy hmin hhz hxv hr hs' hdim
  obtain ⟨B0, hB0, hRB⟩ := C.exists_isAffineModel_localRing_eq
  have hsz : ∀ a ∈ insert z s, w a ≤ 1 := by
    intro a ha
    rcases Finset.mem_insert.1 ha with rfl | ha
    exacts [hz, hs a ha]
  have hB := hB0.sup_adjoin hw (insert z s) hsz
  rw [Finset.coe_insert, ← hK'] at hB
  have hctr : localizationAtCenterSubalgebra w (B0 ⊔ Algebra.adjoin k (insert z (s : Set Ω))) = R' := by
    rw [hR', hRB, localizationAtCenterSubalgebra_sup_left]
  have hB1 : ∀ f ∈ C.R ⊔ Algebra.adjoin k (insert z (s : Set Ω)), w f ≤ 1 :=
    valuation_le_one_of_mem_sup_adjoin hw (fun f hf => C.valuation_le_one hf) (by
      intro a ha
      rcases ha with rfl | ha
      exacts [hz, hs a ha])
  have hle : ∀ f ∈ R', w f ≤ 1 := hR' ▸ valuation_le_one_of_mem_localizationAtCenterSubalgebra hB1
  have hRR : C.R ≤ R' := hR' ▸ (le_sup_left.trans (le_localizationAtCenterSubalgebra _))
  have hzR : z ∈ R' := hR' ▸ le_localizationAtCenterSubalgebra _ ((le_sup_right : Algebra.adjoin k (insert z (s : Set Ω)) ≤ _)
    (Algebra.subset_adjoin (Set.mem_insert _ _)))
  have hu : ∀ i, Sum.elim x' y' i ∈ R' ∧ w (Sum.elim x' y' i) < 1 := by
    rintro (i | j)
    exacts [hx' i, hy' j]
  have hsmall : ∀ H : Polynomial Ω, (∀ i, H.coeff i ∈ C.R) → (∀ i, w (H.coeff i) < 1) →
      MemIdealSpan R' (Sum.elim x' y') (H.eval z) := fun H hH h1 =>
    eval_memIdealSpan_of_coeff_lt_one hRR hzR hxy (fun f hf h1 => C.memIdealSpan_params hf h1) hH h1
  have hmax := memIdealSpan_of_lt_one_of_forall_eval hR' hB1 hu hsI (fun H hH h1 => memIdealSpan_eval_of_lt_one_of_isResidueMinpolyLift hRR hzR hu hle hmin hhz hsmall hH h1)
  obtain ⟨C', hC'R, hC'xy⟩ := hM K' (B0 ⊔ Algebra.adjoin k (insert z (s : Set Ω))) r' c' C.s x' y' C.W
    hB (by rw [hctr]; exact hx') (by rw [hctr]; exact hy') (fun l => by rw [hctr]; exact hRR (C.W_mem l))
    (by rw [hctr]; exact hmax) hxv C.resIndep hr hs' hdim
  exact ⟨C', hC'R.trans hctr, hC'xy⟩

end Desingularization.SemistableReduction.Charts
