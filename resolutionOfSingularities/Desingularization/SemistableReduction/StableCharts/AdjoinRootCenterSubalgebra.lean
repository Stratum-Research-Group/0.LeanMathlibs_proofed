import Desingularization.SemistableReduction.StableCharts.ResidueMinpolyLiftEvaluation
open scoped NNReal
open Polynomial
universe u
namespace Desingularization.SemistableReduction.FormalFlows.CenterSubalgebraRegularity
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.Charts Desingularization.SemistableReduction.Charts.AlgebraicResidueExtension

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
variable {r : ℕ} {κ : Type} [Fintype κ]

theorem adjoin_range_le_adjoin_insert (x : Fin r → Ω) (u : κ → Ω) (θ : Ω) :
    Algebra.adjoin k (Set.range (Sum.elim x u)) ≤ Algebra.adjoin k (insert θ (Set.range (Sum.elim x u))) :=
  Algebra.adjoin_mono (Set.subset_insert _ _)

theorem centerSubalgebra_adjoin_insert_eq (x : Fin r → Ω) (u : κ → Ω) (θ : Ω) :
    localizationAtCenterSubalgebra w (Algebra.adjoin k (insert θ (Set.range (Sum.elim x u)))) =
      localizationAtCenterSubalgebra w (localizationAtCenterSubalgebra w (Algebra.adjoin k (Set.range (Sum.elim x u))) ⊔ Algebra.adjoin k (insert θ (∅ : Set Ω))) := by
  rw [localizationAtCenterSubalgebra_sup_left, Set.insert_eq, Set.insert_eq, Set.union_empty, Algebra.adjoin_union, sup_comm]

theorem memIdealSpan_sumElim_adjoin_insert_root_of_lt_one (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) (x : Fin r → Ω) (u : κ → Ω) (θ : Ω)
    (G : (MvPolynomial (Fin r ⊕ κ) k)[X])
    (hD1 : ∀ f ∈ Algebra.adjoin k (insert θ (Set.range (Sum.elim x u))), w f ≤ 1) (hGm : G.Monic)
    (hroot : (G.map (MvPolynomial.aeval (Sum.elim x u)).toRingHom).eval θ = 0)
    (hder : w ((derivative (G.map (MvPolynomial.aeval (Sum.elim x u)).toRingHom)).eval θ) = 1)
    (hx : ∀ i, w (x i) < 1) {d : ℕ} (z : Fin d → Ω)
    (hzm : ∀ j, z j ∈ localizationAtCenterSubalgebra w (Algebra.adjoin k (Set.range u)) ∧ w (z j) < 1)
    (hzI : ∀ f ∈ localizationAtCenterSubalgebra w (Algebra.adjoin k (Set.range u)), w f < 1 →
      MemIdealSpan (localizationAtCenterSubalgebra w (Algebra.adjoin k (Set.range u))) z f) :
    ∀ f ∈ localizationAtCenterSubalgebra w (Algebra.adjoin k (insert θ (Set.range (Sum.elim x u)))), w f < 1 →
      MemIdealSpan (localizationAtCenterSubalgebra w (Algebra.adjoin k (insert θ (Set.range (Sum.elim x u))))) (Sum.elim x z) f := by
  set P := Algebra.adjoin k (Set.range (Sum.elim x u)) with hPdef
  set D := Algebra.adjoin k (insert θ (Set.range (Sum.elim x u))) with hDdef
  have hPD : P ≤ D := adjoin_range_le_adjoin_insert x u θ
  have hP1 : ∀ f ∈ P, w f ≤ 1 := fun f hf => hD1 f (hPD hf)
  have hR1 : ∀ f ∈ localizationAtCenterSubalgebra w D, w f ≤ 1 := valuation_le_one_of_mem_localizationAtCenterSubalgebra hD1
  have hRR : localizationAtCenterSubalgebra w P ≤ localizationAtCenterSubalgebra w D := localizationAtCenterSubalgebra_mono hPD
  have hθ : θ ∈ localizationAtCenterSubalgebra w D := le_localizationAtCenterSubalgebra D (Algebra.subset_adjoin (Set.mem_insert _ _))
  have hθ1 : w θ ≤ 1 := hR1 _ hθ
  have hSD : Algebra.adjoin k (Set.range u) ≤ D := (adjoin_range_le_adjoin_range_sumElim x u).trans hPD
  have hu : ∀ i, Sum.elim x z i ∈ localizationAtCenterSubalgebra w D ∧ w (Sum.elim x z i) < 1 := by
    rintro (i | j)
    · exact ⟨le_localizationAtCenterSubalgebra D (hPD (left_mem_adjoin_range_sumElim x u i)), hx i⟩
    · exact ⟨localizationAtCenterSubalgebra_mono hSD (hzm j).1, (hzm j).2⟩
  have hmP := memIdealSpan_sumElim_centerSubalgebra_of_lt_one x u hx hP1 z hzI
  have hsmall : ∀ H : Polynomial Ω, (∀ i, H.coeff i ∈ localizationAtCenterSubalgebra w P) → (∀ i, w (H.coeff i) < 1) →
      MemIdealSpan (localizationAtCenterSubalgebra w D) (Sum.elim x z) (H.eval θ) := fun H hH h1 =>
    eval_memIdealSpan_of_coeff_lt_one hRR hθ (fun i => MemIdealSpan.self i) hmP hH h1
  set g := G.map (MvPolynomial.aeval (Sum.elim x u)).toRingHom with hg
  have hgc : ∀ i, g.coeff i ∈ localizationAtCenterSubalgebra w P := fun i => by
    rw [hg, coeff_map]; exact le_localizationAtCenterSubalgebra P (aeval_mem_adjoin_range _ _)
  obtain ⟨h, hm⟩ := exists_isResidueMinpolyLift hw (valuation_le_one_of_mem_localizationAtCenterSubalgebra hP1) (localizationAtCenterSubalgebra_idem P) hθ1 (hGm.map _) hgc
    (by rw [hroot, map_zero]; exact zero_lt_one)
  have hhz := memIdealSpan_eval_isResidueMinpolyLift hRR hθ hθ1 (valuation_le_one_of_mem_localizationAtCenterSubalgebra hP1) (fun f hf h1 => inv_mem_localizationAtCenterSubalgebra hf h1) hsmall hm hgc hroot hder
  have hB1 : ∀ f ∈ localizationAtCenterSubalgebra w P ⊔ Algebra.adjoin k (insert θ (∅ : Set Ω)), w f ≤ 1 := by
    intro f hf
    refine hR1 f ?_
    rw [hDdef, centerSubalgebra_adjoin_insert_eq]; exact le_localizationAtCenterSubalgebra _ hf
  exact memIdealSpan_of_lt_one_of_forall_eval (centerSubalgebra_adjoin_insert_eq x u θ) hB1 hu (fun a ha => absurd ha (Set.notMem_empty a))
    (fun H hH h1 => memIdealSpan_eval_of_lt_one_of_isResidueMinpolyLift hRR hθ hu hR1 hm hhz hsmall hH h1)

end Desingularization.SemistableReduction.FormalFlows.CenterSubalgebraRegularity
