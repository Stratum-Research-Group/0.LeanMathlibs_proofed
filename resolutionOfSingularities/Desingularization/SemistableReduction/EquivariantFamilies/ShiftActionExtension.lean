import Desingularization.SemistableReduction.EquivariantFamilies.ShiftActionInverse
open Set MvPolynomial IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.ShiftAction
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization Desingularization.AbsorbingWords.HahnSeriesApproximation

universe u

variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ] [IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ)]
  {K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {Ch : MonomialChart (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K} {j : Fin Ch.c} {r : ℝ≥0}
  {u : Desingularization.AbsorbingWords.RealHahnSeries κ} {θ : Desingularization.AbsorbingWords.RealHahnSeries κ} {G : Polynomial (MvPolynomial Ch.CoordinateIndex k)}
  {N : ℕ} {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ}

theorem exists_algEquiv_extending_shiftAction (hBig : LargeField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (hHenselizationIsImmediateIdempotent : ImmediateExtensions.HenselizationIsImmediateIdempotent k (Desingularization.AbsorbingWords.RealHahnSeries κ) (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)))
    (hHF : LocalMonomialization.HenselizationProperties k (Desingularization.AbsorbingWords.RealHahnSeries κ) (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ))) (H : ShiftHypotheses Ch j r u)
    (htriv : ∀ c : k, ‖algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c‖ ≤ 1) (hstd : Ch.IsStandardEtale θ G)
    (hS : Desingularization.HenselianFunctions.ExistsUniqueHenselSolution (ValuationIntegerPolynomialRing K u) (Desingularization.AbsorbingWords.RealHahnSeries κ) (maxIdealPolynomial K u)) (ha : IsGaussTuple (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K.val a 1)
    (hu : IsGaussTuple (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) (adjoinTuple K a).val ![u] (fun _ => r))
    (hfin : Algebra.trdeg k (adjoinTuple (K ⊔ k⟮u⟯) a) < Cardinal.aleph0) (j₀ : Fin N) :
    ∃ g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ, (∀ z, ‖g z‖ = ‖z‖) ∧ (∀ i, g (a i) = a i) ∧
      g '' Desingularization.henselization (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) (adjoinTuple (K ⊔ k⟮u⟯) a) = Desingularization.henselization (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) (adjoinTuple (K ⊔ k⟮u⟯) a) ∧
      (∀ x : (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)),
        g x = shiftAction (C := Ch) (j := j) (r := r) (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)).val
          (1 * a j₀) x) ∧
      (∀ x : (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)),
        g.symm x = shiftAction (C := Ch) (j := j) (r := r) (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)).val
          (-1 * a j₀) x) := by
  have haj : ‖a j₀‖ = 1 := by
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) (ha.1 j₀)
    simpa [normValuation_apply] using this
  have hsp : ‖(1 : Desingularization.AbsorbingWords.RealHahnSeries κ) * a j₀‖ ≤ 1 := by rw [one_mul, haj]
  have hsm : ‖(-1 : Desingularization.AbsorbingWords.RealHahnSeries κ) * a j₀‖ ≤ 1 := by rw [norm_mul, norm_neg, norm_one, one_mul, haj]
  obtain ⟨ψ, hψ1, hψ2, hψ3, -⟩ := exists_extension_shiftAction_fixing_tuple (Ch := Ch) (j := j) H ha hu hsp
  obtain ⟨ψm, hψm1, hψm2, -, -⟩ := exists_extension_shiftAction_fixing_tuple (Ch := Ch) (j := j) H ha hu hsm
  obtain ⟨g, hg1, hg2⟩ := hBig.ext (adjoinTuple (K ⊔ k⟮u⟯) a) hfin ψ hψ3
  have hgK : ∀ x : (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)),
      g x = shiftAction (C := Ch) (j := j) (r := r) (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)).val
        (1 * a j₀) x := fun x => by
    have e1 := hg2 (IntermediateField.inclusion (sup_adjoin_le_adjoinTuple K u a) x)
    rw [IntermediateField.coe_inclusion] at e1
    exact e1.trans (hψ1 x)
  have hga : ∀ i, g (a i) = a i := fun i => (hg2 ⟨a i, mem_adjoinTuple_sup K u a i⟩).trans (hψ2 i)
  have hgsK := algEquiv_symm_eq_shiftAction_neg H haj.le g hg1 (hga j₀) hgK
  have hgsa : ∀ i, g.symm (a i) = a i := fun i => by
    rw [← hga i, AlgEquiv.symm_apply_apply, hga]
  have hgsL := algEquiv_symm_comp_val_eq H hsm g hgsK hgsa ψm hψm1 hψm2
  have hgL : ∀ x ∈ adjoinTuple (K ⊔ k⟮u⟯) a, g x ∈ Desingularization.henselization (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) (adjoinTuple (K ⊔ k⟮u⟯) a) :=
    fun x hx => by
      have e1 := hg2 ⟨x, hx⟩
      have e2 := apply_mem_henselization_adjoinTuple hHenselizationIsImmediateIdempotent hHF H (Or.inl rfl) htriv hstd hS (mem_adjoinTuple_sup K u a j₀) haj.le ψ hψ1
        hψ2 ⟨x, hx⟩
      rw [← e1] at e2
      exact e2
  have hgsL' : ∀ x ∈ adjoinTuple (K ⊔ k⟮u⟯) a, g.symm x ∈ Desingularization.henselization (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) (adjoinTuple (K ⊔ k⟮u⟯) a) :=
    fun x hx => by
      have e1 := congrArg (fun φ : adjoinTuple (K ⊔ k⟮u⟯) a →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ => φ ⟨x, hx⟩) hgsL
      have e2 := apply_mem_henselization_adjoinTuple hHenselizationIsImmediateIdempotent hHF H (Or.inr rfl) htriv hstd hS (mem_adjoinTuple_sup K u a j₀) haj.le ψm hψm1
        hψm2 ⟨x, hx⟩
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, IntermediateField.coe_val] at e1
      rw [← e1] at e2
      exact e2
  have hgs1 : ∀ z, ‖g.symm z‖ = ‖z‖ := fun z => by
    rw [← hg1 (g.symm z), AlgEquiv.apply_symm_apply]
  refine ⟨g, hg1, hga, Set.Subset.antisymm (image_henselization_subset hHenselizationIsImmediateIdempotent g hg1 _ hgL) fun y hy => ?_, hgK, hgsK⟩
  exact ⟨g.symm y, image_henselization_subset hHenselizationIsImmediateIdempotent g.symm hgs1 _ hgsL' ⟨y, hy, rfl⟩, by simp⟩

end Desingularization.SemistableReduction.EquivariantActions.ShiftAction
