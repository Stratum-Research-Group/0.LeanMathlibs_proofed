import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SmallEmbedding
open Cardinal Filter Topology
universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SmallExtensions
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.WeightedSeries

section
variable {k P : Type u} [Field k] [NormedField P] [IsUltrametricDist P] [Algebra k P]

theorem exists_realization_single (hE : Desingularization.SemistableReduction.RegularModels.HullDynamics.universalEmbedding.{u}) (hX : Desingularization.SemistableReduction.RegularModels.HullDynamics.universalExtension.{u}) (hBig : LargeAction k P)
    (M : IntermediateField k P) (A : Set P) (hMA : (M : Set P) ⊆ A) (hSA : SmallSet A) (a : ℕ → P)
    (ha : ∀ j, a j ∈ IntermediateField.adjoin k A) (U : Ultrafilter ℕ) (H : ℕ → P ≃ₐ[k] P)
    (hH : ∀ n, IsIsoOver (M : Set P) (H n)) : ∃ h : P ≃ₐ[k] P, IsIsoOver (M : Set P) h ∧
      ∀ j, Tendsto (fun n => ‖H n (a j) - a j‖) (U : Filter ℕ) (𝓝 ‖h (a j) - a j‖) := by
  obtain ⟨h0, hA⟩ := hSA
  have hMle : Cardinal.mk M ≤ Cardinal.mk A := Cardinal.mk_le_mk_of_subset hMA
  have hkM : Cardinal.mk k ≤ Cardinal.mk M :=
    Cardinal.mk_le_of_injective (algebraMap k M).injective
  have hM : Cardinal.mk M < Cardinal.mk (residue P) := lt_of_le_of_lt hMle hA
  have hM' : Cardinal.mk (IntermediateField.adjoin k A) < Cardinal.mk (residue P) :=
    lt_of_le_of_lt (IntermediateField.cardinalMk_adjoin_le k A)
      (max_lt (max_lt (lt_of_le_of_lt (hkM.trans hMle) hA) hA) h0)
  have hHn : ∀ n x, ‖H n x‖ = ‖x‖ := fun n => (hH n).1
  choose Φ hΦ using exists_limit U H hHn a
  have hMad : ∀ x ∈ M, x ∈ IntermediateField.adjoin k A := fun x hx =>
    IntermediateField.subset_adjoin k A (hMA hx)
  obtain ⟨y, hy⟩ := exists_embedding_small hE hBig (IntermediateField.adjoin k A) h0 hM' Φ
    (fun x _ => tendsto_nhds_unique (hΦ _) (by simpa using tendsto_const_nhds))
    (fun F G _ _ => ⟨tendsto_nhds_unique (hΦ (F * G)) (by simpa [map_mul, norm_mul] using (hΦ F).mul (hΦ G)),
      le_of_tendsto_of_tendsto' (hΦ (F + G)) ((hΦ F).max (hΦ G)) fun n => by
        simpa [map_add] using IsUltrametricDist.norm_add_le_max _ _⟩)
    (fun F => ge_of_tendsto' (hΦ F) fun n => norm_nonneg _)
  obtain ⟨h, hhM, hha⟩ := exists_small_extension hX hBig M a y h0 hM (fun F hF => by
    rw [hy F (fun I => hMad _ (hF I))]
    refine tendsto_nhds_unique (hΦ F) ?_
    have : (fun n => ‖MvPolynomial.eval (fun j => H n (a j)) F‖) = fun _ => ‖MvPolynomial.eval a F‖ := by
      funext n; rw [eval_eq_of_invariant (H n) a F (fun I => (hH n).2 _ (hF I)), hHn]
    rw [this]; exact tendsto_const_nhds)
  refine ⟨h, hhM, fun j => ?_⟩
  have hF : ∀ I, (MvPolynomial.X j - MvPolynomial.C (a j) : MvPolynomial ℕ P).coeff I ∈
      IntermediateField.adjoin k A := by
    intro I
    classical
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X', MvPolynomial.coeff_C]
    refine sub_mem ?_ ?_ <;> split_ifs
    exacts [one_mem _, zero_mem _, ha j, zero_mem _]
  have e1 := hy _ hF
  simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C] at e1
  rw [hha j, e1]
  have e2 := hΦ (MvPolynomial.X j - MvPolynomial.C (a j))
  simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C] at e2
  exact e2

end
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SmallExtensions
