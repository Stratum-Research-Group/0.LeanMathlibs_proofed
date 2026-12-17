import Desingularization.SemistableReduction.SeriesFamilies.UnitAevalCons
open MvPolynomial IsLocalRing
namespace Desingularization.SemistableReduction.BallFamilies.ExistsLogCoordinatesWithResidueParameter
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isSeparable_residueField_adjoin_residue (i : K →ₐ[k] K') (R₀ : Subalgebra k K) (S : Subalgebra k K') [IsLocalRing S] (ν : K')
    {d : ℕ} (W : Fin d → K) (hmap : R₀.map i ≤ S) (hν : Desingularization.LogRegularModels.IsUnitIn S ν)
    (hH1 : ∀ (s : Finset ℕ) (a : ℕ → K), (∀ n, a n ∈ R₀) →
      (Desingularization.LogRegularModels.IsUnitIn S (∑ n ∈ s, i (a n) * ν ^ n) ↔ ∃ n ∈ s, Desingularization.LogRegularModels.IsUnitIn R₀ (a n)))
    (hH2 : ∀ f ∈ S, ∃ n ∈ Algebra.adjoin k (i '' (R₀ : Set K) ∪ {ν}),
      ∃ e ∈ Algebra.adjoin k (i '' (R₀ : Set K) ∪ {ν}), Desingularization.LogRegularModels.IsUnitIn S e ∧ f * e - n ∈ Desingularization.LogRegularModels.nonUnits S)
    (hsep : ∀ f ∈ R₀, ∃ q : MvPolynomial (Option (Fin d)) k,
      aeval (fun o => Option.elim o f W) q ∈ Desingularization.LogRegularModels.nonUnits R₀ ∧
      Desingularization.LogRegularModels.IsUnitIn R₀ (aeval (fun o => Option.elim o f W) (pderiv none q)))
    (w : Fin (d + 1) → S) (hw : ∀ j, (w j : K') = (Fin.cons ν (fun l => i (W l)) : Fin (d + 1) → K') j) :
    ∀ x : ResidueField S,
      IsSeparable (IntermediateField.adjoin k (Set.range fun j => residue S (w j))) x := by
  set L := IntermediateField.adjoin k (Set.range fun j => residue S (w j))
  set SC := separableClosure L (ResidueField S)
  have hiS : ∀ a ∈ R₀, i a ∈ S := fun a ha => hmap ⟨a, ha, rfl⟩
  have hL : ∀ x ∈ L, x ∈ SC := fun x hx =>
    mem_separableClosure_iff.2 (isSeparable_algebraMap (K := ResidueField S) (⟨x, hx⟩ : L))
  have h1 : ∀ f (hf : f ∈ R₀), residue S ⟨i f, hiS f hf⟩ ∈ SC := by
    intro f hf
    obtain ⟨q, hq0, hq1⟩ := hsep f hf
    rw [mem_separableClosure_iff]
    set wS : Fin d → S := fun l => w l.succ
    have hwS : ∀ l, (wS l : K') = i (W l) := fun l => by simp [wS, hw]
    have hev : ∀ q' : MvPolynomial (Option (Fin d)) k, i (aeval (fun o => Option.elim o f W) q') =
        ((aeval (fun o => Option.elim o (⟨i f, hiS f hf⟩ : S) wS) q' : S) : K') := by
      intro q'
      rw [comp_aeval_apply, ← ExistsHomogeneousLogCoord.aeval_coe]
      congr 2; funext o; cases o <;> simp [hwS]
    apply isSeparable_of_simple_root_mvPolynomial L (fun l => residue S (wS l))
      (fun l => IntermediateField.subset_adjoin _ _ ⟨l.succ, rfl⟩) _ q
    · have : ((aeval (fun o => Option.elim o (⟨i f, hiS f hf⟩ : S) wS) q : S) : K') ∈ Desingularization.LogRegularModels.nonUnits S := by
        rw [← hev]
        exact ⟨hiS _ hq0.1, fun h => hq0.2 ((isUnitIn_map_iff i R₀ S ν hH1 hq0.1).1 h)⟩
      rw [ExistsHomogeneousLogCoord.mem_nonUnits_coe_iff_residue_eq_zero, ExistsHomogeneousLogCoord.residue_aeval, ExistsHomogeneousLogCoord.residue_optionElim] at this
      exact this
    · have : Desingularization.LogRegularModels.IsUnitIn S ((aeval (fun o => Option.elim o (⟨i f, hiS f hf⟩ : S) wS) (pderiv none q) : S) : K') := by
        rw [← hev]; exact (isUnitIn_map_iff i R₀ S ν hH1 hq1.1).2 hq1
      rw [ExistsHomogeneousLogCoord.isUnitIn_coe_iff_residue_ne_zero, ExistsHomogeneousLogCoord.residue_aeval, ExistsHomogeneousLogCoord.residue_optionElim] at this
      exact this
  have h2 : residue S ⟨ν, hν.1⟩ ∈ SC := by
    have : (⟨ν, hν.1⟩ : S) = w 0 := Subtype.ext (by rw [hw]; rfl)
    rw [this]; exact hL _ (IntermediateField.subset_adjoin _ _ ⟨0, rfl⟩)
  have hTA : Algebra.adjoin k (i '' (R₀ : Set K) ∪ {ν}) ≤ S :=
    Algebra.adjoin_le (by rintro _ (⟨a, ha, rfl⟩ | rfl); exacts [hiS a ha, hν.1])
  have h3 : ∀ y (hy : y ∈ Algebra.adjoin k (i '' (R₀ : Set K) ∪ {ν})), residue S ⟨y, hTA hy⟩ ∈ SC := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨a, ha, rfl⟩ | rfl
      · exact h1 a ha
      · exact h2
    | algebraMap c =>
      have : (⟨algebraMap k K' c, hTA (Subalgebra.algebraMap_mem _ c)⟩ : S) = algebraMap k S c := rfl
      rw [this, ← ExistsHomogeneousLogCoord.residueAlgHom_apply, AlgHom.commutes, IsScalarTower.algebraMap_apply k L (ResidueField S)]
      exact SC.algebraMap_mem _
    | add x y hx hy ihx ihy =>
      have : (⟨x + y, hTA (add_mem hx hy)⟩ : S) = ⟨x, hTA hx⟩ + ⟨y, hTA hy⟩ := rfl
      rw [this, map_add]; exact SC.add_mem ihx ihy
    | mul x y hx hy ihx ihy =>
      have : (⟨x * y, hTA (mul_mem hx hy)⟩ : S) = ⟨x, hTA hx⟩ * ⟨y, hTA hy⟩ := rfl
      rw [this, map_mul]; exact SC.mul_mem ihx ihy
  intro x
  obtain ⟨g, rfl⟩ := residue_surjective x
  obtain ⟨n, hn, e, he, heu, hfe⟩ := hH2 g g.2
  have he0 : residue S ⟨e, hTA he⟩ ≠ 0 := (ExistsHomogeneousLogCoord.isUnitIn_coe_iff_residue_ne_zero S ⟨e, hTA he⟩).1 heu
  have hz : residue S (g * ⟨e, hTA he⟩ - ⟨n, hTA hn⟩) = 0 :=
    (ExistsHomogeneousLogCoord.mem_nonUnits_coe_iff_residue_eq_zero S _).1 hfe
  rw [map_sub, map_mul, sub_eq_zero] at hz
  have : residue S g = residue S ⟨n, hTA hn⟩ / residue S ⟨e, hTA he⟩ := by
    rw [← hz, mul_div_cancel_right₀ _ he0]
  rw [← mem_separableClosure_iff, this]
  exact SC.div_mem (h3 n hn) (h3 e he)

end
end Desingularization.SemistableReduction.BallFamilies.ExistsLogCoordinatesWithResidueParameter
