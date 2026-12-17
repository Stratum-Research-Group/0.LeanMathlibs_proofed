import Desingularization.LogResolution.IsometricExtensions.StableSubalgebra
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.ReductionSpanFiltration

section
variable {k L P : Type u} [Field k] [Field L] [Algebra k L] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {m : ℕ} {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P}

variable (Ψ) in
noncomputable def constantCoeffAlgHom : reducedSpanSubalgebra Ψ →ₐ[Desingularization.NonarchimedeanAnalysis.NormResidueField P] Desingularization.NonarchimedeanAnalysis.NormResidueField P where
  toFun a := MvPowerSeries.constantCoeff (a : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P))
  map_one' := by simp
  map_mul' a b := by simp
  map_zero' := by simp
  map_add' a b := by simp
  commutes' c := by
    show MvPowerSeries.constantCoeff (algebraMap (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) c) = c
    rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      MvPowerSeries.constantCoeff_C]

lemma constantCoeffAlgHom_apply (a : reducedSpanSubalgebra Ψ) :
    constantCoeffAlgHom Ψ a = MvPowerSeries.constantCoeff (a : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) := rfl

lemma eq_zero_of_forall_constantCoeffAlgHom_eq_zero (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ h)) (hAtt : SupNormAttained Ψ) {B : IntermediateField k L}
    {η : L →ₐ[k] P} (hc : ∀ h, constantCoeff (Ψ h) = η h) (hD : DenseOrbit B η Ψ) :
    ∀ f : reducedSpanSubalgebra Ψ, (∀ γ ∈ (reductionAutHom hb hAtt).range, constantCoeffAlgHom Ψ (γ f) = 0) → f = 0 := by
  intro f hf
  by_contra hne
  obtain ⟨x, hx, hxi, hxf⟩ := f.2
  have hred : reduction x ≠ 0 := by
    rw [hxf]; intro h0; exact hne (Subtype.ext h0)
  obtain ⟨I, hI⟩ := exists_norm_coeff_eq_one_of_reduction_ne_zero hxi hred
  have hsup : Desingularization.NonarchimedeanAnalysis.supNorm x = 1 := le_antisymm ((coeffNormLeOne_iff_supNorm_le_one (hasBoundedCoeffs_of_coeffNormLeOne hxi)).1 hxi)
    (hI ▸ Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_of_coeffNormLeOne hxi) I)
  obtain ⟨⟨r, c, hh⟩, rfl⟩ := exists_toSeries_eq Ψ hx
  obtain ⟨g, hg, hgn⟩ := hD r c hh
  let gH : supNormPreservingSubgroup Ψ := ⟨g, hg.1, hg.2.2⟩
  have h0 := hf (reductionAutHom hb hAtt gH⁻¹) ⟨gH⁻¹, rfl⟩
  have hgi : PreservesSupNorm Ψ g⁻¹ := preservesSupNorm_inv hg.2.2
  have e1 : ((reductionAutHom hb hAtt gH⁻¹ f : reducedSpanSubalgebra Ψ) : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) =
      reduction (spanAction Ψ g⁻¹ (FiniteSumRep.toSeries Ψ ⟨r, c, hh⟩)) := by
    rw [reductionAutHom_apply, ← hxf]; exact reductionAction_reduction hb hAtt hgi hx hxi
  rw [constantCoeffAlgHom_apply, e1, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    coeff_reduction (coeffNormLeOne_spanAction hb hgi hx hxi)] at h0
  revert h0
  rw [imp_false, ← ne_eq, residue_ne_zero_iff_norm_eq_one]
  show ‖coeff 0 (spanAction Ψ g⁻¹ (FiniteSumRep.toSeries Ψ ⟨r, c, hh⟩))‖ = 1
  rw [spanAction_toSeries hb hgi, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, FiniteSumRep.twistedValue, constantCoeff_sum_smul hc]
  have e2 : ∑ s, g⁻¹ (c s) * η (hh s) = g⁻¹ (∑ s, c s * g (η (hh s))) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
  rw [e2, norm_apply_of_trivialOnGraded (trivialOnGraded_inv hg.1), hgn]
  exact hsup

variable (Ψ) in
lemma exists_seq_mem_spanBelow (n : ℕ) (x : Fin n → MvPowerSeries (Fin m) P) (hx : ∀ i, x i ∈ spanRange Ψ) :
    ∃ (h : ℕ → L) (N : ℕ), ∀ i, x i ∈ spanBelow Ψ h N := by
  classical
  induction n with
  | zero => exact ⟨fun _ => 0, 0, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨h, N, hN⟩ := ih (fun i => x i.castSucc) (fun i => hx _)
    obtain ⟨⟨r, c, hh⟩, hrep⟩ := exists_toSeries_eq Ψ (hx (Fin.last n))
    let h' : ℕ → L := fun i => if i < N then h i else (if hs : i - N < r then hh ⟨i - N, hs⟩ else 0)
    have hle : spanBelow Ψ h N ≤ spanBelow Ψ h' (N + r) := by
      apply Submodule.span_mono
      rintro _ ⟨i, hi, rfl⟩
      refine ⟨i, lt_of_lt_of_le hi (Nat.le_add_right _ _), ?_⟩
      simp only [h', if_pos (show i < N from hi)]
    refine ⟨h', N + r, fun i => ?_⟩
    refine Fin.lastCases ?_ (fun j => hle (hN j)) i
    rw [← hrep]
    refine Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    have hs : (s : ℕ) < r := s.2
    refine ⟨N + s, by simp only [Set.mem_Iio]; omega, ?_⟩
    have h1 : ¬ (N + (s : ℕ) < N) := by omega
    have h2 : N + (s : ℕ) - N < r := by omega
    simp only [h', if_neg h1, dif_pos h2]
    congr 2; ext; simp

lemma mem_span_subalgebra_of_coe_mem_span {κ R : Type*} [Field κ] [CommRing R] [Algebra κ R] (A : Subalgebra κ R)
    (a0 : ℕ → R) (ha : ∀ s, a0 s ∈ A) (S : Set ℕ) (w : A)
    (hw : (w : R) ∈ Submodule.span κ (a0 '' S)) :
    w ∈ Submodule.span κ ((fun s => (⟨a0 s, ha s⟩ : A)) '' S) := by
  have hmap : (Submodule.span κ ((fun s => (⟨a0 s, ha s⟩ : A)) '' S)).map A.val.toLinearMap =
      Submodule.span κ (a0 '' S) := by
    rw [Submodule.map_span, Set.image_image]; rfl
  rw [← hmap] at hw
  obtain ⟨w', hw', he⟩ := hw
  have : w' = w := Subtype.ext he
  rwa [← this]

lemma exists_flag_reducedSpanSubalgebra (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ h)) (hAtt : SupNormAttained Ψ) (h : ℕ → L) :
    ∃ a : ℕ → reducedSpanSubalgebra Ψ, (∀ γ ∈ (reductionAutHom hb hAtt).range, ∀ s,
      γ (a s) - a s ∈ Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (a '' Set.Iio s)) ∧
      ∀ N (w : reducedSpanSubalgebra Ψ), (w : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) ∈ reductionSpanBelow Ψ h N →
        w ∈ Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (a '' Set.Iio N) := by
  obtain ⟨a0, hW, ha⟩ := exists_reductionSpanBelow_eq_span_image_Iio (Ψ := Ψ) h
  have haA : ∀ s, a0 s ∈ reducedSpanSubalgebra Ψ := fun s => mem_reducedSpanSubalgebra_of_mem_reductionSpanBelow Ψ h (s + 1) (ha s)
  refine ⟨fun s => ⟨a0 s, haA s⟩, ?_, fun N w hw => ?_⟩
  · rintro γ ⟨g, rfl⟩ s
    apply mem_span_subalgebra_of_coe_mem_span (reducedSpanSubalgebra Ψ) a0 haA
    show reductionAction Ψ g (a0 s) - a0 s ∈ _
    exact reductionAction_sub_self_mem_span_Iio hb hAtt g.2.1 g.2.2 h a0 hW ha s
  · apply mem_span_subalgebra_of_coe_mem_span (reducedSpanSubalgebra Ψ) a0 haA
    rw [← hW]; exact hw

end

end Desingularization.LogResolution.FiberSystems.ReductionSpanFiltration
