import Desingularization.SemistableReduction.TaylorPolydiscs.CoefficientReduction
open scoped NNReal
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.ReducedAutomorphismAction

section
variable {k P : Type u} [Field k] [NormedField P] [IsUltrametricDist P] [Algebra k P]

lemma norm_apply_of_normPreserving {g : P ≃ₐ[k] P} (hG : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g) (a : P) : ‖g a‖ = ‖a‖ := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have h1 := hG a ha
  apply le_antisymm
  · calc ‖g a‖ = ‖(g a - a) + a‖ := by rw [sub_add_cancel]
      _ ≤ max ‖g a - a‖ ‖a‖ := IsUltrametricDist.norm_add_le_max _ _
      _ = ‖a‖ := max_eq_right h1.le
  · by_contra hlt; push Not at hlt
    have : ‖a‖ ≤ max ‖a - g a‖ ‖g a‖ := by
      calc ‖a‖ = ‖(a - g a) + g a‖ := by rw [sub_add_cancel]
        _ ≤ _ := IsUltrametricDist.norm_add_le_max _ _
    rw [norm_sub_rev] at this
    rcases le_max_iff.1 this with h | h <;> linarith

lemma normPreserving_one : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded (1 : P ≃ₐ[k] P) := fun a ha => by simpa using norm_pos_iff.2 ha

lemma normPreserving_mul {g₁ g₂ : P ≃ₐ[k] P} (h₁ : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g₁) (h₂ : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g₂) : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded (g₁ * g₂) := by
  intro a ha
  have hb : g₂ a ≠ 0 := by rwa [Ne, map_eq_zero_iff _ g₂.injective]
  have e1 := h₁ (g₂ a) hb
  rw [norm_apply_of_normPreserving h₂] at e1
  calc ‖(g₁ * g₂) a - a‖ = ‖(g₁ (g₂ a) - g₂ a) + (g₂ a - a)‖ := by
        rw [AlgEquiv.mul_apply]; ring_nf
    _ ≤ max ‖g₁ (g₂ a) - g₂ a‖ ‖g₂ a - a‖ := IsUltrametricDist.norm_add_le_max _ _
    _ < ‖a‖ := max_lt e1 (h₂ a ha)

lemma normPreserving_inv {g : P ≃ₐ[k] P} (hG : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g) : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g⁻¹ := by
  intro a ha
  have : g⁻¹ a - a = g⁻¹ (a - g a) := by
    rw [map_sub, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
  rw [this, AlgEquiv.aut_inv, ← norm_apply_of_normPreserving hG, AlgEquiv.apply_symm_apply, norm_sub_rev]
  exact hG a ha

lemma residue_apply_of_normPreserving {g : P ≃ₐ[k] P} (hG : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g) {c : P} (hc : ‖c‖ ≤ 1) :
    IsLocalRing.residue (normValuationSubring P) ⟨g c, mem_normValuationSubring_iff.2 (by rw [norm_apply_of_normPreserving hG]; exact hc)⟩ =
      IsLocalRing.residue (normValuationSubring P) ⟨c, mem_normValuationSubring_iff.2 hc⟩ := by
  rw [residue_eq_residue_iff_norm_sub_lt_one]
  show ‖g c - c‖ < 1
  rcases eq_or_ne c 0 with rfl | h0
  · simp
  · exact lt_of_lt_of_le (hG c h0) hc

end

section
variable {k L P : Type u} [Field k] [Field L] [Algebra k L] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {m : ℕ} (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P)

noncomputable def reductionSubalgebra : Subalgebra (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) where
  carrier := {a | ∃ x ∈ tensorSpan Ψ, CoeffsNormLeOne x ∧ reduction x = a}
  mul_mem' := by
    rintro _ _ ⟨x, hx, hxi, rfl⟩ ⟨y, hy, hyi, rfl⟩
    exact ⟨x * y, mul_mem_tensorSpan Ψ hx hy, coeffsNormLeOne_mul hxi hyi, reduction_mul hxi hyi⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, hxi, rfl⟩ ⟨y, hy, hyi, rfl⟩
    exact ⟨x + y, Submodule.add_mem _ hx hy, coeffsNormLeOne_add hxi hyi, reduction_add hxi hyi⟩
  algebraMap_mem' c := by
    obtain ⟨c0, rfl⟩ := IsLocalRing.residue_surjective c
    refine ⟨C (c0 : P), C_mem_tensorSpan Ψ _, coeffsNormLeOne_C (mem_normValuationSubring_iff.1 c0.2), ?_⟩
    rw [reduction_C (mem_normValuationSubring_iff.1 c0.2), MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply]

lemma reduction_mem_reductionSubalgebra {x : MvPowerSeries (Fin m) P} (hx : x ∈ tensorSpan Ψ) (hxi : CoeffsNormLeOne x) :
    reduction x ∈ reductionSubalgebra Ψ := ⟨x, hx, hxi, rfl⟩

variable {Ψ}

lemma coeffsNormLeOne_automorphismAction (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ h)) {g : P ≃ₐ[k] P} (hg : PreservesSupNorm Ψ g)
    {x : MvPowerSeries (Fin m) P} (hx : x ∈ tensorSpan Ψ) (hxi : CoeffsNormLeOne x) : CoeffsNormLeOne (automorphismAction Ψ g x) := by
  rw [coeffsNormLeOne_iff_supNorm_le_one (isBdd_of_mem_tensorSpan Ψ hb (automorphismAction_mem_tensorSpan x)), supNorm_automorphismAction hb hg hx]
  exact (coeffsNormLeOne_iff_supNorm_le_one (isBdd_of_coeffsNormLeOne hxi)).1 hxi

lemma supNorm_lt_one_of_forall_norm_coeff_lt_one (hAtt : SupNormAttained Ψ) {x : MvPowerSeries (Fin m) P} (hx : x ∈ tensorSpan Ψ)
    (h : ∀ I, ‖coeff I x‖ < 1) : Desingularization.NonarchimedeanAnalysis.supNorm x < 1 := by
  obtain ⟨I, hI⟩ := hAtt x hx; rw [← hI]; exact h I

lemma reduction_automorphismAction_eq_of_reduction_eq (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ h)) (hAtt : SupNormAttained Ψ) {g : P ≃ₐ[k] P} (hg : PreservesSupNorm Ψ g)
    {x y : MvPowerSeries (Fin m) P} (hx : x ∈ tensorSpan Ψ) (hxi : CoeffsNormLeOne x) (hy : y ∈ tensorSpan Ψ) (hyi : CoeffsNormLeOne y)
    (h : reduction x = reduction y) : reduction (automorphismAction Ψ g x) = reduction (automorphismAction Ψ g y) := by
  have hxy : x - y ∈ tensorSpan Ψ := Submodule.sub_mem _ hx hy
  have h1 := supNorm_lt_one_of_forall_norm_coeff_lt_one hAtt hxy ((reduction_eq_reduction_iff hxi hyi).1 h)
  rw [← supNorm_automorphismAction hb hg hxy, automorphismAction_sub hb hg hx hy] at h1
  rw [reduction_eq_reduction_iff (coeffsNormLeOne_automorphismAction hb hg hx hxi) (coeffsNormLeOne_automorphismAction hb hg hy hyi)]
  intro I
  exact lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (isBdd_of_mem_tensorSpan Ψ hb (automorphismAction_mem_tensorSpan x))
    (isBdd_of_mem_tensorSpan Ψ hb (automorphismAction_mem_tensorSpan y))) I) h1

open Classical in
noncomputable def reducedAction (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P) (g : P ≃ₐ[k] P)
    (a : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P) :=
  if h : ∃ x, x ∈ tensorSpan Ψ ∧ CoeffsNormLeOne x ∧ reduction x = a then reduction (automorphismAction Ψ g (Classical.choose h)) else 0

lemma reducedAction_reduction (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ h)) (hAtt : SupNormAttained Ψ) {g : P ≃ₐ[k] P} (hg : PreservesSupNorm Ψ g)
    {x : MvPowerSeries (Fin m) P} (hx : x ∈ tensorSpan Ψ) (hxi : CoeffsNormLeOne x) :
    reducedAction Ψ g (reduction x) = reduction (automorphismAction Ψ g x) := by
  have h : ∃ x', x' ∈ tensorSpan Ψ ∧ CoeffsNormLeOne x' ∧ reduction x' = reduction x := ⟨x, hx, hxi, rfl⟩
  rw [reducedAction, dif_pos h]
  obtain ⟨h1, h2, h3⟩ := Classical.choose_spec h
  exact reduction_automorphismAction_eq_of_reduction_eq hb hAtt hg h1 h2 hx hxi h3

lemma reducedAction_mem_reductionSubalgebra (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ h)) (hAtt : SupNormAttained Ψ) {g : P ≃ₐ[k] P} (hg : PreservesSupNorm Ψ g)
    {a : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)} (ha : a ∈ reductionSubalgebra Ψ) : reducedAction Ψ g a ∈ reductionSubalgebra Ψ := by
  obtain ⟨x, hx, hxi, rfl⟩ := ha
  rw [reducedAction_reduction hb hAtt hg hx hxi]
  exact reduction_mem_reductionSubalgebra Ψ (automorphismAction_mem_tensorSpan x) (coeffsNormLeOne_automorphismAction hb hg hx hxi)

lemma reducedAction_reducedAction (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ h)) (hAtt : SupNormAttained Ψ) {g₁ g₂ : P ≃ₐ[k] P} (h₁ : PreservesSupNorm Ψ g₁)
    (h₂ : PreservesSupNorm Ψ g₂) {a : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)} (ha : a ∈ reductionSubalgebra Ψ) :
    reducedAction Ψ g₁ (reducedAction Ψ g₂ a) = reducedAction Ψ (g₁ * g₂) a := by
  obtain ⟨x, hx, hxi, rfl⟩ := ha
  rw [reducedAction_reduction hb hAtt h₂ hx hxi, reducedAction_reduction hb hAtt h₁ (automorphismAction_mem_tensorSpan x) (coeffsNormLeOne_automorphismAction hb h₂ hx hxi),
    reducedAction_reduction hb hAtt (preservesSupNorm_mul h₁ h₂) hx hxi, automorphismAction_automorphismAction hb h₁ h₂ hx]

lemma reducedAction_one (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ h)) (hAtt : SupNormAttained Ψ) {a : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)}
    (ha : a ∈ reductionSubalgebra Ψ) : reducedAction Ψ 1 a = a := by
  obtain ⟨x, hx, hxi, rfl⟩ := ha
  rw [reducedAction_reduction hb hAtt preservesSupNorm_one hx hxi, automorphismAction_one hb hx]

variable (Ψ) in
def supNormPreservingSubgroup : Subgroup (P ≃ₐ[k] P) where
  carrier := {g | TrivialOnGraded g ∧ PreservesSupNorm Ψ g}
  mul_mem' := fun ha hb => ⟨normPreserving_mul ha.1 hb.1, preservesSupNorm_mul ha.2 hb.2⟩
  one_mem' := ⟨normPreserving_one, preservesSupNorm_one⟩
  inv_mem' := fun ha => ⟨normPreserving_inv ha.1, preservesSupNorm_inv ha.2⟩

noncomputable def reducedActionAlgHom (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ h)) (hAtt : SupNormAttained Ψ) (g : supNormPreservingSubgroup Ψ) :
    reductionSubalgebra Ψ →ₐ[Desingularization.NonarchimedeanAnalysis.NormResidueField P] reductionSubalgebra Ψ where
  toFun a := ⟨reducedAction Ψ g a, reducedAction_mem_reductionSubalgebra hb hAtt g.2.2 a.2⟩
  map_one' := by
    apply Subtype.ext
    show reducedAction Ψ g 1 = 1
    have h1 : (1 : MvPowerSeries (Fin m) P) = C 1 := by rw [map_one]
    rw [← reduction_one, reducedAction_reduction hb hAtt g.2.2 (h1 ▸ C_mem_tensorSpan Ψ 1) (h1 ▸ coeffsNormLeOne_C (by simp)), h1,
      automorphismAction_C hb g.2.2, map_one, map_one, reduction_one]
  map_mul' a b := by
    apply Subtype.ext
    obtain ⟨x, hx, hxi, hxa⟩ := a.2
    obtain ⟨y, hy, hyi, hyb⟩ := b.2
    show reducedAction Ψ g ((a : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) * b) = reducedAction Ψ g a * reducedAction Ψ g b
    rw [← hxa, ← hyb, ← reduction_mul hxi hyi, reducedAction_reduction hb hAtt g.2.2 (mul_mem_tensorSpan Ψ hx hy)
      (coeffsNormLeOne_mul hxi hyi), reducedAction_reduction hb hAtt g.2.2 hx hxi, reducedAction_reduction hb hAtt g.2.2 hy hyi,
      automorphismAction_mul hb g.2.2 hx hy, reduction_mul (coeffsNormLeOne_automorphismAction hb g.2.2 hx hxi) (coeffsNormLeOne_automorphismAction hb g.2.2 hy hyi)]
  map_zero' := by
    apply Subtype.ext
    show reducedAction Ψ g 0 = 0
    have h0 : (0 : MvPowerSeries (Fin m) P) ∈ tensorSpan Ψ := Submodule.zero_mem _
    have h0i : CoeffsNormLeOne (0 : MvPowerSeries (Fin m) P) := fun I => by simp
    rw [← reduction_zero, reducedAction_reduction hb hAtt g.2.2 h0 h0i]
    have : automorphismAction Ψ (g : P ≃ₐ[k] P) 0 = 0 := by
      have := automorphismAction_smul hb g.2.2 0 h0; simpa using this
    rw [this]
  map_add' a b := by
    apply Subtype.ext
    obtain ⟨x, hx, hxi, hxa⟩ := a.2
    obtain ⟨y, hy, hyi, hyb⟩ := b.2
    show reducedAction Ψ g ((a : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) + b) = reducedAction Ψ g a + reducedAction Ψ g b
    rw [← hxa, ← hyb, ← reduction_add hxi hyi, reducedAction_reduction hb hAtt g.2.2 (Submodule.add_mem _ hx hy)
      (coeffsNormLeOne_add hxi hyi), reducedAction_reduction hb hAtt g.2.2 hx hxi, reducedAction_reduction hb hAtt g.2.2 hy hyi,
      automorphismAction_add hb g.2.2 hx hy, reduction_add (coeffsNormLeOne_automorphismAction hb g.2.2 hx hxi) (coeffsNormLeOne_automorphismAction hb g.2.2 hy hyi)]
  commutes' c := by
    apply Subtype.ext
    obtain ⟨c0, rfl⟩ := IsLocalRing.residue_surjective c
    have hc : ‖(c0 : P)‖ ≤ 1 := mem_normValuationSubring_iff.1 c0.2
    have e : (algebraMap (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (reductionSubalgebra Ψ) (IsLocalRing.residue (normValuationSubring P) c0) :
        MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) = reduction (C (c0 : P)) := by
      rw [reduction_C hc]; rfl
    show reducedAction Ψ g (algebraMap (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (reductionSubalgebra Ψ) (IsLocalRing.residue (normValuationSubring P) c0)) = _
    rw [e, reducedAction_reduction hb hAtt g.2.2 (C_mem_tensorSpan Ψ _) (coeffsNormLeOne_C hc), automorphismAction_C hb g.2.2,
      reduction_C (by rw [norm_apply_of_normPreserving g.2.1]; exact hc), reduction_C hc, residue_apply_of_normPreserving g.2.1 hc]

lemma reducedActionAlgHom_apply (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ h)) (hAtt : SupNormAttained Ψ) (g : supNormPreservingSubgroup Ψ) (a : reductionSubalgebra Ψ) :
    ((reducedActionAlgHom hb hAtt g a : reductionSubalgebra Ψ) : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) = reducedAction Ψ g a := rfl

noncomputable def reducedActionHom (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ h)) (hAtt : SupNormAttained Ψ) :
    supNormPreservingSubgroup Ψ →* (reductionSubalgebra Ψ ≃ₐ[Desingularization.NonarchimedeanAnalysis.NormResidueField P] reductionSubalgebra Ψ) where
  toFun g := AlgEquiv.ofAlgHom (reducedActionAlgHom hb hAtt g) (reducedActionAlgHom hb hAtt g⁻¹)
    (AlgHom.ext fun a => Subtype.ext (by
      show reducedAction Ψ g (reducedAction Ψ (g⁻¹ : supNormPreservingSubgroup Ψ) a) = a
      rw [reducedAction_reducedAction hb hAtt g.2.2 (g⁻¹ : supNormPreservingSubgroup Ψ).2.2 a.2]
      have : ((g : P ≃ₐ[k] P) * ((g⁻¹ : supNormPreservingSubgroup Ψ) : P ≃ₐ[k] P)) = 1 := by
        rw [Subgroup.coe_inv, mul_inv_cancel]
      rw [this, reducedAction_one hb hAtt a.2]))
    (AlgHom.ext fun a => Subtype.ext (by
      show reducedAction Ψ (g⁻¹ : supNormPreservingSubgroup Ψ) (reducedAction Ψ g a) = a
      rw [reducedAction_reducedAction hb hAtt (g⁻¹ : supNormPreservingSubgroup Ψ).2.2 g.2.2 a.2]
      have : (((g⁻¹ : supNormPreservingSubgroup Ψ) : P ≃ₐ[k] P) * (g : P ≃ₐ[k] P)) = 1 := by
        rw [Subgroup.coe_inv, inv_mul_cancel]
      rw [this, reducedAction_one hb hAtt a.2]))
  map_one' := AlgEquiv.ext fun a => Subtype.ext (reducedAction_one hb hAtt a.2)
  map_mul' g₁ g₂ := AlgEquiv.ext fun a => Subtype.ext (by
    show reducedAction Ψ (g₁ * g₂ : supNormPreservingSubgroup Ψ) a = reducedAction Ψ g₁ (reducedAction Ψ g₂ a)
    rw [reducedAction_reducedAction hb hAtt g₁.2.2 g₂.2.2 a.2]; rfl)

lemma reducedActionHom_apply (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ h)) (hAtt : SupNormAttained Ψ) (g : supNormPreservingSubgroup Ψ) (a : reductionSubalgebra Ψ) :
    ((reducedActionHom hb hAtt g a : reductionSubalgebra Ψ) : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) = reducedAction Ψ g a := rfl

end

end Desingularization.SemistableReduction.UniversalPolydiscs.ReducedAutomorphismAction
