import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.AffineResidue
open scoped NNReal
open MvPowerSeries Set

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ResidueSubfield
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p n n' j : ℕ} {η : K →ₐ[k] P}

noncomputable def coordinateReduction {T : ReductionSetting p η n n' j} (F : OrthogonalFrame T) : Fin F.M → IsLocalRing.ResidueField (stalk P) :=
  fun a => restriction (⟨F.x a, mem_integers.2 (F.x_le a)⟩ : stalk P)

lemma residue_integers (T : ReductionSetting p η n n' j) (F : OrthogonalFrame T) (r : stalk P)
    (hr : (r : P) ∈ Subring.closure ((T.K' : Set P) ∪ Set.range fun l => η (F.h l))) :
    restriction r ∈ IntermediateField.adjoin (restrictedSubring T.K') (range (coordinateReduction F)) := by
  have hAA : (r : P) ∈ T.ambientAlgebra := subset_closure (Subring.closure_mono
    (union_subset_union_right _ (by rintro _ ⟨l, rfl⟩; exact ⟨F.h l, rfl⟩)) hr)
  obtain ⟨c, hcR, hcK, hev⟩ := F.aff _ hAA
  exact residue_affine T.K' F.x F.x_le r c hcR (fun I => ⟨(hcK I).1, (hcK I).2.trans (norm_le_one r)⟩) hev

lemma residue_eta (T : ReductionSetting p η n n' j) (F : OrthogonalFrame T) (a : K) (e : P) (he : e ∈ T.K')
    (h1 : ‖e * η a‖ ≤ 1) :
    restriction (⟨e * η a, mem_integers.2 h1⟩ : stalk P) ∈ IntermediateField.adjoin (restrictedSubring T.K') (range (coordinateReduction F)) := by
  obtain ⟨b, hb0, hbR, habR⟩ := F.gen a
  have hηb : η b ≠ 0 := (map_ne_zero η).2 hb0
  obtain ⟨d, hdP, hd⟩ := T.P₀_onto (‖η b‖⁻¹) (inv_nonneg.2 (norm_nonneg _))
  have hdK : d ∈ T.K' := T.le₁ hdP
  set R := Subring.closure ((T.K' : Set P) ∪ Set.range fun l => η (F.h l))
  have hK'R : ∀ z ∈ T.K', z ∈ R := fun z hz => Subring.subset_closure (Or.inl hz)
  have hu1 : ‖d * η b‖ = 1 := by
    rw [norm_mul, hd, inv_mul_cancel₀ (norm_ne_zero_iff.2 hηb)]
  have huR : d * η b ∈ R := R.mul_mem (hK'R _ hdK) hbR
  have hw : e * d * η (a * b) = (e * η a) * (d * η b) := by rw [map_mul]; ring
  have hwR : e * d * η (a * b) ∈ R := R.mul_mem (hK'R _ (T.K'.mul_mem he hdK)) habR
  have hw1 : ‖e * d * η (a * b)‖ ≤ 1 := by
    rw [hw, norm_mul, hu1, mul_one]
    exact h1
  let uo : stalk P := ⟨d * η b, mem_integers.2 hu1.le⟩
  let wo : stalk P := ⟨e * d * η (a * b), mem_integers.2 hw1⟩
  let eo : stalk P := ⟨e * η a, mem_integers.2 h1⟩
  have hweq : wo = eo * uo := Subtype.ext hw
  have hu0 : restriction uo ≠ 0 := (residue_ne_zero_iff uo).2 hu1
  have key : restriction eo = restriction wo / restriction uo := by
    rw [hweq, show restriction (eo * uo) = restriction eo * restriction uo from map_mul (IsLocalRing.residue (stalk P)) eo uo,
      mul_div_cancel_right₀ _ hu0]
  change restriction eo ∈ _
  rw [key]
  exact div_mem (residue_integers T F wo hwR) (residue_integers T F uo huR)

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ResidueSubfield
