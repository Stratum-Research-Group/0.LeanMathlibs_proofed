import Desingularization.SemistableReduction.InitialFrames.ResidueEvaluation
open scoped NNReal
open MvPowerSeries Set

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.ResidueSubfields
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p n n' j : ℕ} {η : K →ₐ[k] P}

noncomputable def frameResidues {T : TangentSetting p η n n' j} (F : OrthonormalFlagFrame T) : Fin F.M → IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) :=
  fun a => residue (⟨F.x a, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 (F.x_le a)⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)

lemma residue_mem_adjoin_of_mem_closure (T : TangentSetting p η n n' j) (F : OrthonormalFlagFrame T) (r : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)
    (hr : (r : P) ∈ Subring.closure ((T.K' : Set P) ∪ Set.range fun l => η (F.h l))) :
    residue r ∈ IntermediateField.adjoin (residueSubfield T.K') (range (frameResidues F)) := by
  have hsub : ((T.K' : Set P) ∪ Set.range fun l => η (F.h l)) ⊆
      ((T.K' : Set P) ∪ Set.range fun l => η (F.h l)) := le_rfl
  have hAA : (r : P) ∈ T.adjoinClosure := subset_closure (Subring.closure_mono
    (union_subset_union_right _ (by rintro _ ⟨l, rfl⟩; exact ⟨F.h l, rfl⟩)) hr)
  obtain ⟨c, hcR, hcK, hev⟩ := F.aff _ hAA
  exact residue_evalAt_mem_adjoin T.K' F.x F.x_le r c hcR
    (fun I => ⟨(hcK I).1, (hcK I).2.trans (norm_coe_le_one r)⟩) hev

lemma residue_mul_apply_mem_adjoin (T : TangentSetting p η n n' j) (F : OrthonormalFlagFrame T) (a : K) (e : P) (he : e ∈ T.K')
    (h1 : ‖e * η a‖ ≤ 1) :
    residue (⟨e * η a, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 h1⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) ∈ IntermediateField.adjoin (residueSubfield T.K') (range (frameResidues F)) := by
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
  have hw1 : ‖e * d * η (a * b)‖ ≤ 1 := by rw [hw, norm_mul, hu1, mul_one]; exact h1
  let uo : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P := ⟨d * η b, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 hu1.le⟩
  let wo : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P := ⟨e * d * η (a * b), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 hw1⟩
  let eo : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P := ⟨e * η a, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 h1⟩
  have hweq : wo = eo * uo := Subtype.ext hw
  have hu0 : residue uo ≠ 0 := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one uo).2 hu1
  have key : residue eo = residue wo / residue uo := by
    rw [hweq, show residue (eo * uo) = residue eo * residue uo from map_mul (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) eo uo,
      mul_div_cancel_right₀ _ hu0]
  change residue eo ∈ _
  rw [key]
  exact div_mem (residue_mem_adjoin_of_mem_closure T F wo hwR) (residue_mem_adjoin_of_mem_closure T F uo huR)

end Desingularization.SemistableReduction.AffinoidFrames.ResidueSubfields
