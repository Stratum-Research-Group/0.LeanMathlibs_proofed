import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.SpecializationHom
universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

theorem pullback_amalgamation {p : ℕ} (hPB : AdditiveNormalForm.PullbackProperties.{u} p) : AmalgamationPullback.{u} p := by
  intro E' E N _ _ _ _ _ _ σ f d j b u hσ hf hN hImm hb hspan horth hu
  obtain ⟨S, _, _, _, _, f₁, f₂, hf₁, hf₂, hcomp⟩ :=
    AdditiveCurves.exists_amalgamation.{u} E' N E f σ (fun x => ⟨hf x, hσ x⟩)
  have hc : ∀ x, f₁ (f x) = f₂ (σ x) := fun x => RingHom.congr_fun hcomp x
  have D : PullbackAmalgamation.GluingData σ f f₁ f₂ b := ⟨hc, hf, hf₁, hf₂, hImm, hb, horth⟩
  let Hs := PullbackAmalgamation.graphMap hc hspan
  have h1 : ∀ x, f₁ x ∈ Hs := fun x => by
    have hx := PullbackAmalgamation.specialization_smul (f₁ := f₁) (f₂ := f₂) (b := b) x
      (PullbackAmalgamation.specialization_one hc hspan)
    rwa [mul_one] at hx
  let f' : E →+* Hs := f₂.codRestrict Hs (fun x => PullbackAmalgamation.specialization_embedding hc hspan x)
  let σ' : N →+* Hs := f₁.codRestrict Hs h1
  have hf' : HullDynamics.iso f' := fun x => hf₂ x
  have hσ' : HullDynamics.iso σ' := fun x => hf₁ x
  have hsph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete Hs := PullbackAmalgamation.specialization_hom D hN Hs (fun _ => Iff.rfl)
  have hsum : ∀ c : Fin d → N,
      ((∑ i, σ' (c i) * f' (b i) : Hs) : S) = ∑ i, f₁ (c i) * f₂ (b i) := by
    intro c
    rw [AddSubmonoidClass.coe_finsetSum]
    rfl
  have : CharP E p := charP_of_injective_ringHom σ.injective p
  refine ⟨Hs, inferInstance, inferInstance, f', σ', hf', hσ',
    RingHom.ext fun x => Subtype.ext (hc x).symm, hsph, ?_, ?_, ?_⟩
  · refine hPB.2.2.2 E Hs f' (Fin j) u hf' hu hsph ?_
    intro x hx
    obtain ⟨c, hcx⟩ := x.2
    have hx' : (∑ i, f₁ (c i) * f₂ (b i)) ≠ 0 := by
      rw [← hcx]
      exact fun h => hx (Subtype.ext h)
    obtain ⟨e, he⟩ := PullbackAmalgamation.isClosedImmersion D c hx'
    refine ⟨e, ?_⟩
    show ‖(x : S) - f₂ e‖ < ‖(x : S)‖
    rw [hcx]
    exact he
  · intro x
    obtain ⟨c, hcx⟩ := x.2
    exact ⟨c, Subtype.ext (by rw [hsum]; exact hcx)⟩
  · intro c i
    show ‖c i‖ ≤ ‖((∑ i', σ' (c i') * f' (b i') : Hs) : S)‖
    rw [hsum]
    exact PullbackAmalgamation.norm_coord_le D c i

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
