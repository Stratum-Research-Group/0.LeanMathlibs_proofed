import Desingularization.LogResolution.OrthonormalFrames.SpanSetSphericalCompleteness
universe u
namespace Desingularization.LogResolution.DeckTransformations

theorem amalgamationOrthonormalBasis_of_orthonormalPBasis {p : ℕ} (hPB : AdditivePolynomials.OrthonormalPBasisStability.{u} p) : AmalgamationOrthonormalBasis.{u} p := by
  intro E' E N _ _ _ _ _ _ σ f d j b u hσ hf hN hImm hb hspan horth hu
  obtain ⟨S, _, _, _, _, f₁, f₂, hf₁, hf₂, hcomp⟩ :=
    AlgClosedValuedFields.amalgamationProperty.{u} E' N E f σ (fun x => ⟨hf x, hσ x⟩)
  have hc : ∀ x, f₁ (f x) = f₂ (σ x) := fun x => RingHom.congr_fun hcomp x
  have D : AmalgamationSpan.AmalgamData σ f f₁ f₂ b := ⟨hc, hf, hf₁, hf₂, hImm, hb, horth⟩
  let Hs := AmalgamationSpan.spanSubfield hc hspan
  have h1 : ∀ x, f₁ x ∈ Hs := fun x => by
    have := AmalgamationSpan.map_mul_mem_spanSet (f₁ := f₁) (f₂ := f₂) (b := b) x (AmalgamationSpan.one_mem_spanSet hc hspan)
    rwa [mul_one] at this
  let f' : E →+* Hs := f₂.codRestrict Hs (fun x => AmalgamationSpan.map_mem_spanSet hc hspan x)
  let σ' : N →+* Hs := f₁.codRestrict Hs h1
  have hf' : FiberSystems.IsIsometric f' := fun x => hf₂ x
  have hσ' : FiberSystems.IsIsometric σ' := fun x => hf₁ x
  have hsph : Desingularization.AbsorbingWords.SphericallyComplete Hs := AmalgamationSpan.sphericallyComplete_of_mem_iff_mem_spanSet D hN Hs (fun _ => Iff.rfl)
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
      rw [← hcx]; exact fun h => hx (Subtype.ext h)
    obtain ⟨e, he⟩ := AmalgamationSpan.exists_norm_sub_lt_norm_sum D c hx'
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
    exact AmalgamationSpan.norm_coord_le_norm_sum D c i

end Desingularization.LogResolution.DeckTransformations
