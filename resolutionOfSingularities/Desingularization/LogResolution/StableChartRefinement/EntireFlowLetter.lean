import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.FormalFlow
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionIdentityPrinciple
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.LargeHahnField

theorem flowFamilyIsEntireLetter (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] :
    FlowFamilyIsEntireLetter k Ω := by
  intro κ _ _ _ hB L A N a z' j Φ hA hV hG hax hfix hz hnt
  obtain ⟨p, hp, hc, hk⟩ := Desingularization.LogResolution.LocalUniformizationCharts.exists_prime_charP_and_algebraMap_mem_bot k Ω
  obtain ⟨B, hBa, hBS⟩ := id hA
  have hκB : ∀ c ∈ κ, c ∈ B := hBa.ground_subset
  have hκL : ∀ c ∈ κ, c ∈ L := fun c hc => hBa.le_toSubalgebra (hκB c hc)
  have hκ1 : ∀ c ∈ κ, normValuation Ω c ≤ 1 := fun c hc => hBa.2.1 c (hκB c hc)
  have hκS : ∀ c ∈ κ, c ∈ A.Sg := fun c hc => by
    have hmem : c ∈ (A.Sg : Set Ω) := by
      rw [hBS]
      exact le_centerSubalgebra B (hκB c hc)
    exact hmem
  letI : Algebra κ L := (κ.subtype.codRestrict L.toSubring fun c => hκL c c.2 : κ →+* L).toAlgebra
  letI : Algebra κ (Desingularization.restrict (normValuation Ω) L).integer :=
    ((algebraMap κ L).codRestrict (Desingularization.restrict (normValuation Ω) L).integer fun c => hκ1 c c.2).toAlgebra
  obtain ⟨x, hxL, hx0, hx1⟩ := hV.2
  obtain ⟨act, h1, h2, h3, h4⟩ := Desingularization.LogResolution.FormalFlows.TranslationAutomorphism.exists_action_hasSum_of_isTranslationAutomorphism p hk (isCardinalSaturated_residueFieldCard hk hB) L hV.1.2
    ⟨⟨x, hxL⟩, fun h => hx0 (congrArg Subtype.val h), hx1⟩ κ (toFormalFlow A) hA (fun _ => rfl) N a z' j
    (toAutomorphismFamily Φ) hG hax hfix hz hnt
  have hF : IsFFiniteSubfield (groundComapSubfield κ L) := by
    have h0 : IsFFiniteSubfield κ := IsPresentedFunction.isFFiniteSubfield_of_expChar_frobenius_finite p hBa.1.2.1
    let e : groundComapSubfield κ L ≃+* κ :=
      { toFun := fun c => ⟨((c : L) : Ω), c.2⟩
        invFun := fun c => ⟨⟨c, hκL c c.2⟩, c.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl }
    exact IsPresentedFunction.RingEquivTransfer.of_ringEquiv e.symm h0
  have hle : (groundComapSubfield κ L).toSubring ≤ (Desingularization.restrict (normValuation Ω) L).integer := fun c hc => hκ1 _ hc
  refine ⟨⟨act, groundComapSubfield κ L, ⟨hF, hle⟩,
    fun P s hP hs => ⟨‖(z' : Ω)‖, hz, fun c hc => h2 P s hP hs c (hκS _ hc)⟩,
    fun f hf => ?_⟩, ⟨h3.1, h3.2.1, h3.2.2, rfl⟩, h4⟩
  obtain ⟨c, hc1, g, hg, hact⟩ := h1 f hf
  exact ⟨c, hc1, g, IsPresentedFunction.groundPolynomial_of_overField (κ := κ) (fun _ => rfl) hF hle (fun c => c.2) hg, hact⟩

end Desingularization.LogResolution.PushedBall
