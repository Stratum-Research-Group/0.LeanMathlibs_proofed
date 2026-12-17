import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.BoundedDerivations
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.CoefficientFields

theorem isSeparable_sup_adjoin_of_dense {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} (hDE : ImmediateExtensions.DerivationExtendsToSeparable k Ω w) (hHenselizationImmediate : ImmediateExtensions.HenselizationIsImmediateIdempotent k Ω w)
    (L l : IntermediateField k Ω) (hL : Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict w L)) (hT : HasBoundedDerivations k (Desingularization.restrict w L))
    (hl : Algebra.EssFiniteType k l) (hsub : (l : Set Ω) ⊆ Desingularization.henselization w L) {W : Ω} (hW : W ∈ L)
    (hd : ∀ x ∈ L, ∀ ε : ℝ≥0, 0 < ε → ∃ f ∈ l ⊔ k⟮W⟯, w (x - f) < ε) :
    ∀ x ∈ L, IsSeparable (l ⊔ k⟮W⟯ : IntermediateField k Ω) x := by
  classical
  intro x hx
  have hEssFiniteType : Algebra.EssFiniteType k L := hL.1
  obtain ⟨S, hSl, hlS⟩ := exists_finset_generating l
  obtain ⟨⟨E, hE⟩, hLhens, -, -⟩ := hHenselizationImmediate L
  have hSint : ∀ s ∈ (S : Set Ω), IsIntegral L s := fun s hs => (hsub (hSl hs)).1.isIntegral
  let ML : IntermediateField L Ω := IntermediateField.adjoin L (S : Set Ω)
  have hfd : FiniteDimensional L ML := IntermediateField.finiteDimensional_adjoin hSint
  let M : IntermediateField k Ω := ML.restrictScalars k
  have hMLM : ∀ a, a ∈ ML ↔ a ∈ M := fun a => Iff.rfl
  have hLM : L ≤ M := fun a ha => ML.algebraMap_mem ⟨a, ha⟩
  have hlM : l ≤ M := hlS M (fun s hs => IntermediateField.subset_adjoin L _ hs)
  have hF0M : l ⊔ k⟮W⟯ ≤ M := sup_le hlM (adjoin_simple_le_iff.mpr (hLM hW))
  have hLE : L ≤ E := fun a ha => by
    rw [← SetLike.mem_coe, hE]; exact hLhens ha
  have hMh : (M : Set Ω) ⊆ Desingularization.henselization w L := by
    have : ML ≤ IntermediateField.extendScalars hLE := by
      rw [IntermediateField.adjoin_le_iff]
      intro s hs
      have : s ∈ E := hlS E (fun t ht => by
        rw [hE]; exact hsub (hSl ht)) (hSl hs)
      exact this
    intro a ha
    have : a ∈ E := this ha
    rw [← SetLike.mem_coe, hE] at this
    exact this
  have hMsep : ∀ a ∈ M, IsSeparable L a := fun a ha => (hMh ha).1
  set F0 : IntermediateField k Ω := l ⊔ k⟮W⟯ with hF0
  let M' : IntermediateField F0 Ω := IntermediateField.extendScalars hF0M
  have hD : ∀ D : Derivation F0 M' M', D = 0 := by
    intro D
    let Dk : Derivation k M Ω :=
      { toFun := fun a => ((D ⟨a.1, a.2⟩ : M') : Ω)
        map_add' := fun a b => by
          change ((D ((⟨a.1, a.2⟩ : M') + ⟨b.1, b.2⟩) : M') : Ω) = _
          rw [map_add]; rfl
        map_smul' := fun c a => by
          change ((D (c • (⟨a.1, a.2⟩ : M')) : M') : Ω) = _
          rw [D.map_smul_of_tower]; rfl
        map_one_eq_zero' := by
          change ((D 1 : M') : Ω) = 0
          rw [D.map_one_eq_zero]; rfl
        leibniz' := fun a b => by
          change ((D ((⟨a.1, a.2⟩ : M') * ⟨b.1, b.2⟩) : M') : Ω) = _
          rw [Derivation.leibniz]; rfl }
    have hDM : ∀ a : M, Dk a ∈ M := fun a => (D ⟨a.1, a.2⟩).2
    have hD0 : ∀ f : M, (f : Ω) ∈ F0 → Dk f = 0 := by
      intro f hf
      have e : (⟨f.1, f.2⟩ : M') = algebraMap F0 M' ⟨f.1, hf⟩ := rfl
      change ((D ⟨f.1, f.2⟩ : M') : Ω) = 0
      rw [e, D.map_algebraMap]; rfl
    have h0 := derivation_eq_zero_of_dense w hDE L M hLM ML hMLM hT hMsep hMh F0 hF0M hd Dk hDM hD0
    ext y
    have := congrArg (fun D' : Derivation k M Ω => D' ⟨y.1, y.2⟩) h0
    rw [Derivation.zero_apply] at this ⊢
    exact this
  have : Algebra.EssFiniteType k ML := Algebra.EssFiniteType.comp k L ML
  let e : ML ≃ₐ[k] M' :=
    { toFun := fun a => ⟨a.1, a.2⟩, invFun := fun a => ⟨a.1, a.2⟩, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl,
      commutes' := fun _ => rfl }
  have : Algebra.EssFiniteType k M' := (Algebra.EssFiniteType.iff_of_algEquiv e).mp inferInstance
  have : Algebra.EssFiniteType F0 M' := Algebra.EssFiniteType.of_comp k F0 M'
  have hsep : Algebra.IsSeparable F0 M' := isSeparable_of_derivation_eq_zero hD
  have h1 := Algebra.IsSeparable.isSeparable F0 (⟨x, hLM hx⟩ : M')
  have h2 := minpoly.algebraMap_eq (A := F0) (algebraMap M' Ω).injective (⟨x, hLM hx⟩ : M')
  have h3 : minpoly F0 x = minpoly F0 (⟨x, hLM hx⟩ : M') := h2
  show (minpoly F0 x).Separable
  rw [h3]
  exact h1

end Desingularization.SemistableReduction.AlgClosedValuedFields.CoefficientFields
