import Mathlib
import Foliation.EquivariantResolution.OrderReductionLiftStatement
import Foliation.EquivariantResolution.DerivationSheaf
import Foliation.EquivariantResolution.DerivationLiftLocalIso

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite

set_option linter.style.haveILetI false

namespace Foliation.EquivariantResolution

open Statement

section OSG

variable {ι : Type u} (F : ι → Scheme.{u})

theorem exists_sigmaι_base_eq (x : (∐ F : Scheme.{u})) : ∃ (α : ι) (y : F α), (Sigma.ι F α).base y = x := by
  obtain ⟨⟨α, y⟩, rfl⟩ := (sigmaMk F).surjective x
  exact ⟨α, y, (sigmaMk_mk F α y).symm⟩

theorem exists_mem_sigmaι_opensRange (x : (∐ F : Scheme.{u})) : ∃ α : ι, x ∈ (Sigma.ι F α).opensRange := by
  obtain ⟨α, y, rfl⟩ := exists_sigmaι_base_eq F x
  exact ⟨α, y, rfl⟩

theorem sections_eq_of_le_sigmaι_opensRange_of_ne (W : (∐ F : Scheme.{u}).Opens) {α β : ι} (hαβ : α ≠ β)
    (hα : W ≤ (Sigma.ι F α).opensRange) (hβ : W ≤ (Sigma.ι F β).opensRange) (s t : Γ(∐ F, W)) :
    s = t := by
  apply sections_ext_of_locally_eq
  intro x hx
  exfalso
  have h := (disjoint_opensRange_sigmaι F α β hαβ).le_bot (show x ∈ _ ⊓ _ from ⟨hα hx, hβ hx⟩)
  exact h

variable {k : Type u} [Field k] {q : (∐ F) ⟶ Spec (CommRingCat.of k)}
  (θα : ∀ α, SchemeDerivation k (F α) (Sigma.ι F α ≫ q))

theorem derOnOpensRange_sigmaι_eq (W : (∐ F).affineOpens) (α β : ι) (hα : W.1 ≤ (Sigma.ι F α).opensRange)
    (hβ : W.1 ≤ (Sigma.ι F β).opensRange) :
    derOnOpensRange (Sigma.ι F α) (θα α) W hα = derOnOpensRange (Sigma.ι F β) (θα β) W hβ := by
  by_cases h : α = β
  · subst h
    rfl
  · funext b
    exact sections_eq_of_le_sigmaι_opensRange_of_ne F W.1 h hα hβ _ _

noncomputable def sigmaGlueFun (W : (∐ F).affineOpens) (hW : ∃ α, W.1 ≤ (Sigma.ι F α).opensRange) :
    Γ(∐ F, W.1) → Γ(∐ F, W.1) :=
  derOnOpensRange (Sigma.ι F hW.choose) (θα hW.choose) W hW.choose_spec

theorem sigmaGlueFun_eq_derOnOpensRange (W : (∐ F).affineOpens) (hW : ∃ α, W.1 ≤ (Sigma.ι F α).opensRange) (α : ι)
    (hα : W.1 ≤ (Sigma.ι F α).opensRange) : sigmaGlueFun F θα W hW = derOnOpensRange (Sigma.ι F α) (θα α) W hα :=
  derOnOpensRange_sigmaι_eq F θα W _ _ _ _

theorem der_eq_derOnOpensRange_of_isLift_sigmaι {α : ι} (Θ : SchemeDerivation k (∐ F) q) (h : (θα α).IsLift (Sigma.ι F α) Θ)
    (W : (∐ F).affineOpens) (hW : W.1 ≤ (Sigma.ι F α).opensRange) :
    Θ.der W = derOnOpensRange (Sigma.ι F α) (θα α) W hW :=
  eq_derOnOpensRange _ _ W hW _ fun b => (h W (preimageAffineOpen _ W hW) le_rfl b).symm

end OSG

theorem sigmaDerivationsGlue : SigmaDerivationsGlue.{u} := by
  intro k _ ι F q θα
  have hB : ∀ (V : (∐ F).affineOpens) (x : (∐ F : Scheme.{u})), x ∈ V.1 →
      ∃ W : (∐ F).affineOpens, (∃ α, W.1 ≤ (Sigma.ι F α).opensRange) ∧ x ∈ W.1 ∧ W.1 ≤ V.1 := by
    intro V x hx
    obtain ⟨α, hα⟩ := exists_mem_sigmaι_opensRange F x
    obtain ⟨W, hxW, hW⟩ := exists_affineOpen_mem_le (show x ∈ V.1 ⊓ (Sigma.ι F α).opensRange from ⟨hx, hα⟩)
    exact ⟨W, ⟨α, hW.trans inf_le_right⟩, hxW, hW.trans inf_le_left⟩
  have hδ : ∀ W hW, letI := Hironaka.sectionsAlgebra k q W.1
      ∃ D : Derivation k Γ(∐ F, W.1) Γ(∐ F, W.1), ⇑D = sigmaGlueFun F θα W hW := by
    intro W hW
    apply (derivation_exists_iff_isElementaryDerivation _ _).mpr
    exact derOnOpensRange_isElementaryDerivation _ _ rfl W _
  have hc : ∀ (W₁ W₂ : (∐ F).affineOpens) (h₁ : ∃ α, W₁.1 ≤ (Sigma.ι F α).opensRange)
      (h₂ : ∃ α, W₂.1 ≤ (Sigma.ι F α).opensRange) (h : W₂.1 ≤ W₁.1) (b : Γ(∐ F, W₁.1)),
      sigmaGlueFun F θα W₂ h₂ (((∐ F).presheaf.map (homOfLE h).op).hom b) =
        ((∐ F).presheaf.map (homOfLE h).op).hom (sigmaGlueFun F θα W₁ h₁ b) := by
    intro W₁ W₂ h₁ h₂ h b
    have ⟨α, hα⟩ := h₁
    rw [sigmaGlueFun_eq_derOnOpensRange F θα W₁ h₁ α hα, sigmaGlueFun_eq_derOnOpensRange F θα W₂ h₂ α (h.trans hα)]
    exact derOnOpensRange_presheafMap _ _ W₁ W₂ hα (h.trans hα) h b
  obtain ⟨Θ, hΘ, -⟩ := existsUniqueDerGlueOfAffineBasis k (∐ F) q _ hB (sigmaGlueFun F θα) hδ hc
  refine ⟨Θ, fun α => isLift_of_der_eq_derOnOpensRange _ _ Θ fun W hW => ?_⟩
  rw [hΘ W ⟨α, hW⟩, sigmaGlueFun_eq_derOnOpensRange F θα W _ α hW]

theorem sigmaPreservesOfSummands : SigmaPreservesOfSummands.{u} := by
  intro k _ ι F q Θ θα hl J hJ V a ha
  apply mem_idealSheafData_ideal_of_locally_mem
  intro x hx
  obtain ⟨α, hα⟩ := exists_mem_sigmaι_opensRange F x
  obtain ⟨O, hxO, hO⟩ := exists_affineOpen_mem_le (show x ∈ V.1 ⊓ (Sigma.ι F α).opensRange from ⟨hx, hα⟩)
  have hOV : O.1 ≤ V.1 := hO.trans inf_le_left
  have hOr : O.1 ≤ (Sigma.ι F α).opensRange := hO.trans inf_le_right
  refine ⟨O, hOV, hxO, ?_⟩
  rw [← Θ.map_restrict V O hOV a]
  have hra : ((∐ F).presheaf.map (homOfLE hOV).op).hom a ∈ J.ideal O :=
    J.ideal_le_comap_ideal (show O ≤ V from hOV) ha
  have e : (preimageAffineOpen (Sigma.ι F α) O hOr).1 ≤ (Sigma.ι F α) ⁻¹ᵁ O.1 := le_rfl
  have h1 := Scheme.IdealSheafData.appLE_mem_comap_ideal J (Sigma.ι F α) O (preimageAffineOpen (Sigma.ι F α) O hOr) e hra
  have h2 := hJ α _ _ h1
  rw [hl α O _ e, Scheme.IdealSheafData.comap_ideal_eq_map_appLE J (Sigma.ι F α) O _ e] at h2
  rw [← Ideal.comap_map_of_bijective _ (appLE_preimage_bijective_of_le_opensRange (Sigma.ι F α) O.1 hOr) (I := J.ideal O)]
  exact Ideal.mem_comap.mpr h2

theorem sigmaLocallyInIdealDerOfSummands : SigmaLocallyInIdealDerOfSummands.{u} := by
  intro k _ ι F q Θ θα hl N hN x
  obtain ⟨α, y, rfl⟩ := exists_sigmaι_base_eq F x
  obtain ⟨U', hyU', n, a, d, ha, hd, hsum⟩ := hN α y
  let g := Sigma.ι F α
  let O : (∐ F).affineOpens := ⟨g ''ᵁ U'.1, U'.2.image_of_isOpenImmersion g⟩
  have e : U'.1 ≤ g ⁻¹ᵁ O.1 := fun z hz => ⟨z, hz, rfl⟩
  have hφ : g.appLE O.1 U'.1 e = (g.appIso U'.1).hom := by
    rw [Scheme.Hom.appIso_hom']
  have hbij : Function.Bijective (g.appLE O.1 U'.1 e).hom := by
    rw [hφ]
    exact (g.appIso U'.1).commRingCatIsoToRingEquiv.bijective
  let φ := RingEquiv.ofBijective (g.appLE O.1 U'.1 e).hom hbij
  have φa : ∀ s, φ s = (g.appLE O.1 U'.1 e).hom s := fun _ => rfl
  refine ⟨O, ⟨y, hyU', rfl⟩, n, fun l => φ.symm (a l), fun l s => φ.symm (d l (φ s)), ?_, ?_, ?_⟩
  · intro l
    have h := ha l
    rw [Scheme.IdealSheafData.comap_ideal_eq_map_appLE N g O U' e] at h
    rw [← Ideal.comap_map_of_bijective _ hbij (I := N.ideal O)]
    refine Ideal.mem_comap.mpr ?_
    rw [← φa, φ.apply_symm_apply]
    exact h
  · intro l
    apply (derivation_exists_iff_isElementaryDerivation _ _).mpr
    have hD := (derivation_exists_iff_isElementaryDerivation _ _).mp (hd l)
    refine ⟨fun s t => ?_, fun s t => ?_, fun c => ?_⟩ <;> beta_reduce
    · rw [map_add, hD.1, map_add]
    · rw [map_mul, hD.2.1, map_add, map_mul, map_mul, φ.symm_apply_apply, φ.symm_apply_apply]
    · rw [φa, appLE_sectionsAlgebraMap k q g e c, hD.2.2, map_zero]
  · intro s
    have hl' := hl α O U' e s
    rw [hsum] at hl'
    apply φ.injective
    rw [φa, ← hl', map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, φ.apply_symm_apply, φ.apply_symm_apply, φa]

end Foliation.EquivariantResolution
