import Desingularization.SemistableReduction.FamilyLocalUniformization.FamiliesOverCurves.Normalization.LocalModelGluing
open AlgebraicGeometry CategoryTheory
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr

namespace SemistableAtTransferOfStalkMapBijective

theorem of_ringEquiv_comm {R₁ R₂ S₁ S₂ : Type u} [CommRing R₁] [CommRing R₂] [CommRing S₁] [CommRing S₂]
    [IsLocalRing S₁] [IsLocalRing S₂]
    (d : R₁ →+* S₁) (a : R₂ →+* S₂) (b : S₂ ≃+* S₁) (c : R₂ ≃+* R₁) (hc : ∀ r, b (a r) = d (c r))
    (hreg : IsRegularLocalRing S₁)
    (hss : ∀ ϖ : R₁, Irreducible ϖ → ∃ (m : ℕ) (z : Fin m → S₁) (I : Finset (Fin m)) (e : S₁ˣ),
        I.Nonempty ∧ Ideal.span (Set.range z) = IsLocalRing.maximalIdeal S₁ ∧
        ringKrullDim S₁ = m ∧ d ϖ = (e : S₁) * ∏ i ∈ I, z i) :
    IsRegularLocalRing S₂ ∧ ∀ ϖ : R₂, Irreducible ϖ → ∃ (m : ℕ) (z : Fin m → S₂) (I : Finset (Fin m)) (e : S₂ˣ),
        I.Nonempty ∧ Ideal.span (Set.range z) = IsLocalRing.maximalIdeal S₂ ∧
        ringKrullDim S₂ = m ∧ a ϖ = (e : S₂) * ∏ i ∈ I, z i := by
  refine ⟨IsRegularLocalRing.of_ringEquiv b.symm, fun ϖ hϖ => ?_⟩
  have hϖ' : Irreducible (c ϖ) := (MulEquiv.irreducible_iff c.toMulEquiv).mpr hϖ
  obtain ⟨m, z, I, e, hI, hspan, hdim, heq⟩ := hss (c ϖ) hϖ'
  refine ⟨m, fun i => b.symm (z i), I, Units.map b.symm.toMonoidHom e, hI, ?_, ?_, ?_⟩
  · have hmap : Ideal.span (Set.range fun i => b.symm (z i)) =
        (Ideal.span (Set.range z)).map b.symm := by
      rw [Ideal.map_span, ← Set.range_comp]
      rfl
    rw [hmap, hspan]
    exact IsLocalRing.map_ringEquiv_maximalIdeal b.symm
  · rw [← hdim, ringKrullDim_eq_of_ringEquiv b]
  · apply b.injective
    rw [hc, heq]
    simp [map_prod]

end SemistableAtTransferOfStalkMapBijective

theorem semistableAtTransferOfStalkMapBijective : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.SemistableAtTransferOfStalkMapBijective.{u} := by
  intro W₁ W₂ B₁ B₂ φ β g₁ g₂ hcomm w hφ hβ hss
  have hpt : g₂ (φ w) = β (g₁ w) := by
    rw [← Scheme.Hom.comp_apply, hcomm, Scheme.Hom.comp_apply]
  let c0 : B₂.presheaf.stalk (g₂ (φ w)) ≃+* B₂.presheaf.stalk (β (g₁ w)) :=
    (B₂.presheaf.stalkCongr (.of_eq hpt)).commRingCatIsoToRingEquiv
  let c : B₂.presheaf.stalk (g₂ (φ w)) ≃+* B₁.presheaf.stalk (g₁ w) :=
    c0.trans (RingEquiv.ofBijective _ hβ)
  let b : W₂.presheaf.stalk (φ w) ≃+* W₁.presheaf.stalk w := RingEquiv.ofBijective _ hφ
  have key := Scheme.Hom.stalkMap_congr_hom _ _ hcomm w
  rw [Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_comp] at key
  refine Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.SemistableAtTransferOfStalkMapBijective.of_ringEquiv_comm (g₁.stalkMap w).hom (g₂.stalkMap (φ w)).hom b c (fun r => ?_) hss.1 hss.2
  have h := congrArg (fun f => f.hom r) key
  exact h

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr
