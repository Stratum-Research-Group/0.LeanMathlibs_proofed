import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.ChartConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.NormalizedBlowupUniqueness
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.normalizedBlowup_lift_unique : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.NormalizedBlowupLiftUnique.{u} := by
  intro X X' Z ν K g1 g2 hR hN hg hE hD
  obtain ⟨B, b, β, hb, hβ, hfin, -, UB, hUBd, hiso, hdense⟩ := hN
  have hβeq : g1 ≫ β = g2 ≫ β := by
    obtain ⟨l, -, hl⟩ := hb.2 Z (g1 ≫ ν) hE
    have e1 : (g1 ≫ β) ≫ b = g1 ≫ ν := by rw [Category.assoc, hβ]
    have e2 : (g2 ≫ β) ≫ b = g1 ≫ ν := by rw [Category.assoc, hβ, hg]
    exact (hl _ e1).trans (hl _ e2).symm
  have : IsFinite β := hfin
  let V : X'.Opens := β ⁻¹ᵁ UB
  let O : Z.Opens := g2 ⁻¹ᵁ V
  have hdom : IsDominant O.ι := ⟨by
    rw [DenseRange, Scheme.Opens.range_ι]
    exact hD V hdense⟩
  refine ext_of_isDominant_of_isSeparated β hβeq O.ι ?_
  have hO1 : O = g1 ⁻¹ᵁ V := by
    change g2 ⁻¹ᵁ β ⁻¹ᵁ UB = g1 ⁻¹ᵁ β ⁻¹ᵁ UB
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, hβeq]
  let k1 : O.toScheme ⟶ V.toScheme := (Z.isoOfEq hO1).hom ≫ (g1 ∣_ V)
  let k2 : O.toScheme ⟶ V.toScheme := (g2 ∣_ V)
  have hk1 : k1 ≫ V.ι = O.ι ≫ g1 := by
    simp only [k1, Category.assoc, morphismRestrict_ι, Scheme.isoOfEq_hom_ι_assoc]
  have hk2 : k2 ≫ V.ι = O.ι ≫ g2 := morphismRestrict_ι g2 V
  have hk : k1 = k2 := by
    have e : k1 ≫ (β ∣_ UB) ≫ UB.ι = k2 ≫ (β ∣_ UB) ≫ UB.ι := by
      rw [morphismRestrict_ι, ← Category.assoc, ← Category.assoc, hk1, hk2,
        Category.assoc, Category.assoc, hβeq]
    rw [← Category.assoc, ← Category.assoc] at e
    have e' := (cancel_mono UB.ι).mp e
    exact (cancel_mono (β ∣_ UB)).mp e'
  rw [← hk1, ← hk2, hk]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.NormalizedBlowupUniqueness
