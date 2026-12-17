import Foliation.Statement.PrincipalizationRule
import Foliation.Curves.GaloisCharts.BlowupFiniteSetsInAffines
import ResolutionCharZero.Blowup
import ResolutionCharZero.Blowup.Sequence

open AlgebraicGeometry CategoryTheory Hironaka

universe u

namespace Foliation.AllRanks.Global.PrincipalizationRule

theorem isLocallyNoetherian_blowupSeq_obj {X : Scheme.{u}} [IsLocallyNoetherian X] (s : BlowupSeq X) :
    ∀ i, i ≤ s.length → IsLocallyNoetherian (s.obj i) := by
  intro i
  induction i with
  | zero =>
    intro _
    exact isLocallyNoetherian_of_isOpenImmersion s.isoZero.hom
  | succ i ih =>
    intro hi
    have := ih (Nat.le_of_succ_le hi)
    have hb : Desingularization.Blowup.IsBlowupAlongIdealSheaf (s.blowupMap i) (s.center i) := s.isBlowup i hi
    have := Desingularization.Blowup.locallyOfFiniteType_of_isBlowupAlongIdealSheaf hb
    exact LocallyOfFiniteType.isLocallyNoetherian (s.blowupMap i)

theorem finiteSetsInAffineOpen_preimage_affineOpen {X : Scheme.{u}} [IsLocallyNoetherian X] (s : BlowupSeq X)
    (U : X.affineOpens) :
    ∀ i, i ≤ s.length → Curves.GaloisCharts.FiniteSetsInAffineOpen (s.structMap i ⁻¹ᵁ U.1).toScheme := by
  intro i
  induction i with
  | zero =>
    intro _
    have hiso : IsIso (s.structMap 0) := by
      rw [BlowupSeq.structMap_zero]; infer_instance
    have haff : IsAffineOpen (s.structMap 0 ⁻¹ᵁ U.1) := U.2.preimage_of_isIso _
    have : IsAffine (s.structMap 0 ⁻¹ᵁ U.1).toScheme := haff
    exact fun _ => ⟨⊤, isAffineOpen_top _, fun _ _ => trivial⟩
  | succ i ih =>
    intro hi
    have hi' : i < s.length := hi
    have h1 := ih hi'.le
    have hN : IsLocallyNoetherian (s.obj i) := isLocallyNoetherian_blowupSeq_obj s i hi'.le
    have hb : Desingularization.Blowup.IsBlowupAlongIdealSheaf (s.blowupMap i) (s.center i) := s.isBlowup i hi'
    have hr := hb.restrict (s.structMap i ⁻¹ᵁ U.1)
    have h2 := Curves.GaloisCharts.blowupPreservesFiniteSetsInAffine _ _ _ _ inferInstance hr h1
    have heq : s.blowupMap i ⁻¹ᵁ (s.structMap i ⁻¹ᵁ U.1) = s.structMap (i + 1) ⁻¹ᵁ U.1 := by
      rw [← Scheme.Hom.comp_preimage]
      rw [BlowupSeq.structMap_succ]
    exact heq ▸ h2

theorem finiteSubsetsInAffines_of_isLocallyNoetherian {X : Scheme.{u}} [IsLocallyNoetherian X] (s : BlowupSeq X) :
    Statement.FiniteSubsetsInAffines s := by
  intro U T hT hTU
  classical
  have hF := finiteSetsInAffineOpen_preimage_affineOpen s U s.length le_rfl
  set W := s.structMap s.length ⁻¹ᵁ U.1 with hW
  have hmem : ∀ t ∈ T, t ∈ W := fun t ht => hTU t ht
  obtain ⟨V, hV, hSV⟩ := hF (hT.toFinset.subtype (· ∈ W))
  refine ⟨⟨W.ι ''ᵁ V, hV.image_of_isOpenImmersion W.ι⟩, fun t ht => ?_⟩
  have htV := hSV ⟨t, hmem t ht⟩ (Finset.mem_subtype.2 (hT.mem_toFinset.2 ht))
  show t ∈ W.ι '' (V : Set W.toScheme)
  exact ⟨⟨t, hmem t ht⟩, htV, rfl⟩

end Foliation.AllRanks.Global.PrincipalizationRule
