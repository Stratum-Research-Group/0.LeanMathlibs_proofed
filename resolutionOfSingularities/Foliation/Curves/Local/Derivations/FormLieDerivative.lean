import Foliation.Curves.Local.Derivations.FormValuationFinite

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

lemma bracket_mem_boundedDerivationsKilling (hL15 : MaxThickTowerDerivationStructure K F) {L : IntermediateField k Ω} {D' : Derivation k Ω Ω}
    (hD' : D' ∈ boundedDerivations k Ω) (hDL : ∀ a ∈ L, D' a ∈ L) {θ : Derivation k Ω Ω} (hθ : θ ∈ boundedDerivationsKilling L) :
    ⁅D', θ⁆ ∈ boundedDerivationsKilling L := by
  obtain ⟨hθ1, hθ2⟩ := Submodule.mem_inf.mp hθ
  refine Submodule.mem_inf.mpr ⟨(hL15.2.2.2.2.2.2.2.2 D' θ hD' hθ1).1, fun a ha => ?_⟩
  rw [Derivation.commutator_apply, hθ2 a ha, hθ2 _ (hDL a ha), map_zero, sub_zero]

lemma derivation_lie_smul_right (D' θ : Derivation k Ω Ω) (c : Ω) :
    ⁅D', c • θ⁆ = D' c • θ + c • ⁅D', θ⁆ := by
  ext a
  simp only [Derivation.commutator_apply, Derivation.coe_smul, Pi.smul_apply, smul_eq_mul,
    Derivation.leibniz, Derivation.coe_add, Pi.add_apply]
  ring

variable (K F) in

theorem lieDerivativeOnForms (h : IsStandardFramedSetup K F) (hL15 : MaxThickTowerDerivationStructure K F) : LieDerivativeOnForms K F := by
  have := h.1.2.1
  intro L hM D' hD' hDL
  have hi : ∀ θ ∈ boundedDerivationsKilling L, ⁅D', θ⁆ ∈ boundedDerivationsKilling L := fun θ hθ => bracket_mem_boundedDerivationsKilling hL15 hD' hDL hθ
  let br' : boundedDerivationsKilling L → boundedDerivationsKilling L := fun θ => ⟨⁅D', (θ : Derivation k Ω Ω)⁆, hi _ θ.2⟩
  have br_add : ∀ θ θ', br' (θ + θ') = br' θ + br' θ' := fun θ θ' => by
    apply Subtype.ext; simp [br', lie_add]
  have br_smul : ∀ (c : Ω) θ, br' (c • θ) = D' c • θ + c • br' θ := fun c θ => by
    apply Subtype.ext; simp only [br', Submodule.coe_smul, Submodule.coe_add]
    exact derivation_lie_smul_right D' θ c
  let Lie : BoundedDifferentials L → BoundedDifferentials L := fun ω =>
    { toFun := fun θ => D' (ω θ) - ω (br' θ)
      map_add' := fun θ θ' => by rw [map_add, map_add, br_add, map_add]; ring
      map_smul' := fun c θ => by
        simp only [map_smul, smul_eq_mul, br_smul, map_add, Derivation.leibniz, RingHom.id_apply]
        ring }
  have Lie_apply : ∀ ω θ, Lie ω θ = D' (ω θ) - ω (br' θ) := fun _ _ => rfl
  refine ⟨hi, Lie, fun ω θ hθ => rfl, ?_, ?_, ?_, ?_⟩
  · intro g f
    ext θ
    simp only [Lie_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, boundedDifferential,
      LinearMap.coe_mk, AddHom.coe_mk, br', Derivation.commutator_apply, Derivation.leibniz]
    ring
  · intro ω ω'
    ext θ
    simp only [Lie_apply, LinearMap.add_apply, map_add]
    ring
  · intro g ω
    ext θ
    simp only [Lie_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      Derivation.leibniz]
    ring
  · intro ω
    refine (le_differentialVal_iff L _ _).mpr fun θ hθ => ?_
    have hθ0 := boundedDerivationsKilling_coe_ne_zero L hθ
    have hb := bdd_of_maxThickTowerDerivationStructure hL15 (mem_boundedDerivations_of_boundedDerivationsKilling θ)
    set p := (derivationOrder (θ : Derivation k Ω Ω)).toReal with hp
    have hpe : ((p : ℝ) : EReal) = derivationOrder (θ : Derivation k Ω Ω) := phi_coe_toReal hb hθ0
    rw [← hpe, EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _)),
      Lie_apply, sub_eq_add_neg]
    refine le_trans ?_ (min_le_nu_add' _ _)
    rw [nu_neg']
    have hω : differentialVal L ω + (p : EReal) ≤ addVal (ω θ) := by
      have := differentialVal_le L ω θ hθ
      rw [← hpe] at this
      exact (EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _))
        (Or.inl (EReal.coe_ne_top _))).mp this
    refine le_min ?_ ?_
    · calc differentialVal L ω + derivationOrder D' + (p : EReal) = derivationOrder D' + (differentialVal L ω + (p : EReal)) := by
            rw [add_comm (differentialVal L ω), add_assoc]
        _ ≤ derivationOrder D' + addVal (ω θ) := add_le_add le_rfl hω
        _ ≤ _ := phi_add_nu_le D' _
    · by_cases hB : br' θ = 0
      · rw [hB, map_zero, nu_zero']; exact le_top
      have hB0 := boundedDerivationsKilling_coe_ne_zero L hB
      have hBb := bdd_of_maxThickTowerDerivationStructure hL15 (mem_boundedDerivations_of_boundedDerivationsKilling (br' θ))
      have h1 := differentialVal_le L ω (br' θ) hB
      rw [← phi_coe_toReal hBb hB0, EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _))
        (Or.inl (EReal.coe_ne_top _)), phi_coe_toReal hBb hB0] at h1
      have h2 : derivationOrder D' + derivationOrder (θ : Derivation k Ω Ω) ≤ derivationOrder (br' θ : Derivation k Ω Ω) :=
        (hL15.2.2.2.2.2.2.2.2 D' θ hD' (mem_boundedDerivations_of_boundedDerivationsKilling θ)).2
      rw [← hpe] at h2
      calc differentialVal L ω + derivationOrder D' + (p : EReal) = differentialVal L ω + (derivationOrder D' + (p : EReal)) := add_assoc _ _ _
        _ ≤ differentialVal L ω + derivationOrder (br' θ : Derivation k Ω Ω) := add_le_add le_rfl h2
        _ ≤ _ := h1

end Foliation.Curves.Local.Derivations
