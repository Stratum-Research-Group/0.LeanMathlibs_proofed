import Foliation.Curves.Local.Derivations.DerivationOrderFormValuation
import Foliation.Curves.Local.Derivations.LocalDerivationStatements

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

lemma bdd_of_maxThickTowerDerivationStructure (hL15 : MaxThickTowerDerivationStructure K F) {θ : Derivation k Ω Ω} (hθ : θ ∈ boundedDerivations k Ω) : IsBoundedDerivation θ :=
  (hL15.2.2.2.2.2.1 θ).mp hθ

lemma phi_smul_of_maxThickTowerDerivationStructure (hL15 : MaxThickTowerDerivationStructure K F) (θ : Derivation k Ω Ω) {h : Ω} (hh : h ≠ 0) :
    derivationOrder (h • θ) = addVal h + derivationOrder θ :=
  hL15.2.2.2.2.2.2.1 θ h hh

lemma min_phi_le_phi_add_of_maxThickTowerDerivationStructure (hL15 : MaxThickTowerDerivationStructure K F) (θ θ' : Derivation k Ω Ω) :
    min (derivationOrder θ) (derivationOrder θ') ≤ derivationOrder (θ + θ') :=
  hL15.2.2.2.2.2.2.2.1 θ θ'

lemma mem_boundedDerivations_of_boundedDerivationsKilling {L : IntermediateField k Ω} (θ : boundedDerivationsKilling L) : (θ : Derivation k Ω Ω) ∈ boundedDerivations k Ω :=
  (Submodule.mem_inf.mp θ.2).1

lemma finiteDimensional_boundedDerivationsKilling (hL15 : MaxThickTowerDerivationStructure K F) {L : IntermediateField k Ω} (hM : IsThickTowerMember F L) :
    FiniteDimensional Ω (boundedDerivationsKilling L) := by
  obtain ⟨T, hT, hTh, j, hj, rfl⟩ := hM
  obtain ⟨T', hT', -⟩ := hL15.1 T hT hTh
  exact (hL15.2.2.2.2.1 T T' hT hTh hT' j hj).1

lemma exists_phi_add_le_nu_apply (h : IsStandardFramedSetup K F) (hL15 : MaxThickTowerDerivationStructure K F) {L : IntermediateField k Ω}
    (hM : IsThickTowerMember F L) (ω : BoundedDifferentials L) :
    ∃ C : ℝ, ∀ θ : boundedDerivationsKilling L, derivationOrder (θ : Derivation k Ω Ω) + (C : EReal) ≤ addVal (ω θ) := by
  have := h.1.2.2.completeSpace
  have := finiteDimensional_boundedDerivationsKilling hL15 hM
  obtain ⟨a, -, ha0, ha1⟩ := h.1.2.2.exists_norm_ne_one
  exact exists_le_nu_apply_of_finiteDimensional ⟨a, ha0, ha1⟩ (fun θ : boundedDerivationsKilling L => derivationOrder (θ : Derivation k Ω Ω))
    (fun θ => by rw [phi_eq_top_iff]; simp)
    (fun θ => ne_of_gt (bdd_of_maxThickTowerDerivationStructure hL15 (mem_boundedDerivations_of_boundedDerivationsKilling θ)))
    (fun c θ hc => by rw [Submodule.coe_smul]; exact phi_smul_of_maxThickTowerDerivationStructure hL15 _ hc)
    (fun θ θ' => by rw [Submodule.coe_add]; exact min_phi_le_phi_add_of_maxThickTowerDerivationStructure hL15 _ _) ω

lemma differentialVal_ne_bot (h : IsStandardFramedSetup K F) (hL15 : MaxThickTowerDerivationStructure K F) {L : IntermediateField k Ω}
    (hM : IsThickTowerMember F L) (ω : BoundedDifferentials L) : differentialVal L ω ≠ ⊥ := by
  obtain ⟨C, hC⟩ := exists_phi_add_le_nu_apply h hL15 hM ω
  refine ne_bot_of_le_ne_bot (EReal.coe_ne_bot C) ((le_differentialVal_iff L ω _).mpr fun θ hθ => ?_)
  have hb := bdd_of_maxThickTowerDerivationStructure hL15 (mem_boundedDerivations_of_boundedDerivationsKilling θ)
  have hθ' := boundedDerivationsKilling_coe_ne_zero L hθ
  rw [← phi_coe_toReal hb hθ', EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _))
    (Or.inl (EReal.coe_ne_top _)), add_comm, phi_coe_toReal hb hθ']
  exact hC θ

lemma differentialVal_coe_toReal (h : IsStandardFramedSetup K F) (hL15 : MaxThickTowerDerivationStructure K F) {L : IntermediateField k Ω}
    (hM : IsThickTowerMember F L) {ω : BoundedDifferentials L} (hω : ω ≠ 0) : (((differentialVal L ω).toReal : ℝ) : EReal) = differentialVal L ω := by
  have := h.1.2.1
  exact EReal.coe_toReal (by rw [Ne, differentialVal_eq_top_iff L (fun θ hθ => bdd_of_maxThickTowerDerivationStructure hL15 hθ)]; exact hω)
    (differentialVal_ne_bot h hL15 hM ω)

lemma differentialVal_smul_of_isMember (h : IsStandardFramedSetup K F) (hL15 : MaxThickTowerDerivationStructure K F) {L : IntermediateField k Ω}
    (hM : IsThickTowerMember F L) (g : Ω) (ω : BoundedDifferentials L) : differentialVal L (g • ω) = addVal g + differentialVal L ω := by
  by_cases hg : g = 0
  · rw [hg, zero_smul, differentialVal_zero, nu_zero', EReal.top_add_of_ne_bot (differentialVal_ne_bot h hL15 hM ω)]
  · exact differentialVal_smul L hg ω

variable (K F) in

theorem formValuationIsUltrametric (h : IsStandardFramedSetup K F) (hL15 : MaxThickTowerDerivationStructure K F) : FormValuationIsUltrametric K F := by
  have := h.1.2.1
  intro L hM
  exact ⟨fun g ω => differentialVal_smul_of_isMember h hL15 hM g ω, fun ω ω' => ⟨min_differentialVal_le_differentialVal_add L ω ω', differentialVal_add_eq_of_ne L⟩⟩

end Foliation.Curves.Local.Derivations
