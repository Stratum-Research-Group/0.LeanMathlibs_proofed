import Foliation.Curves.Local.Derivations.ValuedFieldChartDefinitions
import Foliation.Curves.Local.Derivations.LocalDerivationStatements
import Foliation.Curves.Local.ThickTowers.PhiBounds

open scoped NNReal Topology
open Foliation.Curves.Local.Derivations

universe u

namespace Foliation.Curves.Local.ThickTowers

noncomputable section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

section NuFacts

theorem nu_eq_addValReal {a : Ω} (h : a ≠ 0) : addVal a = ((addValReal a : ℝ) : EReal) := by simp [addVal, addValReal, h]

theorem nu_ne_bot' (a : Ω) : addVal a ≠ ⊥ := by
  by_cases h : a = 0
  · simp [addVal, h]
  · rw [nu_eq_addValReal h]; exact EReal.coe_ne_bot _

theorem nu_ne_top' {a : Ω} (h : a ≠ 0) : addVal a ≠ ⊤ := by
  rw [nu_eq_addValReal h]; exact EReal.coe_ne_top _

theorem nu_eq_top_iff' {a : Ω} : addVal a = ⊤ ↔ a = 0 :=
  ⟨fun h => by by_contra h'; exact nu_ne_top' h' h, fun h => by simp [h, addVal]⟩

theorem nu_neg' (a : Ω) : addVal (-a) = addVal a := by
  by_cases h : a = 0
  · simp [h]
  · rw [nu_eq_addValReal h, nu_eq_addValReal (neg_ne_zero.mpr h)]; simp [addValReal]

theorem addValReal_mul' {a b : Ω} (ha : a ≠ 0) (hb : b ≠ 0) : addValReal (a * b) = addValReal a + addValReal b := by
  simp only [addValReal, norm_mul]
  rw [Real.log_mul (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb)]; ring

theorem nu_mul' (a b : Ω) : addVal (a * b) = addVal a + addVal b := by
  by_cases ha : a = 0
  · simp [ha, nu_zero_eq_top, EReal.top_add_of_ne_bot (nu_ne_bot' b)]
  by_cases hb : b = 0
  · simp [hb, nu_zero_eq_top, EReal.add_top_of_ne_bot (nu_ne_bot' a)]
  rw [nu_eq_addValReal (mul_ne_zero ha hb), nu_eq_addValReal ha, nu_eq_addValReal hb, addValReal_mul' ha hb, EReal.coe_add]

theorem nu_add' (a b : Ω) : min (addVal a) (addVal b) ≤ addVal (a + b) := by
  by_cases hab : a + b = 0
  · simp [hab, nu_zero_eq_top]
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  rw [nu_eq_addValReal hab, nu_eq_addValReal ha, nu_eq_addValReal hb]
  have h1 : ‖a + b‖ ≤ max ‖a‖ ‖b‖ := IsUltrametricDist.norm_add_le_max a b
  have hp : 0 < ‖a + b‖ := norm_pos_iff.mpr hab
  rcases le_total ‖a‖ ‖b‖ with h | h
  · rw [max_eq_right h] at h1
    have := Real.log_le_log hp h1
    exact min_le_of_right_le (EReal.coe_le_coe_iff.mpr (by simp only [addValReal]; linarith))
  · rw [max_eq_left h] at h1
    have := Real.log_le_log hp h1
    exact min_le_of_left_le (EReal.coe_le_coe_iff.mpr (by simp only [addValReal]; linarith))

theorem nu_sub' (a b : Ω) : min (addVal a) (addVal b) ≤ addVal (a - b) := by
  rw [sub_eq_add_neg]; simpa [nu_neg'] using nu_add' a (-b)

theorem le_nu_add {c : EReal} {a b : Ω} (ha : c ≤ addVal a) (hb : c ≤ addVal b) : c ≤ addVal (a + b) :=
  le_trans (le_min ha hb) (nu_add' a b)

theorem le_nu_sub {c : EReal} {a b : Ω} (ha : c ≤ addVal a) (hb : c ≤ addVal b) : c ≤ addVal (a - b) :=
  le_trans (le_min ha hb) (nu_sub' a b)

theorem le_nu_sum {ι : Type*} (s : Finset ι) (f : ι → Ω) {c : EReal} (h : ∀ i ∈ s, c ≤ addVal (f i)) :
    c ≤ addVal (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nu_zero_eq_top]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact le_nu_add (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end NuFacts

section Phi

theorem le_phi_iff_nu (θ : Derivation k Ω Ω) (c : ℝ) :
    (c : EReal) ≤ derivationOrder θ ↔ ∀ h : Ω, (c : EReal) + addVal h ≤ addVal (θ h) := by
  unfold derivationOrder
  simp only [le_iInf_iff]
  constructor
  · intro H h
    by_cases h0 : h = 0
    · simp [h0, nu_zero_eq_top]
    · have := H h h0
      rw [nu_eq_addValReal h0] at this ⊢
      rwa [EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))]
        at this
  · intro H h h0
    have := H h
    rw [nu_eq_addValReal h0] at this ⊢
    rwa [EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))]

theorem le_nu_apply_of_le_phi {θ : Derivation k Ω Ω} {c : ℝ} (hc : (c : EReal) ≤ derivationOrder θ) (h : Ω) :
    (c : EReal) + addVal h ≤ addVal (θ h) := (le_phi_iff_nu θ c).mp hc h

theorem phi_zero : derivationOrder (0 : Derivation k Ω Ω) = ⊤ := by
  unfold derivationOrder
  simp only [Derivation.zero_apply, nu_zero_eq_top]
  refine le_antisymm le_top (le_iInf fun h => le_iInf fun h0 => ?_)
  rw [nu_eq_addValReal h0]; simp

def boundedDerivations : Submodule Ω (Derivation k Ω Ω) where
  carrier := {θ | ∃ c : ℝ, (c : EReal) ≤ derivationOrder θ}
  zero_mem' := ⟨0, by simp [phi_zero]⟩
  add_mem' := by
    rintro θ θ' ⟨c, hc⟩ ⟨c', hc'⟩
    refine ⟨min c c', (le_phi_iff_nu _ _).mpr fun h => ?_⟩
    have h1 := le_nu_apply_of_le_phi hc h
    have h2 := le_nu_apply_of_le_phi hc' h
    rw [Derivation.add_apply]
    apply le_nu_add
    · exact le_trans (add_le_add (by exact_mod_cast min_le_left c c') le_rfl) h1
    · exact le_trans (add_le_add (by exact_mod_cast min_le_right c c') le_rfl) h2
  smul_mem' := by
    rintro g θ ⟨c, hc⟩
    by_cases hg : g = 0
    · exact ⟨0, by simp [hg, phi_zero]⟩
    refine ⟨c + addValReal g, (le_phi_iff_nu _ _).mpr fun h => ?_⟩
    have h1 := le_nu_apply_of_le_phi hc h
    rw [Derivation.smul_apply, smul_eq_mul, nu_mul', nu_eq_addValReal hg, EReal.coe_add]
    calc (c : EReal) + (addValReal g : EReal) + addVal h = (addValReal g : EReal) + ((c : EReal) + addVal h) := by
          rw [add_comm (c : EReal), add_assoc]
      _ ≤ (addValReal g : EReal) + addVal (θ h) := add_le_add le_rfl h1

theorem bdd_of_le_phi {θ : Derivation k Ω Ω} {c : ℝ} (h : (c : EReal) ≤ derivationOrder θ) : IsBoundedDerivation θ :=
  lt_of_lt_of_le (EReal.bot_lt_coe c) h

theorem exists_le_phi_of_bdd {θ : Derivation k Ω Ω} (h : IsBoundedDerivation θ) : ∃ c : ℝ, (c : EReal) ≤ derivationOrder θ := by
  unfold IsBoundedDerivation at h
  induction hphi : derivationOrder θ using EReal.rec with
  | bot => rw [hphi] at h; exact absurd h (lt_irrefl _)
  | coe p => exact ⟨p, le_rfl⟩
  | top => exact ⟨0, le_top⟩

variable (k Ω) in

theorem boundedDerivations_eq_boundedDerivations : Derivations.boundedDerivations k Ω = (boundedDerivations : Submodule Ω (Derivation k Ω Ω)) := by
  apply le_antisymm
  · exact Submodule.span_le.mpr fun θ hθ => exists_le_phi_of_bdd hθ
  · rintro θ ⟨c, hc⟩
    exact Submodule.subset_span (bdd_of_le_phi hc)

theorem mem_boundedDerivations_iff_exists_le_phi {θ : Derivation k Ω Ω} : θ ∈ Derivations.boundedDerivations k Ω ↔ ∃ c : ℝ, (c : EReal) ≤ derivationOrder θ := by
  rw [boundedDerivations_eq_boundedDerivations]; rfl

theorem le_phi_bracket {θ θ' : Derivation k Ω Ω} {c c' : ℝ} (hc : (c : EReal) ≤ derivationOrder θ)
    (hc' : (c' : EReal) ≤ derivationOrder θ') : ((c + c' : ℝ) : EReal) ≤ derivationOrder ⁅θ, θ'⁆ := by
  rw [le_phi_iff_nu]
  intro h
  rw [Derivation.commutator_apply]
  apply le_nu_sub
  · calc ((c + c' : ℝ) : EReal) + addVal h = (c : EReal) + ((c' : EReal) + addVal h) := by
          rw [EReal.coe_add, add_assoc]
      _ ≤ (c : EReal) + addVal (θ' h) := add_le_add le_rfl (le_nu_apply_of_le_phi hc' h)
      _ ≤ addVal (θ (θ' h)) := le_nu_apply_of_le_phi hc _
  · calc ((c + c' : ℝ) : EReal) + addVal h = (c' : EReal) + ((c : EReal) + addVal h) := by
          rw [EReal.coe_add, add_comm (c : EReal), add_assoc]
      _ ≤ (c' : EReal) + addVal (θ h) := add_le_add le_rfl (le_nu_apply_of_le_phi hc h)
      _ ≤ addVal (θ' (θ h)) := le_nu_apply_of_le_phi hc' _

theorem bracket_mem_boundedDerivations {θ θ' : Derivation k Ω Ω} (h : θ ∈ Derivations.boundedDerivations k Ω) (h' : θ' ∈ Derivations.boundedDerivations k Ω) :
    ⁅θ, θ'⁆ ∈ Derivations.boundedDerivations k Ω := by
  obtain ⟨c, hc⟩ := mem_boundedDerivations_iff_exists_le_phi.mp h
  obtain ⟨c', hc'⟩ := mem_boundedDerivations_iff_exists_le_phi.mp h'
  exact mem_boundedDerivations_iff_exists_le_phi.mpr ⟨c + c', le_phi_bracket hc hc'⟩

theorem exists_phi_eq_coe {θ : Derivation k Ω Ω} (hθ : θ ∈ Derivations.boundedDerivations k Ω) (h0 : θ ≠ 0) :
    ∃ p : ℝ, derivationOrder θ = (p : EReal) := by
  obtain ⟨c, hc⟩ := mem_boundedDerivations_iff_exists_le_phi.mp hθ
  have hne : ∃ h, θ h ≠ 0 := by
    by_contra H
    exact h0 (Derivation.ext fun h => by by_contra hh; exact H ⟨h, hh⟩)
  obtain ⟨h, hh⟩ := hne
  have h0' : h ≠ 0 := by rintro rfl; simp at hh
  have hlt : derivationOrder θ < ⊤ := by
    unfold derivationOrder
    refine lt_of_le_of_lt (iInf_le_of_le h (iInf_le_of_le h0' le_rfl)) ?_
    rw [nu_eq_addValReal hh, nu_eq_addValReal h0', ← EReal.coe_sub]; exact EReal.coe_lt_top _
  induction hphi : derivationOrder θ using EReal.rec with
  | bot => rw [hphi] at hc; exact absurd hc (by simp)
  | coe p => exact ⟨p, rfl⟩
  | top => rw [hphi] at hlt; exact absurd hlt (lt_irrefl _)

end Phi

section VL

theorem mem_boundedDerivationsKilling_iff {L : IntermediateField k Ω} {θ : Derivation k Ω Ω} :
    θ ∈ boundedDerivationsKilling L ↔ θ ∈ Derivations.boundedDerivations k Ω ∧ ∀ a ∈ L, θ a = 0 := Iff.rfl

theorem boundedDerivationsKilling_anti {L L' : IntermediateField k Ω} (h : L ≤ L') : boundedDerivationsKilling L' ≤ boundedDerivationsKilling L :=
  fun _ hθ => ⟨hθ.1, fun a ha => hθ.2 a (h ha)⟩

theorem le_differentialVal_iff (L : IntermediateField k Ω) (ω : BoundedDifferentials L) (a : ℝ) :
    (a : EReal) ≤ differentialVal L ω ↔ ∀ θ : boundedDerivationsKilling L, θ ≠ 0 → ∀ p : ℝ, derivationOrder (θ : Derivation k Ω Ω) = p →
      ((a + p : ℝ) : EReal) ≤ addVal (ω θ) := by
  unfold differentialVal
  simp only [le_iInf_iff]
  constructor
  · intro H θ hθ p hp
    have := H θ hθ
    rw [hp, EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _))
      (Or.inl (EReal.coe_ne_top _)), ← EReal.coe_add] at this
    exact this
  · intro H θ hθ
    have hθ' : (θ : Derivation k Ω Ω) ≠ 0 := fun h => hθ (Subtype.ext h)
    obtain ⟨p, hp⟩ := exists_phi_eq_coe θ.2.1 hθ'
    rw [hp, EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _))
      (Or.inl (EReal.coe_ne_top _)), ← EReal.coe_add]
    exact H θ hθ p hp

theorem differentialVal_zero (L : IntermediateField k Ω) : differentialVal L (0 : BoundedDifferentials L) = ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]
  intro y
  have : ((y + 1 : ℝ) : EReal) ≤ differentialVal L 0 :=
    (le_differentialVal_iff L 0 (y + 1)).mpr (fun θ _ p _ => by simp [nu_zero_eq_top])
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) this

theorem ereal_le_of_forall_coe_le {x y : EReal} (h : ∀ a : ℝ, (a : EReal) ≤ x → (a : EReal) ≤ y) :
    x ≤ y := by
  by_contra hxy
  obtain ⟨z, hyz, hzx⟩ := EReal.exists_between_coe_real (not_le.mp hxy)
  exact absurd (h z hzx.le) (not_le.mpr hyz)

theorem differentialVal_neg (L : IntermediateField k Ω) (ω : BoundedDifferentials L) : differentialVal L (-ω) = differentialVal L ω := by
  simp only [differentialVal, LinearMap.neg_apply, nu_neg']

theorem differentialVal_add (L : IntermediateField k Ω) (ω ω' : BoundedDifferentials L) :
    min (differentialVal L ω) (differentialVal L ω') ≤ differentialVal L (ω + ω') := by
  show _ ≤ ⨅ θ : boundedDerivationsKilling L, ⨅ (_ : θ ≠ 0), addVal ((ω + ω') θ) - derivationOrder (θ : Derivation k Ω Ω)
  refine le_iInf₂ fun θ hθ => ?_
  have h1 : differentialVal L ω ≤ addVal (ω θ) - derivationOrder (θ : Derivation k Ω Ω) := iInf₂_le θ hθ
  have h2 : differentialVal L ω' ≤ addVal (ω' θ) - derivationOrder (θ : Derivation k Ω Ω) := iInf₂_le θ hθ
  have hm : Monotone (fun x : EReal => x - derivationOrder (θ : Derivation k Ω Ω)) :=
    fun x y h => EReal.sub_le_sub h le_rfl
  rw [LinearMap.add_apply]
  calc min (differentialVal L ω) (differentialVal L ω') ≤ min (addVal (ω θ) - derivationOrder (θ : Derivation k Ω Ω))
        (addVal (ω' θ) - derivationOrder (θ : Derivation k Ω Ω)) := min_le_min h1 h2
    _ = min (addVal (ω θ)) (addVal (ω' θ)) - derivationOrder (θ : Derivation k Ω Ω) := (hm.map_min).symm
    _ ≤ addVal (ω θ + ω' θ) - derivationOrder (θ : Derivation k Ω Ω) := EReal.sub_le_sub (nu_add' _ _) le_rfl

theorem differentialVal_sub (L : IntermediateField k Ω) (ω ω' : BoundedDifferentials L) :
    min (differentialVal L ω) (differentialVal L ω') ≤ differentialVal L (ω - ω') := by
  rw [sub_eq_add_neg, ← differentialVal_neg L ω']; exact differentialVal_add L ω (-ω')

theorem le_differentialVal_smul {L : IntermediateField k Ω} {ω : BoundedDifferentials L} {a : ℝ} {g : Ω} (hg : g ≠ 0)
    (h : (a : EReal) ≤ differentialVal L ω) : ((a + addValReal g : ℝ) : EReal) ≤ differentialVal L (g • ω) := by
  rw [le_differentialVal_iff] at h ⊢
  intro θ hθ p hp
  have h1 := h θ hθ p hp
  rw [LinearMap.smul_apply, smul_eq_mul, nu_mul', nu_eq_addValReal hg]
  have e : (a + addValReal g + p : ℝ) = addValReal g + (a + p) := by ring
  rw [e, EReal.coe_add]
  exact add_le_add le_rfl h1

theorem differentialVal_smul (L : IntermediateField k Ω) (ω : BoundedDifferentials L) {g : Ω} (hg : g ≠ 0) :
    differentialVal L (g • ω) = addVal g + differentialVal L ω := by
  rw [nu_eq_addValReal hg]
  apply le_antisymm
  · apply ereal_le_of_forall_coe_le
    intro a ha
    have h1 : ((a + addValReal g⁻¹ : ℝ) : EReal) ≤ differentialVal L (g⁻¹ • g • ω) := le_differentialVal_smul (inv_ne_zero hg) ha
    rw [smul_smul, inv_mul_cancel₀ hg, one_smul] at h1
    have e : addValReal g⁻¹ = - addValReal g := by simp [addValReal, norm_inv, Real.log_inv]
    rw [e] at h1
    have := add_le_add (le_refl ((addValReal g : ℝ) : EReal)) h1
    rwa [← EReal.coe_add, show addValReal g + (a + -addValReal g) = a by ring] at this
  · apply ereal_le_of_forall_coe_le
    intro a ha
    have h1 : ((a - addValReal g : ℝ) : EReal) ≤ differentialVal L ω := by
      rw [EReal.coe_sub, EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _))
        (Or.inl (EReal.coe_ne_top _)), add_comm]
      exact ha
    have := le_differentialVal_smul hg h1
    rwa [show a - addValReal g + addValReal g = a by ring] at this

def filtrationGe (L : IntermediateField k Ω) (l : ℝ) : AddSubgroup (BoundedDifferentials L) where
  carrier := {ω | (l : EReal) ≤ differentialVal L ω}
  zero_mem' := by show (l : EReal) ≤ differentialVal L 0; rw [differentialVal_zero]; exact le_top
  add_mem' := fun {a b} ha hb => le_trans (le_min ha hb) (differentialVal_add L a b)
  neg_mem' := fun {a} ha => by show (l : EReal) ≤ differentialVal L (-a); rw [differentialVal_neg]; exact ha

def filtrationGt (L : IntermediateField k Ω) (l : ℝ) : AddSubgroup (BoundedDifferentials L) where
  carrier := {ω | (l : EReal) < differentialVal L ω}
  zero_mem' := by show (l : EReal) < differentialVal L 0; rw [differentialVal_zero]; exact EReal.coe_lt_top l
  add_mem' := fun {a b} ha hb => lt_of_lt_of_le (lt_min ha hb) (differentialVal_add L a b)
  neg_mem' := fun {a} ha => by show (l : EReal) < differentialVal L (-a); rw [differentialVal_neg]; exact ha

abbrev GradedPiece (L : IntermediateField k Ω) (l : ℝ) : Type u :=
  ↥(filtrationGe L l) ⧸ (filtrationGt L l).addSubgroupOf (filtrationGe L l)

def gradedPieceMk {L : IntermediateField k Ω} {l : ℝ} {ω : BoundedDifferentials L} (h : (l : EReal) ≤ differentialVal L ω) : GradedPiece L l :=
  QuotientAddGroup.mk (⟨ω, h⟩ : filtrationGe L l)

theorem gradedPieceMk_eq_iff {L : IntermediateField k Ω} {l : ℝ} {ω ω' : BoundedDifferentials L}
    (h : (l : EReal) ≤ differentialVal L ω) (h' : (l : EReal) ≤ differentialVal L ω') :
    gradedPieceMk h = gradedPieceMk h' ↔ (l : EReal) < differentialVal L (ω - ω') := by
  unfold gradedPieceMk
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
  show (l : EReal) < differentialVal L (-ω + ω') ↔ _
  rw [show -ω + ω' = -(ω - ω') by abel, differentialVal_neg]

theorem gradedPieceMk_eq_zero_iff {L : IntermediateField k Ω} {l : ℝ} {ω : BoundedDifferentials L}
    (h : (l : EReal) ≤ differentialVal L ω) : gradedPieceMk h = 0 ↔ (l : EReal) < differentialVal L ω := by
  unfold gradedPieceMk
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
  rfl

end VL

section Res

def restrictForm (L L' : IntermediateField k Ω) : BoundedDifferentials L →ₗ[Ω] BoundedDifferentials L' := by
  classical exact if h : boundedDerivationsKilling L' ≤ boundedDerivationsKilling L then (Submodule.inclusion h).dualMap else 0

theorem restrictForm_eq_dualMap {L L' : IntermediateField k Ω} (h : boundedDerivationsKilling L' ≤ boundedDerivationsKilling L) :
    restrictForm L L' = (Submodule.inclusion h).dualMap := by
  unfold restrictForm; rw [dif_pos h]

theorem restrictForm_apply {L L' : IntermediateField k Ω} (h : L ≤ L') (ω : BoundedDifferentials L) (θ : boundedDerivationsKilling L') :
    restrictForm L L' ω θ = ω ⟨θ, boundedDerivationsKilling_anti h θ.2⟩ := by
  rw [restrictForm_eq_dualMap (boundedDerivationsKilling_anti h)]; rfl

theorem restrictForm_self (L : IntermediateField k Ω) (ω : BoundedDifferentials L) : restrictForm L L ω = ω := by
  ext θ; rw [restrictForm_apply le_rfl]

theorem restrictForm_boundedDifferential {L L' : IntermediateField k Ω} (h : L ≤ L') (x : Ω) :
    restrictForm L L' (boundedDifferential L x) = boundedDifferential L' x := by
  ext θ; rw [restrictForm_apply h]; rfl

theorem restrictForm_restrictForm {L L' L'' : IntermediateField k Ω} (h : L ≤ L') (h' : L' ≤ L'') (ω : BoundedDifferentials L) :
    restrictForm L' L'' (restrictForm L L' ω) = restrictForm L L'' ω := by
  ext θ; rw [restrictForm_apply h', restrictForm_apply h, restrictForm_apply (h.trans h')]

theorem boundedDifferential_eq_zero_of_mem {L : IntermediateField k Ω} {x : Ω} (hx : x ∈ L) : boundedDifferential L x = 0 := by
  ext θ; exact θ.2.2 x hx

def spanDifferentials (L M : IntermediateField k Ω) : Submodule Ω (BoundedDifferentials L) :=
  Submodule.span Ω (boundedDifferential L '' (M : Set Ω))

end Res

section Lie

theorem derivation_bracket_smul_right (E θ : Derivation k Ω Ω) (g : Ω) :
    ⁅E, g • θ⁆ = g • ⁅E, θ⁆ + E g • θ := by
  ext a
  simp only [Derivation.commutator_apply, Derivation.smul_apply, Derivation.add_apply, smul_eq_mul,
    Derivation.leibniz]
  ring

theorem bracket_mem_boundedDerivationsKilling {L : IntermediateField k Ω} {E : Derivation k Ω Ω} (hE : E ∈ Derivations.boundedDerivations k Ω)
    (hEL : ∀ a ∈ L, E a ∈ L) : ∀ θ ∈ boundedDerivationsKilling L, ⁅E, θ⁆ ∈ boundedDerivationsKilling L := fun θ hθ =>
  ⟨bracket_mem_boundedDerivations hE hθ.1, fun a ha => by
    rw [Derivation.commutator_apply, hθ.2 a ha, map_zero, hθ.2 _ (hEL a ha), sub_zero]⟩

def lieDerivativeFormula (L : IntermediateField k Ω) (E : Derivation k Ω Ω)
    (hE : ∀ θ ∈ boundedDerivationsKilling L, ⁅E, θ⁆ ∈ boundedDerivationsKilling L) (ω : BoundedDifferentials L) : BoundedDifferentials L where
  toFun θ := E (ω θ) - ω ⟨⁅E, (θ : Derivation k Ω Ω)⁆, hE θ θ.2⟩
  map_add' θ θ' := by
    have e : (⟨⁅E, ((θ + θ' : boundedDerivationsKilling L) : Derivation k Ω Ω)⁆, hE _ (θ + θ').2⟩ : boundedDerivationsKilling L) =
        ⟨⁅E, (θ : Derivation k Ω Ω)⁆, hE θ θ.2⟩ + ⟨⁅E, (θ' : Derivation k Ω Ω)⁆, hE θ' θ'.2⟩ :=
      Subtype.ext (by simp [lie_add])
    rw [e, map_add, map_add, map_add]; ring
  map_smul' g θ := by
    have e : (⟨⁅E, ((g • θ : boundedDerivationsKilling L) : Derivation k Ω Ω)⁆, hE _ (g • θ).2⟩ : boundedDerivationsKilling L) =
        g • ⟨⁅E, (θ : Derivation k Ω Ω)⁆, hE θ θ.2⟩ + E g • θ :=
      Subtype.ext (derivation_bracket_smul_right E θ g)
    rw [e]
    simp only [map_add, LinearMap.map_smul, smul_eq_mul, RingHom.id_apply, Derivation.leibniz]
    ring

def lieDerivative (L : IntermediateField k Ω) (E : Derivation k Ω Ω) (ω : BoundedDifferentials L) : BoundedDifferentials L := by
  classical exact if hE : ∀ θ ∈ boundedDerivationsKilling L, ⁅E, θ⁆ ∈ boundedDerivationsKilling L then lieDerivativeFormula L E hE ω else 0

theorem lieDerivative_apply {L : IntermediateField k Ω} {E : Derivation k Ω Ω} (hE : E ∈ Derivations.boundedDerivations k Ω)
    (hEL : ∀ a ∈ L, E a ∈ L) (ω : BoundedDifferentials L) (θ : boundedDerivationsKilling L) :
    lieDerivative L E ω θ = E (ω θ) - ω ⟨⁅E, (θ : Derivation k Ω Ω)⁆, bracket_mem_boundedDerivationsKilling hE hEL θ θ.2⟩ := by
  unfold lieDerivative; rw [dif_pos (bracket_mem_boundedDerivationsKilling hE hEL)]; rfl

theorem lieDerivative_boundedDifferential {L : IntermediateField k Ω} {E : Derivation k Ω Ω} (hE : E ∈ Derivations.boundedDerivations k Ω)
    (hEL : ∀ a ∈ L, E a ∈ L) (h : Ω) : lieDerivative L E (boundedDifferential L h) = boundedDifferential L (E h) := by
  ext θ
  rw [lieDerivative_apply hE hEL]
  show E (θ.1 h) - ⁅E, θ.1⁆ h = θ.1 (E h)
  rw [Derivation.commutator_apply]; ring

theorem lieDerivative_add {L : IntermediateField k Ω} {E : Derivation k Ω Ω} (hE : E ∈ Derivations.boundedDerivations k Ω)
    (hEL : ∀ a ∈ L, E a ∈ L) (ω ω' : BoundedDifferentials L) :
    lieDerivative L E (ω + ω') = lieDerivative L E ω + lieDerivative L E ω' := by
  ext θ
  simp only [lieDerivative_apply hE hEL, LinearMap.add_apply, map_add]; ring

theorem lieDerivative_smul {L : IntermediateField k Ω} {E : Derivation k Ω Ω} (hE : E ∈ Derivations.boundedDerivations k Ω)
    (hEL : ∀ a ∈ L, E a ∈ L) (g : Ω) (ω : BoundedDifferentials L) :
    lieDerivative L E (g • ω) = E g • ω + g • lieDerivative L E ω := by
  ext θ
  simp only [lieDerivative_apply hE hEL, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul,
    Derivation.leibniz]
  ring

theorem lieDerivative_smul_boundedDifferential {L : IntermediateField k Ω} {E : Derivation k Ω Ω} (hE : E ∈ Derivations.boundedDerivations k Ω)
    (hEL : ∀ a ∈ L, E a ∈ L) (g h : Ω) :
    lieDerivative L E (g • boundedDifferential L h) = E g • boundedDifferential L h + g • boundedDifferential L (E h) := by
  rw [lieDerivative_smul hE hEL, lieDerivative_boundedDifferential hE hEL]

theorem lieDerivative_add_derivation {L : IntermediateField k Ω} {E E' : Derivation k Ω Ω} (hE : E ∈ Derivations.boundedDerivations k Ω)
    (hEL : ∀ a ∈ L, E a ∈ L) (hE' : E' ∈ Derivations.boundedDerivations k Ω) (hEL' : ∀ a ∈ L, E' a ∈ L) (ω : BoundedDifferentials L) :
    lieDerivative L (E + E') ω = lieDerivative L E ω + lieDerivative L E' ω := by
  have h1 : E + E' ∈ Derivations.boundedDerivations k Ω := add_mem hE hE'
  have h2 : ∀ a ∈ L, (E + E') a ∈ L := fun a ha => by
    rw [Derivation.add_apply]; exact add_mem (hEL a ha) (hEL' a ha)
  ext θ
  rw [lieDerivative_apply h1 h2, LinearMap.add_apply, lieDerivative_apply hE hEL, lieDerivative_apply hE' hEL']
  have e : (⟨⁅E + E', (θ : Derivation k Ω Ω)⁆, bracket_mem_boundedDerivationsKilling h1 h2 θ θ.2⟩ : boundedDerivationsKilling L) =
      ⟨⁅E, (θ : Derivation k Ω Ω)⁆, bracket_mem_boundedDerivationsKilling hE hEL θ θ.2⟩ +
        ⟨⁅E', (θ : Derivation k Ω Ω)⁆, bracket_mem_boundedDerivationsKilling hE' hEL' θ θ.2⟩ :=
    Subtype.ext (by simp [add_lie])
  rw [e, map_add, Derivation.add_apply]; ring

theorem le_differentialVal_lieDerivative {L : IntermediateField k Ω} {E : Derivation k Ω Ω} (hE : E ∈ Derivations.boundedDerivations k Ω)
    (hEL : ∀ a ∈ L, E a ∈ L) {ω : BoundedDifferentials L} {a c : ℝ} (ha : (a : EReal) ≤ differentialVal L ω)
    (hc : (c : EReal) ≤ derivationOrder E) : ((a + c : ℝ) : EReal) ≤ differentialVal L (lieDerivative L E ω) := by
  rw [le_differentialVal_iff] at ha ⊢
  intro θ hθ p hp
  rw [lieDerivative_apply hE hEL]
  have hωθ := ha θ hθ p hp
  apply le_nu_sub
  · calc ((a + c + p : ℝ) : EReal) = (c : EReal) + ((a + p : ℝ) : EReal) := by
          rw [← EReal.coe_add]; congr 1; ring
      _ ≤ (c : EReal) + addVal (ω θ) := add_le_add le_rfl hωθ
      _ ≤ addVal (E (ω θ)) := le_nu_apply_of_le_phi hc _
  · by_cases hb : ⁅E, (θ : Derivation k Ω Ω)⁆ = 0
    · have : (⟨⁅E, (θ : Derivation k Ω Ω)⁆, bracket_mem_boundedDerivationsKilling hE hEL θ θ.2⟩ : boundedDerivationsKilling L) = 0 :=
        Subtype.ext hb
      rw [this, map_zero, nu_zero_eq_top]; exact le_top
    · have hb' : (⟨⁅E, (θ : Derivation k Ω Ω)⁆, bracket_mem_boundedDerivationsKilling hE hEL θ θ.2⟩ : boundedDerivationsKilling L) ≠ 0 :=
        fun h => hb (congrArg Subtype.val h)
      obtain ⟨p', hp'⟩ := exists_phi_eq_coe (bracket_mem_boundedDerivationsKilling hE hEL θ θ.2).1 hb
      have hcp : ((c + p : ℝ) : EReal) ≤ derivationOrder ⁅E, (θ : Derivation k Ω Ω)⁆ :=
        le_phi_bracket hc (le_of_eq hp.symm)
      rw [hp', EReal.coe_le_coe_iff] at hcp
      refine le_trans ?_ (ha _ hb' p' hp')
      exact EReal.coe_le_coe_iff.mpr (by linarith)

end Lie

theorem lieDerivative_facts (K : IntermediateField k Ω) (F : MonomialFrame K) : LieDerivativeOnForms K F := by
  intro L _ D' hD hDL
  refine ⟨bracket_mem_boundedDerivationsKilling hD hDL, lieDerivative L D', fun ω θ hθ => lieDerivative_apply hD hDL ω θ,
    lieDerivative_smul_boundedDifferential hD hDL, lieDerivative_add hD hDL, lieDerivative_smul hD hDL, fun ω => ?_⟩
  apply ereal_le_of_forall_coe_le
  intro b hb

  have hvne : differentialVal L ω ≠ ⊥ := by
    intro h; rw [h, EReal.bot_add] at hb; exact absurd hb (by simp)
  have hpne : derivationOrder D' ≠ ⊥ := by
    intro h; rw [h, EReal.add_bot] at hb; exact absurd hb (by simp)
  obtain ⟨c, hc⟩ := mem_boundedDerivations_iff_exists_le_phi.mp hD
  induction hv : differentialVal L ω using EReal.rec with
  | bot => exact absurd hv hvne
  | top =>

    have hpt : ∀ a : ℝ, (a : EReal) ≤ differentialVal L ω := fun a => by rw [hv]; exact le_top
    have := le_differentialVal_lieDerivative hD hDL (hpt (b - c)) hc
    rwa [show b - c + c = b by ring] at this
  | coe v =>
    rw [hv] at hb
    induction hp : derivationOrder D' using EReal.rec with
    | bot => exact absurd hp hpne
    | top =>
      have := le_differentialVal_lieDerivative hD hDL (le_of_eq hv.symm) (show ((b - v : ℝ) : EReal) ≤ derivationOrder D' by
        rw [hp]; exact le_top)
      rwa [show v + (b - v) = b by ring] at this
    | coe p =>
      rw [hp, ← EReal.coe_add, EReal.coe_le_coe_iff] at hb
      have := le_differentialVal_lieDerivative hD hDL (le_of_eq hv.symm) (le_of_eq hp.symm)
      exact le_trans (EReal.coe_le_coe_iff.mpr hb) this

def IsThickTowerPair {K : IntermediateField k Ω} (F : MonomialFrame K) (L L' : IntermediateField k Ω) : Prop :=
  ∃ T : BlockTower Ω, T.IsBlockTower F ∧ T.IsThick F ∧ ∃ j j' : ℕ, j ≤ j' ∧ j' ≤ T.numBlocks ∧ T.stageField F j = L ∧ T.stageField F j' = L'

def ContinuousExtensionMapsTo (K : IntermediateField k Ω) (σ : algClosureInCompletion K ≃ₐ[k] algClosureInCompletion K) (h h' : Ω) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a : algClosureInCompletion K, ‖h - a‖ < ε ∧ ‖h' - ((σ a : algClosureInCompletion K) : Ω)‖ < ε

structure DifferentialFormFacts (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop where

  valueGroup_facts : ValueGroupAndRankBounds K F

  residueField_monomial_facts : MonomialExpansionFacts K F

  henselization_completion_facts : HenselisationFixedFieldAveraging K

  breadth_facts : BreadthNotAttainedAndApproximation K F

  maxThickTower_facts : MaxThickTowerDerivationStructure K F

  differentialVal_seminorm : FormValuationIsUltrametric K F

  exists_maxThickTower : ExistsMaxThickTower K F

  thickTowerDerivation_dualBasis : ThickTowerDerivationDualBasis K F

  differentialVal_boundedDifferential_eq_breadth : FormValuationOfDifferentialEqBreadth K F

  restrictForm_surjective_facts : FormRestrictionSurjectiveKernelValuation K F

  orthogonal_of_independent_classes : FormsOrthogonalOfGradedIndependent K F

  tower_basic_facts : TowerFieldsBasicFacts K F

  boundedDifferential_mem_span_of_mem_relAlgClosureAdjoin : ∀ (N M : IntermediateField k Ω) (S : Set Ω) (h : Ω), h ∈ relAlgClosureAdjoin M S →
    boundedDifferential N h ∈ Submodule.span Ω (boundedDifferential N '' ((M : Set Ω) ∪ S))

section Consequences

variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem differentialVal_ne_bot_of_isMember (hO : DifferentialFormFacts K F) {L : IntermediateField k Ω} (hL : IsThickTowerMember F L)
    (ω : BoundedDifferentials L) : differentialVal L ω ≠ ⊥ := by
  intro h
  have := (hO.differentialVal_seminorm L hL).1 0 ω
  rw [zero_smul, differentialVal_zero, nu_zero_eq_top, h, EReal.add_bot] at this
  exact absurd this (by simp)

theorem restrictForm_surjective_ker_eq_spanDifferentials (hO : DifferentialFormFacts K F) {L L' : IntermediateField k Ω} (hp : IsThickTowerPair F L L') :
    Function.Surjective (restrictForm L L') ∧ LinearMap.ker (restrictForm L L') = spanDifferentials L L' ∧
      ∀ ω : BoundedDifferentials L, differentialVal L ω ≤ differentialVal L' (restrictForm L L' ω) := by
  obtain ⟨T, hT, hTh, j, j', hjj', hj', rfl, rfl⟩ := hp
  obtain ⟨hle, hs, hk, hv⟩ := hO.restrictForm_surjective_facts T hT hTh j j' hjj' hj'
  rw [restrictForm_eq_dualMap hle]
  exact ⟨hs, hk, fun ω => by rw [hv]; exact le_iSup₂_of_le ω rfl le_rfl⟩

end Consequences

end

end Foliation.Curves.Local.ThickTowers
