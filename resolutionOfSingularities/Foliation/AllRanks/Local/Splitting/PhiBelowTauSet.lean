import Foliation.AllRanks.Local.Splitting.TauSeminormAndSymmetry
import Foliation.AllRanks.Local.Splitting.UnconditionalSplittingStatements
import Foliation.Curves.Local.Derivations.LocalTheoryComplete
import Foliation.AllRanks.Local.LieAndTame.BoundedTraceFrameOfFinite

universe u

namespace Foliation.AllRanks.Local.Splitting

section

open Curves.Local.Derivations Curves.Local.ThickTowers GoodLocus Matrix

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

def PhiLtTau (F : MonomialFrame K) {A : AlgebroidData k Ω} {N₁ N₂ : AlgebroidModule A} (T₁ : TurrittinDecomp N₁) (T₂ : TurrittinDecomp N₂) (X : Fin A.ρ → Ω) : Prop :=
  A.anchorOrder X < tauSeminorm F T₁ T₂ X

section Hat
variable (A : AlgebroidData k Ω)

theorem anchor_add (X Y : Fin A.ρ → Ω) : A.anchor (X + Y) = A.anchor X + A.anchor Y := by
  simp only [AlgebroidData.anchor, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem anchor_smul (c : Ω) (X : Fin A.ρ → Ω) : A.anchor (c • X) = c • A.anchor X := by
  simp only [AlgebroidData.anchor, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

theorem anchor_zero : A.anchor 0 = 0 := by
  simp [AlgebroidData.anchor]

theorem anchor_sum {ι : Type*} (s : Finset ι) (W : ι → Fin A.ρ → Ω) :
    A.anchor (∑ i ∈ s, W i) = ∑ i ∈ s, A.anchor (W i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [anchor_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, anchor_add, ih]

end Hat

section Phi

theorem maxThickTowerDerivationStructure_of_std (hStd : IsStandardFramedSetup K F) : MaxThickTowerDerivationStructure K F :=
  (allStatements_of_std K F hStd).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem henselisationFixedFieldAveraging_of_std (hStd : IsStandardFramedSetup K F) : HenselisationFixedFieldAveraging K :=
  (allStatements_of_std K F hStd).2.2.2.2.2.2.2.2.2.2.2.1

theorem nu_add_phi_le_phi_smul (h15 : MaxThickTowerDerivationStructure K F) (c : Ω) (θ : Derivation k Ω Ω) : addVal c + derivationOrder θ ≤ derivationOrder (c • θ) := by
  by_cases hc : c = 0
  · subst hc; rw [zero_smul, phi_zero_eq_top]; exact le_top
  · rw [phi_smul_of_maxThickTowerDerivationStructure h15 θ hc]

theorem lt_phi_finset_sum (h15 : MaxThickTowerDerivationStructure K F) {ι : Type*} (s : Finset ι) (θ : ι → Derivation k Ω Ω) {b : EReal}
    (hb : b ≠ ⊤) (h : ∀ i ∈ s, b < derivationOrder (θ i)) : b < derivationOrder (∑ i ∈ s, θ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, phi_zero_eq_top]; exact lt_top_iff_ne_top.2 hb
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_lt_of_le (lt_min (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))) (min_phi_le_phi_add_of_maxThickTowerDerivationStructure h15 _ _)

theorem phi_neg_eq (h15 : MaxThickTowerDerivationStructure K F) (θ : Derivation k Ω Ω) : derivationOrder (-θ) = derivationOrder θ := by
  have := phi_smul_of_maxThickTowerDerivationStructure h15 θ (h := (-1 : Ω)) (neg_ne_zero.2 one_ne_zero)
  have hn : addVal (-1 : Ω) = 0 := by simp [addVal]
  rw [neg_one_smul, hn, zero_add] at this
  exact this

theorem phi_add_of_lt (h15 : MaxThickTowerDerivationStructure K F) {θ θ' : Derivation k Ω Ω} (hlt : derivationOrder θ < derivationOrder θ') :
    derivationOrder (θ + θ') = derivationOrder θ := by
  have h1 : min (derivationOrder θ) (derivationOrder θ') ≤ derivationOrder (θ + θ') := min_phi_le_phi_add_of_maxThickTowerDerivationStructure h15 _ _
  rw [min_eq_left hlt.le] at h1
  have h2 : min (derivationOrder (θ + θ')) (derivationOrder (-θ')) ≤ derivationOrder (θ + θ' + -θ') := min_phi_le_phi_add_of_maxThickTowerDerivationStructure h15 _ _
  rw [add_neg_cancel_right, phi_neg_eq h15] at h2
  refine le_antisymm ?_ h1
  rcases min_le_iff.1 h2 with h | h
  · exact h
  · exact absurd (lt_of_lt_of_le hlt h) (lt_irrefl _)

end Phi

section Tau

variable {A : AlgebroidData k Ω} {N₁ N₂ : AlgebroidModule A} (T₁ : TurrittinDecomp N₁) (T₂ : TurrittinDecomp N₂)

theorem tauSeminorm_ultra_homog_val (hStd : IsStandardFramedSetup K F) (hA : A.IsLieRinehart) :
    (∀ X Y : Fin A.ρ → Ω, min (tauSeminorm F T₁ T₂ X) (tauSeminorm F T₁ T₂ Y) ≤ tauSeminorm F T₁ T₂ (X + Y)) ∧
    (∀ (c : Ω) (X : Fin A.ρ → Ω), tauSeminorm F T₁ T₂ (c • X) = addVal c + tauSeminorm F T₁ T₂ X) ∧
    (∀ X : Fin A.ρ → Ω, tauSeminorm F T₁ T₂ X = ⊤ ∨ ∃ g ∈ divisibleValueGroup K, tauSeminorm F T₁ T₂ X = ((g : ℝ) : EReal)) :=
  tauSeminorm_properties K F hStd A N₁ N₂ T₁ T₂ hA

theorem tauSeminorm_ne_bot (hStd : IsStandardFramedSetup K F) (hA : A.IsLieRinehart) (X : Fin A.ρ → Ω) : tauSeminorm F T₁ T₂ X ≠ ⊥ := by
  rcases (tauSeminorm_ultra_homog_val T₁ T₂ hStd hA).2.2 X with h | ⟨g, -, h⟩ <;> rw [h]
  · exact top_ne_bot
  · exact EReal.coe_ne_bot g

theorem tauSeminorm_zero (hStd : IsStandardFramedSetup K F) (hA : A.IsLieRinehart) : tauSeminorm F T₁ T₂ 0 = ⊤ := by
  have := (tauSeminorm_ultra_homog_val T₁ T₂ hStd hA).2.1 0 0
  rw [zero_smul] at this
  have hn : addVal (0 : Ω) = ⊤ := by simp [addVal]
  rw [this, hn, EReal.top_add_of_ne_bot (tauSeminorm_ne_bot T₁ T₂ hStd hA 0)]

theorem lt_tauSeminorm_sum (hStd : IsStandardFramedSetup K F) (hA : A.IsLieRinehart) {ι : Type*} (s : Finset ι) (W : ι → Fin A.ρ → Ω)
    {b : EReal} (hb : b ≠ ⊤) (h : ∀ i ∈ s, b < tauSeminorm F T₁ T₂ (W i)) : b < tauSeminorm F T₁ T₂ (∑ i ∈ s, W i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, tauSeminorm_zero T₁ T₂ hStd hA]; exact lt_top_iff_ne_top.2 hb
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_lt_of_le (lt_min (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))) ((tauSeminorm_ultra_homog_val T₁ T₂ hStd hA).1 _ _)

theorem tauSeminorm_le_smul (hStd : IsStandardFramedSetup K F) (hA : A.IsLieRinehart) {c : Ω} (hc : 0 ≤ addVal c) (Y : Fin A.ρ → Ω) :
    tauSeminorm F T₁ T₂ Y ≤ tauSeminorm F T₁ T₂ (c • Y) := by
  rw [(tauSeminorm_ultra_homog_val T₁ T₂ hStd hA).2.1]
  have := add_le_add_left hc (tauSeminorm F T₁ T₂ Y)
  rwa [zero_add] at this

theorem lt_tauSeminorm_linear_finLinearCombination (hStd : IsStandardFramedSetup K F) (hA : A.IsLieRinehart) {ι : Type*} (s : Finset ι) (c : ι → Ω)
    (Y : ι → Fin A.ρ → Ω) {b : EReal} (hb : b ≠ ⊤) (hc : ∀ i ∈ s, 0 ≤ addVal (c i))
    (h : ∀ i ∈ s, b < tauSeminorm F T₁ T₂ (Y i)) : b < tauSeminorm F T₁ T₂ (∑ i ∈ s, c i • Y i) :=
  lt_tauSeminorm_sum T₁ T₂ hStd hA s _ hb fun i hi =>
    lt_of_lt_of_le (h i hi) (tauSeminorm_le_smul T₁ T₂ hStd hA (hc i hi) _)

end Tau

section Us

variable {A : AlgebroidData k Ω} {N₁ N₂ : AlgebroidModule A} (T₁ : TurrittinDecomp N₁) (T₂ : TurrittinDecomp N₂)

theorem anchorOrder_ne_bot (hA : A.IsLieRinehart) (X : Fin A.ρ → Ω) : A.anchorOrder X ≠ ⊥ :=
  phi_ne_bot_of_boundedDerivations (algebroid_anchor_mem_boundedDerivations A hA X)

theorem anchorOrder_ne_top_of_phiLtTau {X : Fin A.ρ → Ω} (hX : PhiLtTau F T₁ T₂ X) : A.anchorOrder X ≠ ⊤ :=
  ne_top_of_lt hX

theorem phiLtTau_smul (hStd : IsStandardFramedSetup K F) (hA : A.IsLieRinehart) {c : Ω} (hc : c ≠ 0) {X : Fin A.ρ → Ω}
    (hX : PhiLtTau F T₁ T₂ X) : PhiLtTau F T₁ T₂ (c • X) := by
  have h15 := maxThickTowerDerivationStructure_of_std hStd
  unfold PhiLtTau AlgebroidData.anchorOrder at *
  rw [anchor_smul, phi_smul_of_maxThickTowerDerivationStructure h15 _ hc, (tauSeminorm_ultra_homog_val T₁ T₂ hStd hA).2.1]
  have hn : addVal c = ((addValReal c : ℝ) : EReal) := by simp [addVal, hc, addValReal]
  rw [hn]
  exact EReal.add_lt_add_left_coe hX _

theorem phiLtTau_add (hStd : IsStandardFramedSetup K F) (hA : A.IsLieRinehart) {X Y : Fin A.ρ → Ω} (hX : PhiLtTau F T₁ T₂ X)
    (hφ : A.anchorOrder X < A.anchorOrder Y) (hτ : A.anchorOrder X < tauSeminorm F T₁ T₂ Y) : PhiLtTau F T₁ T₂ (X + Y) := by
  have h15 := maxThickTowerDerivationStructure_of_std hStd
  unfold PhiLtTau at *
  have e : A.anchorOrder (X + Y) = A.anchorOrder X := by
    unfold AlgebroidData.anchorOrder at *; rw [anchor_add]; exact phi_add_of_lt h15 hφ
  rw [e]
  exact lt_of_lt_of_le (lt_min hX hτ) ((tauSeminorm_ultra_homog_val T₁ T₂ hStd hA).1 _ _)

theorem vec_eq_sum_single {ρ : ℕ} (Y : Fin ρ → Ω) : Y = ∑ j, Y j • (Pi.single j 1 : Fin ρ → Ω) := by
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

theorem exists_norm_lt_lt_nu_add {r : ℝ} {m : EReal} (hm : m ≠ ⊥) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : Ω, ‖y‖ < δ → (r : EReal) < addVal y + m := by
  induction m using EReal.rec with
  | bot => exact absurd rfl hm
  | top =>
    refine ⟨1, one_pos, fun y _ => ?_⟩
    have : addVal y ≠ ⊥ := by unfold addVal; split_ifs <;> simp
    rw [EReal.add_top_of_ne_bot this]; exact EReal.coe_lt_top r
  | coe μ =>
    refine ⟨Real.exp (μ - r), Real.exp_pos _, fun y hy => ?_⟩
    by_cases hy0 : y = 0
    · subst hy0
      have hn : addVal (0 : Ω) = ⊤ := by simp [addVal]
      rw [hn, EReal.top_add_of_ne_bot (EReal.coe_ne_bot μ)]; exact EReal.coe_lt_top r
    · have hn : addVal y = ((-Real.log ‖y‖ : ℝ) : EReal) := by simp [addVal, hy0]
      rw [hn, ← EReal.coe_add, EReal.coe_lt_coe_iff]
      have hpos : 0 < ‖y‖ := norm_pos_iff.2 hy0
      have := (Real.log_lt_iff_lt_exp hpos).2 hy
      linarith

theorem exists_uniform_norm_lt_lt_nu_add {ρ : ℕ} {r : ℝ} (m : Fin ρ → EReal) (hm : ∀ j, m j ≠ ⊥) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j, ∀ y : Ω, ‖y‖ < δ → (r : EReal) < addVal y + m j := by
  choose δ hδ hδ' using fun j => exists_norm_lt_lt_nu_add (Ω := Ω) (r := r) (hm j)
  rcases isEmpty_or_nonempty (Fin ρ) with hι | hι
  · exact ⟨1, one_pos, fun j => (IsEmpty.false j).elim⟩
  obtain ⟨j₀, hj₀⟩ := Finite.exists_min δ
  exact ⟨δ j₀, hδ j₀, fun j y hy => hδ' j y (lt_of_lt_of_le hy (hj₀ j))⟩

theorem phiLtTau_open (hStd : IsStandardFramedSetup K F) (hA : A.IsLieRinehart) {X : Fin A.ρ → Ω} (hX : PhiLtTau F T₁ T₂ X) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Y : Fin A.ρ → Ω, (∀ j, ‖Y j‖ < δ) → PhiLtTau F T₁ T₂ (X + Y) := by
  have h15 := maxThickTowerDerivationStructure_of_std hStd
  have hpt : A.anchorOrder X ≠ ⊤ := anchorOrder_ne_top_of_phiLtTau T₁ T₂ hX
  have hpb : A.anchorOrder X ≠ ⊥ := anchorOrder_ne_bot hA X
  set r := (A.anchorOrder X).toReal
  have hpr : A.anchorOrder X = (r : EReal) := (EReal.coe_toReal hpt hpb).symm
  let m : Fin A.ρ → EReal := fun j => min (derivationOrder (A.basisAnchor j)) (tauSeminorm F T₁ T₂ (Pi.single j 1))
  have hm : ∀ j, m j ≠ ⊥ := fun j => by
    simp only [m, ne_eq, min_eq_bot, not_or]
    exact ⟨phi_ne_bot_of_boundedDerivations (phiLtTau_open.DD_sub_mem hA j), tauSeminorm_ne_bot T₁ T₂ hStd hA _⟩
  obtain ⟨δ, hδ, hδ'⟩ := exists_uniform_norm_lt_lt_nu_add (Ω := Ω) (r := r) m hm
  refine ⟨δ, hδ, fun Y hY => phiLtTau_add T₁ T₂ hStd hA hX ?_ ?_⟩
  · show A.anchorOrder X < derivationOrder (A.anchor Y)
    rw [hpr]
    unfold AlgebroidData.anchor
    refine lt_phi_finset_sum h15 _ _ (EReal.coe_ne_top r) fun j _ => ?_
    exact lt_of_lt_of_le (lt_of_lt_of_le (hδ' j (Y j) (hY j)) (add_le_add_right (min_le_left _ _) _))
      (nu_add_phi_le_phi_smul h15 _ _)
  · rw [hpr, vec_eq_sum_single Y]
    refine lt_tauSeminorm_sum T₁ T₂ hStd hA _ _ (EReal.coe_ne_top r) fun j _ => ?_
    rw [(tauSeminorm_ultra_homog_val T₁ T₂ hStd hA).2.1]
    exact lt_of_lt_of_le (hδ' j (Y j) (hY j)) (add_le_add_right (min_le_right _ _) _)
where
  DD_sub_mem (hA : A.IsLieRinehart) (j : Fin A.ρ) : A.basisAnchor j ∈ Curves.Local.Derivations.boundedDerivations k Ω := hA.basisAnchor_mem j

theorem exists_phiLtTau_summand (hStd : IsStandardFramedSetup K F) {ι : Type*} (s : Finset ι) (W : ι → Fin A.ρ → Ω) {X : Fin A.ρ → Ω}
    (hX : PhiLtTau F T₁ T₂ X) (hsum : X = ∑ i ∈ s, W i) (hW : ∀ i ∈ s, A.anchorOrder X < tauSeminorm F T₁ T₂ (W i)) :
    ∃ i ∈ s, PhiLtTau F T₁ T₂ (W i) := by
  have h15 := maxThickTowerDerivationStructure_of_std hStd
  by_contra hne
  push Not at hne
  have hlt : ∀ i ∈ s, A.anchorOrder X < derivationOrder (A.anchor (W i)) := fun i hi =>
    lt_of_lt_of_le (hW i hi) (not_lt.1 (hne i hi))
  have := lt_phi_finset_sum h15 s (fun i => A.anchor (W i)) (anchorOrder_ne_top_of_phiLtTau T₁ T₂ hX) hlt
  rw [← anchor_sum, ← hsum] at this
  exact lt_irrefl _ this

theorem phiLtTau_symmetry_act (hStd : IsStandardFramedSetup K F) (hA : A.IsLieRinehart) (hN₁ : N₁.IsFlat) (hN₂ : N₂.IsFlat) (hT₁ : T₁.IsTurrittin F)
    (hT₂ : T₂.IsTurrittin F) (S : AlgebroidSymmetry N₁ N₂) (hS : S.IsSymmetry F) {X : Fin A.ρ → Ω} (hX : PhiLtTau F T₁ T₂ X) :
    PhiLtTau F T₁ T₂ (S.actAlgebroid X) := by
  have ha := bothConnMatricesAboveAnchorOrder_iff_anchorOrder_lt_tauSeminorm K F hStd A N₁ N₂ T₁ T₂ hA hN₁ hN₂ hT₁ hT₂
  have hc := bothConnMatricesAboveAnchorOrder_iff_symmetry_act K F hStd A N₁ N₂ S hA hS
  exact (ha _).1 ((hc X).1 ((ha X).2 hX))

theorem anchorOrder_lt_tauSeminorm_symmetry_act (hStd : IsStandardFramedSetup K F) (hA : A.IsLieRinehart) (hN₁ : N₁.IsFlat) (hN₂ : N₂.IsFlat) (hT₁ : T₁.IsTurrittin F)
    (hT₂ : T₂.IsTurrittin F) (S : AlgebroidSymmetry N₁ N₂) (hS : S.IsSymmetry F) {X : Fin A.ρ → Ω} (hX : PhiLtTau F T₁ T₂ X) :
    A.anchorOrder X < tauSeminorm F T₁ T₂ (S.actAlgebroid X) := by
  have := phiLtTau_symmetry_act T₁ T₂ hStd hA hN₁ hN₂ hT₁ hT₂ S hS hX
  unfold PhiLtTau at this
  rwa [hS.anchorOrder_act X] at this

end Us

end

end Foliation.AllRanks.Local.Splitting
