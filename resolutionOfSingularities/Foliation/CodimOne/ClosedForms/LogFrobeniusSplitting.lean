import Mathlib
import Foliation.CodimOne.ClosedForms.LogFrobeniusCommutingBasis

universe u v w

open MvPowerSeries Foliation.CodimOne.PowerSeries

namespace Foliation.CodimOne.ClosedForms.LogFrobenius

noncomputable section

section Ext

variable {K : Type u} [Field K] {σ : Type v} [Fintype σ] [DecidableEq σ] {B : Finset σ} {c a : ℕ}
variable (Ψ : MvPowerSeries σ K ≃ₐ[K] MvPowerSeries ((B ⊕ Fin c) ⊕ Fin a) K)

def restrictDerivation (Y : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) :
    Derivation K (MvPowerSeries (B ⊕ Fin c) K) (MvPowerSeries (B ⊕ Fin c) K) where
  toLinearMap := (killCompl (Function.Embedding.inl : (B ⊕ Fin c) ↪ (B ⊕ Fin c) ⊕ Fin a)).toLinearMap ∘ₗ
    Ψ.toLinearMap ∘ₗ Y.toLinearMap ∘ₗ (straighteningInclusionAlgHom Ψ).toLinearMap
  map_one_eq_zero' := by simp
  leibniz' p q := by
    show killCompl (Function.Embedding.inl : (B ⊕ Fin c) ↪ (B ⊕ Fin c) ⊕ Fin a) (Ψ (Y (straighteningInclusionAlgHom Ψ (p * q)))) =
      p • killCompl (Function.Embedding.inl : (B ⊕ Fin c) ↪ (B ⊕ Fin c) ⊕ Fin a) (Ψ (Y (straighteningInclusionAlgHom Ψ q))) +
      q • killCompl (Function.Embedding.inl : (B ⊕ Fin c) ↪ (B ⊕ Fin c) ⊕ Fin a) (Ψ (Y (straighteningInclusionAlgHom Ψ p)))
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_add, map_add, map_mul,
      map_mul, map_mul, map_mul, ← straighteningInclusion_eq_straighteningInclusionAlgHom, ← straighteningInclusion_eq_straighteningInclusionAlgHom, killCompl_equiv_apply_straighteningInclusion, killCompl_equiv_apply_straighteningInclusion]

theorem restrictDerivation_apply (Y : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) (g : MvPowerSeries (B ⊕ Fin c) K) :
    restrictDerivation Ψ Y g =
      killCompl (Function.Embedding.inl : (B ⊕ Fin c) ↪ (B ⊕ Fin c) ⊕ Fin a) (Ψ (Y (straighteningInclusion Ψ g))) := by
  rw [straighteningInclusion_eq_straighteningInclusionAlgHom]; rfl

variable {Ψ}

theorem isCoeffwiseExtension_unique {Y1 : Derivation K (MvPowerSeries (B ⊕ Fin c) K) (MvPowerSeries (B ⊕ Fin c) K)}
    {Y Y' : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)} (h : IsCoeffwiseExtension Ψ Y1 Y) (h' : IsCoeffwiseExtension Ψ Y1 Y') :
    Y = Y' :=
  sub_eq_zero.mp (derivation_eq_zero_of_kills_adjoinedVariable_straighteningInclusion Ψ (Y - Y') (fun t => by rw [Derivation.sub_apply, h.1, h'.1, sub_self])
    (fun j => by rw [Derivation.sub_apply, h.2, h'.2, sub_self]))

theorem isCoeffwiseExtension_inj {Y1 Y1' : Derivation K (MvPowerSeries (B ⊕ Fin c) K) (MvPowerSeries (B ⊕ Fin c) K)}
    {Y : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)} (h : IsCoeffwiseExtension Ψ Y1 Y) (h' : IsCoeffwiseExtension Ψ Y1' Y) :
    Y1 = Y1' :=
  Derivation.ext fun g => straighteningInclusion_injective Ψ (by rw [← h.2, ← h'.2])

theorem isCoeffwiseExtension_sum {ι : Type*} [Fintype ι]
    {Y1 : ι → Derivation K (MvPowerSeries (B ⊕ Fin c) K) (MvPowerSeries (B ⊕ Fin c) K)}
    {Y : ι → Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)} (h : ∀ k, IsCoeffwiseExtension Ψ (Y1 k) (Y k))
    (g : ι → MvPowerSeries (B ⊕ Fin c) K) :
    IsCoeffwiseExtension Ψ (∑ k, g k • Y1 k) (∑ k, straighteningInclusion Ψ (g k) • Y k) := by
  refine ⟨fun t => ?_, fun a => ?_⟩
  · rw [sum_smul_derivation_apply]; simp [(h _).1 t]
  · rw [sum_smul_derivation_apply, sum_smul_derivation_apply, straighteningInclusion_eq_straighteningInclusionAlgHom Ψ (∑ k, _), map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(h k).2, map_mul, ← straighteningInclusion_eq_straighteningInclusionAlgHom, ← straighteningInclusion_eq_straighteningInclusionAlgHom]

theorem isCoeffwiseExtension_lie {Y1 Y1' : Derivation K (MvPowerSeries (B ⊕ Fin c) K) (MvPowerSeries (B ⊕ Fin c) K)}
    {Y Y' : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)} (h : IsCoeffwiseExtension Ψ Y1 Y) (h' : IsCoeffwiseExtension Ψ Y1' Y') :
    IsCoeffwiseExtension Ψ ⁅Y1, Y1'⁆ ⁅Y, Y'⁆ := by
  refine ⟨fun t => ?_, fun a => ?_⟩
  · rw [Derivation.commutator_apply, h.1, h'.1, map_zero, map_zero, sub_zero]
  · rw [Derivation.commutator_apply, Derivation.commutator_apply, h.2, h'.2, h.2, h'.2, straighteningInclusion_eq_straighteningInclusionAlgHom,
      straighteningInclusion_eq_straighteningInclusionAlgHom, straighteningInclusion_eq_straighteningInclusionAlgHom, map_sub]

theorem isCoeffwiseExtension_restrictDerivation (Y : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) (hYw : ∀ t, Y (adjoinedVariable Ψ t) = 0)
    (hY : ∀ g, ∃ h, Y (straighteningInclusion Ψ g) = straighteningInclusion Ψ h) : IsCoeffwiseExtension Ψ (restrictDerivation Ψ Y) Y := by
  refine ⟨hYw, fun g => ?_⟩
  obtain ⟨h, hh⟩ := hY g
  rw [restrictDerivation_apply, hh, killCompl_equiv_apply_straighteningInclusion]

end Ext

section Main

def extendableSubmodule {K : Type u} [Field K] {σ : Type v} [Fintype σ] [DecidableEq σ] {B : Finset σ} {c a : ℕ}
    (Ψ : MvPowerSeries σ K ≃ₐ[K] MvPowerSeries ((B ⊕ Fin c) ⊕ Fin a) K)
    (TT : Submodule (MvPowerSeries σ K) (Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))) :
    Submodule (MvPowerSeries (B ⊕ Fin c) K)
      (Derivation K (MvPowerSeries (B ⊕ Fin c) K) (MvPowerSeries (B ⊕ Fin c) K)) where
  carrier := {Y1 | ∃ Y ∈ TT, IsCoeffwiseExtension Ψ Y1 Y}
  add_mem' := by
    rintro Y1 Y1' ⟨Y, hY, h⟩ ⟨Y', hY', h'⟩
    refine ⟨Y + Y', TT.add_mem hY hY', fun t => ?_, fun g => ?_⟩
    · rw [Derivation.add_apply, h.1, h'.1, add_zero]
    · rw [Derivation.add_apply, Derivation.add_apply, h.2, h'.2, straighteningInclusion_eq_straighteningInclusionAlgHom, straighteningInclusion_eq_straighteningInclusionAlgHom, straighteningInclusion_eq_straighteningInclusionAlgHom,
        map_add]
  zero_mem' := ⟨0, TT.zero_mem, fun t => by simp, fun g => by simp [straighteningInclusion_eq_straighteningInclusionAlgHom]⟩
  smul_mem' := by
    rintro a Y1 ⟨Y, hY, h⟩
    refine ⟨straighteningInclusion Ψ a • Y, TT.smul_mem _ hY, fun t => ?_, fun g => ?_⟩
    · rw [Derivation.smul_apply, h.1, smul_zero]
    · rw [Derivation.smul_apply, Derivation.smul_apply, h.2, smul_eq_mul, smul_eq_mul, straighteningInclusion_eq_straighteningInclusionAlgHom,
        straighteningInclusion_eq_straighteningInclusionAlgHom, straighteningInclusion_eq_straighteningInclusionAlgHom, map_mul]

theorem exists_straightening_extendableSubmodule {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] {σ : Type v} [Fintype σ] [DecidableEq σ]
    {B : Finset σ} {TT : Submodule (MvPowerSeries σ K) (Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))}
    {ρ : ℕ} (hTT : IsFreeInvolutiveLogModule K B TT ρ) {D : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)} (hD : D ∈ TT)
    {w : MvPowerSeries σ K} (hw : w ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K)) (hDw : D w = 1) :
    ∃ (c : ℕ) (Ψ : MvPowerSeries σ K ≃ₐ[K] MvPowerSeries ((B ⊕ Fin c) ⊕ Fin 1) K),
        Ψ w = X (Sum.inr 0) ∧
        (∀ b : B, Ψ (taylorProjection K D w (X (b : σ))) = X (Sum.inl (Sum.inl b)) ∧
          ∃ e : MvPowerSeries σ K, IsUnit e ∧ taylorProjection K D w (X (b : σ)) = e * X (b : σ)) ∧
        (∃ v : Fin c → MvPowerSeries σ K, ∀ t, Ψ (taylorProjection K D w (v t)) = X (Sum.inl (Sum.inr t))) ∧
        (∀ f, D f = 0 ↔ ∃ g, f = straighteningInclusion Ψ g) ∧
        (∀ f, Ψ (D f) = MvPowerSeries.pderiv (R := K) (Sum.inr 0) (Ψ f)) ∧
        IsFreeInvolutiveLogModule K (standardBoundary B c) (extendableSubmodule Ψ TT) (ρ - 1) ∧
        (∀ Y1 ∈ extendableSubmodule Ψ TT, ∀ Y, IsCoeffwiseExtension Ψ Y1 Y → Y ∈ TT) ∧
        (∀ Y ∈ TT, Y w = 0 → ⁅D, Y⁆ = 0 → ∃ Y1 ∈ extendableSubmodule Ψ TT, IsCoeffwiseExtension Ψ Y1 Y) ∧
        {Y | Y ∈ TT ∧ Y w = 0} =
          (Submodule.span (MvPowerSeries σ K) {Y | ∃ Y1 ∈ extendableSubmodule Ψ TT, IsCoeffwiseExtension Ψ Y1 Y} : Set _) ∧
        TT = Submodule.span (MvPowerSeries σ K) (insert D {Y | ∃ Y1 ∈ extendableSubmodule Ψ TT, IsCoeffwiseExtension Ψ Y1 Y}) := by
  obtain ⟨c, Ψ, hΨw, hΨb, hΨv, hΨD⟩ := exists_straightening_of_apply_eq_one hTT hD hw hDw
  obtain ⟨r, hρ, Z, hZ, hZex, hZun⟩ := exists_commuting_basis_killing_var hTT hD hw hDw
  have hwv : adjoinedVariable Ψ 0 = w := by rw [adjoinedVariable, AlgEquiv.symm_apply_eq, hΨw]
  have hker := apply_eq_zero_iff_exists_straighteningInclusion Ψ D hΨD
  have hDinc : ∀ g, D (straighteningInclusion Ψ g) = 0 := fun g => (hker _).mpr ⟨g, rfl⟩
  have hcomm : ∀ Y : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K), Y w = 0 → ⁅D, Y⁆ = 0 →
      IsCoeffwiseExtension Ψ (restrictDerivation Ψ Y) Y := fun Y hYw hDY =>
    isCoeffwiseExtension_restrictDerivation Y (fun t => by rw [Fin.fin_one_eq_zero t, hwv]; exact hYw) (fun g => (hker _).mp (by
      have := congrArg (fun E : Derivation K _ _ => E (straighteningInclusion Ψ g)) hDY
      simp only [Derivation.commutator_apply, Derivation.zero_apply, hDinc, map_zero, sub_zero] at this
      exact this))
  have hZext : ∀ k, IsCoeffwiseExtension Ψ (restrictDerivation Ψ (Z k)) (Z k) := fun k => hcomm (Z k) (hZ k).2.1 (hZ k).2.2
  have hextmem : ∀ Y1 ∈ extendableSubmodule Ψ TT, ∀ Y, IsCoeffwiseExtension Ψ Y1 Y → Y ∈ TT := by
    rintro Y1 ⟨Y', hY', h'⟩ Y h
    rw [isCoeffwiseExtension_unique h h']; exact hY'
  have hlie : ∀ h : Fin r → MvPowerSeries σ K, ⁅D, ∑ k, h k • Z k⁆ = ∑ k, D (h k) • Z k := by
    intro h
    refine Derivation.ext fun f => ?_
    rw [Derivation.commutator_apply, sum_smul_derivation_apply, sum_smul_derivation_apply, sum_smul_derivation_apply, map_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := congrArg (fun E : Derivation K _ _ => E f) (hZ k).2.2
    simp only [Derivation.commutator_apply, Derivation.zero_apply] at this
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    linear_combination (h k) * this
  have hTTw : ∀ Y ∈ Submodule.span (MvPowerSeries σ K) {Y | ∃ Y1 ∈ extendableSubmodule Ψ TT, IsCoeffwiseExtension Ψ Y1 Y},
      Y ∈ TT ∧ Y w = 0 := by
    intro Y hY
    induction hY using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨Y1, hY1, hx⟩ := hx
      exact ⟨hextmem Y1 hY1 x hx, by rw [← hwv]; exact hx.1 0⟩
    | zero => exact ⟨TT.zero_mem, by simp⟩
    | add x y _ _ hx hy => exact ⟨TT.add_mem hx.1 hy.1, by rw [Derivation.add_apply, hx.2, hy.2, add_zero]⟩
    | smul a x _ hx => exact ⟨TT.smul_mem a hx.1, by rw [Derivation.smul_apply, hx.2, smul_zero]⟩
  have hspanw : ∀ Y ∈ TT, Y w = 0 →
      Y ∈ Submodule.span (MvPowerSeries σ K) {Y | ∃ Y1 ∈ extendableSubmodule Ψ TT, IsCoeffwiseExtension Ψ Y1 Y} := by
    intro Y hY hYw
    obtain ⟨h, rfl⟩ := hZex Y hY hYw
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨restrictDerivation Ψ (Z k), ⟨Z k, (hZ k).1, hZext k⟩, hZext k⟩)
  refine ⟨c, Ψ, hΨw, hΨb, hΨv, hker, hΨD, ?_, hextmem, ?_, ?_, ?_⟩
  · subst hρ
    rw [Nat.add_sub_cancel]
    unfold IsFreeInvolutiveLogModule IsBasisOfDerivationSubmodule
    refine ⟨?_, ⟨fun k => restrictDerivation Ψ (Z k), fun k => ⟨Z k, (hZ k).1, hZext k⟩, ?_⟩, ?_⟩
    · intro Y1 hY1
      obtain ⟨Y, hY, hext⟩ := hY1
      intro i
      obtain ⟨b, -, hb⟩ := Finset.mem_map.mp i.2
      have hi : (i : B ⊕ Fin c) = Sum.inl b := hb.symm
      show Y1 (X (i : B ⊕ Fin c)) ∈ Ideal.span {(X (i : B ⊕ Fin c) : MvPowerSeries (B ⊕ Fin c) K)}
      rw [hi]
      obtain ⟨hb1, e, he, hPhi⟩ := hΨb b
      have hinc : straighteningInclusion Ψ (X (Sum.inl b)) = taylorProjection K D w (X (b : σ)) := by
        rw [straighteningInclusion_X, AlgEquiv.symm_apply_eq, hb1]
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp ((hTT.1 hY) b)
      obtain ⟨eu, rfl⟩ := he
      have hY1e : straighteningInclusion Ψ (Y1 (X (Sum.inl b))) =
          straighteningInclusion Ψ (X (Sum.inl b)) * (↑eu⁻¹ * (↑eu * q + Y ↑eu)) := by
        rw [← hext.2, hinc, hPhi, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ← hq]
        have := Units.inv_mul eu
        linear_combination (-((X (b : σ) : MvPowerSeries σ K) * (↑eu * q + Y ↑eu))) * this
      have := congrArg (fun a => killCompl (Function.Embedding.inl : (B ⊕ Fin c) ↪ (B ⊕ Fin c) ⊕ Fin 1) (Ψ a)) hY1e
      simp only [map_mul, killCompl_equiv_apply_straighteningInclusion] at this
      exact Ideal.mem_span_singleton'.mpr ⟨_, by rw [this, mul_comm]⟩
    · intro Y1 hY1
      obtain ⟨Y, hY, hext⟩ := hY1
      have hYw : Y w = 0 := by rw [← hwv]; exact hext.1 0
      obtain ⟨h, rfl⟩ := hZex Y hY hYw
      have hDY : ⁅D, ∑ k, h k • Z k⁆ = 0 := derivation_eq_zero_of_kills_adjoinedVariable_straighteningInclusion Ψ _
        (fun t => by rw [Fin.fin_one_eq_zero t, Derivation.commutator_apply, hwv, hYw, hDw, map_zero,
          Derivation.map_one_eq_zero, sub_zero])
        (fun j => by rw [Derivation.commutator_apply, hext.2, hDinc, hDinc, map_zero, sub_zero])
      rw [hlie] at hDY
      have hDh : ∀ k, D (h k) = 0 := by
        have := hZun (fun k => D (h k)) 0 (by rw [hDY]; simp)
        exact fun k => congrFun this k
      choose g hg using fun k => (hker (h k)).mp (hDh k)
      have hYeq : ∑ k, h k • Z k = ∑ k, straighteningInclusion Ψ (g k) • Z k := Finset.sum_congr rfl fun k _ => by rw [hg k]
      have hext' : IsCoeffwiseExtension Ψ Y1 (∑ k, straighteningInclusion Ψ (g k) • Z k) := by rw [← hYeq]; exact hext
      refine ⟨g, isCoeffwiseExtension_inj hext' (isCoeffwiseExtension_sum hZext g), fun cc hcc => ?_⟩
      have h1 : IsCoeffwiseExtension Ψ Y1 (∑ k, straighteningInclusion Ψ (cc k) • Z k) := by rw [hcc]; exact isCoeffwiseExtension_sum hZext cc
      have h3 := hZun _ _ (isCoeffwiseExtension_unique h1 hext')
      funext k
      exact straighteningInclusion_injective Ψ (congrFun h3 k)
    · rintro Y1 ⟨Y, hY, h⟩ Y1' ⟨Y', hY', h'⟩
      exact ⟨⁅Y, Y'⁆, hTT.2.2 _ hY _ hY', isCoeffwiseExtension_lie h h'⟩
  · intro Y hY hYw hDY
    exact ⟨restrictDerivation Ψ Y, ⟨Y, hY, hcomm Y hYw hDY⟩, hcomm Y hYw hDY⟩
  · ext Y
    exact ⟨fun ⟨hY, hYw⟩ => hspanw Y hY hYw, fun hm => hTTw Y hm⟩
  · apply le_antisymm
    · intro Y hY
      have hm := hspanw (Y - Y w • D) (TT.sub_mem hY (TT.smul_mem _ hD))
        (by rw [Derivation.sub_apply, Derivation.smul_apply, hDw, smul_eq_mul, _root_.mul_one, sub_self])
      have : Y = Y w • D + (Y - Y w • D) := by abel
      rw [this]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.span_mono (Set.subset_insert _ _) hm)
    · rw [Submodule.span_le]
      rintro Y (rfl | ⟨Y1, hY1, h⟩)
      · exact hD
      · exact hextmem Y1 hY1 Y h

theorem isFreeInvolutiveLogModule_split_one_variable : StraightenModuleAlongTransverse.{u, v} := by
  intro K _ _ _ σ _ _ B TT ρ hTT D hD w hw hDw
  obtain ⟨c, Ψ, h⟩ := exists_straightening_extendableSubmodule hTT hD hw hDw
  exact ⟨c, Ψ, extendableSubmodule Ψ TT, h⟩

end Main

end

end Foliation.CodimOne.ClosedForms.LogFrobenius
