import Mathlib
import Foliation.CodimOne.ClosedForms.LogFrobeniusComposite

universe u v w

open MvPowerSeries Foliation.CodimOne.PowerSeries

namespace Foliation.CodimOne.ClosedForms.LogFrobenius

noncomputable section

def HasIteratedStraightening (K : Type u) [Field K] (σ : Type v) [Fintype σ] [DecidableEq σ] (B : Finset σ)
    (TT : Submodule (MvPowerSeries σ K) (Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))) (ρ : ℕ) : Prop :=
    ∃ (c a : ℕ) (Ψ : MvPowerSeries σ K ≃ₐ[K] MvPowerSeries ((B ⊕ Fin c) ⊕ Fin a) K)
      (TT' : Submodule (MvPowerSeries (B ⊕ Fin c) K)
        (Derivation K (MvPowerSeries (B ⊕ Fin c) K) (MvPowerSeries (B ⊕ Fin c) K))),
      a ≤ ρ ∧
      (∀ b : B, ∃ e : MvPowerSeries ((B ⊕ Fin c) ⊕ Fin a) K,
        IsUnit e ∧ Ψ (X (b : σ)) = e * X (Sum.inl (Sum.inl b))) ∧
      IsFreeInvolutiveLogModule K (standardBoundary B c) TT' (ρ - a) ∧
      (∀ Y ∈ TT', ∀ f, Y f ∈ IsLocalRing.maximalIdeal (MvPowerSeries (B ⊕ Fin c) K)) ∧
      ∃ Ds : Fin a → Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K),
        (∀ t f, Ψ (Ds t f) = MvPowerSeries.pderiv (R := K) (Sum.inr t) (Ψ f)) ∧ (∀ t, Ds t ∈ TT) ∧
        (∀ Y1 ∈ TT', ∀ Y, IsCoeffwiseExtension Ψ Y1 Y → Y ∈ TT) ∧
        {Y | Y ∈ TT ∧ ∀ t, Y (adjoinedVariable Ψ t) = 0} =
          (Submodule.span (MvPowerSeries σ K) {Y | ∃ Y1 ∈ TT', IsCoeffwiseExtension Ψ Y1 Y} : Set _) ∧
        TT = Submodule.span (MvPowerSeries σ K) (Set.range Ds ∪ {Y | ∃ Y1 ∈ TT', IsCoeffwiseExtension Ψ Y1 Y})

section Base

variable {K : Type u} [Field K] [CharZero K] {σ : Type v} [Fintype σ] [DecidableEq σ]

def boundaryFirstEquiv (B : Finset σ) : σ ≃ (B ⊕ Fin (Fintype.card {j : σ // j ∉ B})) :=
  (Equiv.sumCompl (fun j => j ∈ B)).symm.trans (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin _))

theorem boundaryFirstEquiv_coe_boundary (B : Finset σ) (b : B) : boundaryFirstEquiv B (b : σ) = Sum.inl b := by
  simp [boundaryFirstEquiv, Equiv.sumCompl_symm_apply_of_pos b.2]

theorem boundaryFirstEquiv_symm_inl (B : Finset σ) (b : B) : (boundaryFirstEquiv B).symm (Sum.inl b) = (b : σ) := by
  rw [Equiv.symm_apply_eq, boundaryFirstEquiv_coe_boundary]

theorem hasIteratedStraightening_of_apply_mem_maximalIdeal {B : Finset σ}
    {TT : Submodule (MvPowerSeries σ K) (Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))} {ρ : ℕ}
    (hTT : IsFreeInvolutiveLogModule K B TT ρ) (hM : ∀ Y ∈ TT, ∀ f, Y f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K)) :
    HasIteratedStraightening K σ B TT ρ := by
  set c := Fintype.card {j : σ // j ∉ B}
  set φ : MvPowerSeries σ K ≃ₐ[K] MvPowerSeries (B ⊕ Fin c) K := renameEquiv K (boundaryFirstEquiv B) with hφ
  set Ψ0 : MvPowerSeries σ K ≃ₐ[K] MvPowerSeries ((B ⊕ Fin c) ⊕ Fin 0) K :=
    φ.trans (renameEquiv K (Equiv.sumEmpty (B ⊕ Fin c) (Fin 0)).symm) with hΨ0
  have hincR : ∀ g, straighteningInclusion Ψ0 g = φ.symm g := by
    intro g
    have h := Foliation.CodimOne.PowerSeries.algHom_ext_of_eq_on_X ((renameEquiv K (Equiv.sumEmpty (B ⊕ Fin c) (Fin 0)).symm).symm.toAlgHom.comp
      (rename (Function.Embedding.inl : (B ⊕ Fin c) ↪ (B ⊕ Fin c) ⊕ Fin 0))) (AlgHom.id K _) (fun j => by
        show (renameEquiv K (Equiv.sumEmpty (B ⊕ Fin c) (Fin 0)).symm).symm
          (rename (Function.Embedding.inl : (B ⊕ Fin c) ↪ (B ⊕ Fin c) ⊕ Fin 0) (X j)) = X j
        rw [rename_X, renameEquiv_symm_X]
        simp)
    have := congrArg (fun F => F g) h
    simp only [AlgHom.comp_apply, AlgHom.id_apply] at this
    rw [straighteningInclusion, hΨ0, AlgEquiv.symm_trans_apply, extendVariables_eq_rename]
    exact congrArg φ.symm this
  have hext : ∀ Y1 Y, IsCoeffwiseExtension Ψ0 Y1 Y ↔ Y = transportDerivation φ.symm Y1 := by
    intro Y1 Y
    constructor
    · intro h
      refine sub_eq_zero.mp (derivation_eq_zero_of_kills_adjoinedVariable_straighteningInclusion Ψ0 _ (fun t => t.elim0) (fun j => ?_))
      rw [Derivation.sub_apply, h.2, hincR, hincR, transportDerivation_apply, AlgEquiv.symm_symm, AlgEquiv.apply_symm_apply,
        sub_self]
    · rintro rfl
      refine ⟨fun t => t.elim0, fun g => ?_⟩
      rw [hincR, hincR, transportDerivation_apply, AlgEquiv.symm_symm, AlgEquiv.apply_symm_apply]
  have hmem7 : ∀ Y1 ∈ transportSubmodule φ TT, ∀ Y, IsCoeffwiseExtension Ψ0 Y1 Y → Y ∈ TT := by
    intro Y1 hY1 Y h
    rw [(hext Y1 Y).mp h]; exact hY1
  have hTTsub : ∀ Y ∈ TT, Y ∈ Submodule.span (MvPowerSeries σ K)
      {Y | ∃ Y1 ∈ transportSubmodule φ TT, IsCoeffwiseExtension Ψ0 Y1 Y} := fun Y hY =>
    Submodule.subset_span ⟨transportDerivation φ Y, transportDerivation_mem_transportSubmodule φ hY, (hext _ _).mpr (transportDerivation_symm_transportDerivation φ Y).symm⟩
  have hspanle : Submodule.span (MvPowerSeries σ K) {Y | ∃ Y1 ∈ transportSubmodule φ TT, IsCoeffwiseExtension Ψ0 Y1 Y} ≤ TT :=
    Submodule.span_le.mpr fun Y ⟨Y1, hY1, h⟩ => hmem7 Y1 hY1 Y h
  refine ⟨c, 0, Ψ0, transportSubmodule φ TT, Nat.zero_le _, fun b => ⟨1, isUnit_one, ?_⟩, ?_, transportSubmodule_apply_mem_maximalIdeal φ hM,
    fun t => t.elim0, fun t => t.elim0, fun t => t.elim0, hmem7, ?_, ?_⟩
  · rw [_root_.one_mul, hΨ0, AlgEquiv.trans_apply]
    show rename _ (rename _ (X (b : σ))) = _
    rw [rename_X, rename_X, boundaryFirstEquiv_coe_boundary]
    simp
  · rw [Nat.sub_zero]
    refine isFreeInvolutiveLogModule_transportSubmodule φ hTT fun j => ⟨standardBoundaryEquivBoundary B c j, ?_⟩
    rw [hφ, renameEquiv_symm_X, coe_eq_inl_standardBoundaryEquivBoundary j, boundaryFirstEquiv_symm_inl]
  · ext Y
    exact ⟨fun ⟨hY, _⟩ => hTTsub Y hY, fun hY => ⟨hspanle hY, fun t => t.elim0⟩⟩
  · apply le_antisymm
    · intro Y hY
      exact Submodule.span_mono Set.subset_union_right (hTTsub Y hY)
    · rw [Submodule.span_le]
      rintro Y (⟨t, -⟩ | ⟨Y1, hY1, h⟩)
      · exact t.elim0
      · exact hmem7 Y1 hY1 Y h

end Base

section Step

variable {K : Type u} [Field K] [CharZero K] {σ : Type v} [Fintype σ] [DecidableEq σ] {B : Finset σ} {c a : ℕ}
  {Ψ : MvPowerSeries σ K ≃ₐ[K] MvPowerSeries ((B ⊕ Fin c) ⊕ Fin a) K}

theorem isCoeffwiseExtension_add {Y1 Y1' : Derivation K (MvPowerSeries (B ⊕ Fin c) K) (MvPowerSeries (B ⊕ Fin c) K)}
    {Y Y' : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)} (h : IsCoeffwiseExtension Ψ Y1 Y) (h' : IsCoeffwiseExtension Ψ Y1' Y') :
    IsCoeffwiseExtension Ψ (Y1 + Y1') (Y + Y') :=
  ⟨fun t => by rw [Derivation.add_apply, h.1, h'.1, add_zero], fun g => by
    rw [Derivation.add_apply, Derivation.add_apply, h.2, h'.2, straighteningInclusion_eq_straighteningInclusionAlgHom, straighteningInclusion_eq_straighteningInclusionAlgHom, straighteningInclusion_eq_straighteningInclusionAlgHom,
      map_add]⟩

theorem isCoeffwiseExtension_zero : IsCoeffwiseExtension Ψ 0 0 := ⟨fun t => by simp, fun g => by simp [straighteningInclusion_eq_straighteningInclusionAlgHom]⟩

theorem isCoeffwiseExtension_smul (g0 : MvPowerSeries (B ⊕ Fin c) K)
    {Y1 : Derivation K (MvPowerSeries (B ⊕ Fin c) K) (MvPowerSeries (B ⊕ Fin c) K)}
    {Y : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)} (h : IsCoeffwiseExtension Ψ Y1 Y) :
    IsCoeffwiseExtension Ψ (g0 • Y1) (straighteningInclusion Ψ g0 • Y) :=
  ⟨fun t => by rw [Derivation.smul_apply, h.1, smul_zero], fun g => by
    rw [Derivation.smul_apply, Derivation.smul_apply, h.2, smul_eq_mul, smul_eq_mul, straighteningInclusion_eq_straighteningInclusionAlgHom, straighteningInclusion_eq_straighteningInclusionAlgHom,
      straighteningInclusion_eq_straighteningInclusionAlgHom, map_mul]⟩

end Step

section Ind

variable {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] {σ : Type v} [Fintype σ] [DecidableEq σ]

theorem hasIteratedStraightening_of_apply_not_mem_maximalIdeal {B : Finset σ}
    {TT : Submodule (MvPowerSeries σ K) (Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))} {ρ : ℕ}
    (hTT : IsFreeInvolutiveLogModule K B TT ρ) {Y0 : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)} (hY0 : Y0 ∈ TT)
    {f0 : MvPowerSeries σ K} (hf0 : Y0 f0 ∉ IsLocalRing.maximalIdeal (MvPowerSeries σ K))
    (ih : ∀ (σ' : Type v) [Fintype σ'] [DecidableEq σ'] (B' : Finset σ')
      (TT' : Submodule (MvPowerSeries σ' K) (Derivation K (MvPowerSeries σ' K) (MvPowerSeries σ' K))),
      IsFreeInvolutiveLogModule K B' TT' (ρ - 1) → HasIteratedStraightening K σ' B' TT' (ρ - 1)) :
    HasIteratedStraightening K σ B TT ρ := by
  set w : MvPowerSeries σ K := f0 - C (constantCoeff f0) with hwdef
  have hw : w ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) := PowerSeries.mem_maximalIdeal_of_constantCoeff_eq_zero _ (by simp [hwdef])
  have hY0w : Y0 w = Y0 f0 := by
    rw [hwdef, map_sub]
    have : Y0 (C (constantCoeff f0)) = 0 := Y0.map_algebraMap _
    rw [this, sub_zero]
  have hu : IsUnit (Y0 w) := by
    rw [hY0w]; by_contra h; exact hf0 ((IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr h))
  obtain ⟨u, hu'⟩ := hu
  set D := ((u⁻¹ : (MvPowerSeries σ K)ˣ) : MvPowerSeries σ K) • Y0 with hDdef
  have hD : D ∈ TT := TT.smul_mem _ hY0
  have hDw : D w = 1 := by rw [hDdef, Derivation.smul_apply, smul_eq_mul, ← hu', Units.inv_mul]
  obtain ⟨r, hρ, -⟩ := exists_commuting_basis_killing_var hTT hD hw hDw
  obtain ⟨c1, Ψ1, hΨw, hΨb, -, hker, hΨD, hfree1, hext1, -, hspan1, -⟩ := exists_straightening_extendableSubmodule hTT hD hw hDw
  obtain ⟨c2, a2, Ψ2, TT2, ha2, hb2, hfree2, hmax2, Ds2, hDs2, hDs2mem, hext2, hspan2, hspan2'⟩ :=
    ih (B ⊕ Fin c1) (standardBoundary B c1) (extendableSubmodule Ψ1 TT) hfree1
  have hwv1 : adjoinedVariable Ψ1 0 = w := by rw [adjoinedVariable, AlgEquiv.symm_apply_eq, hΨw]
  have hb1 : ∀ b : B, ∃ e, IsUnit e ∧ Ψ1 (X (b : σ)) = e * X (Sum.inl (Sum.inl b)) := by
    intro b
    obtain ⟨hb, e, he, hPhi⟩ := hΨb b
    obtain ⟨eu, rfl⟩ := he
    refine ⟨Ψ1 ↑eu⁻¹, (Units.isUnit _).map Ψ1, ?_⟩
    have : (X (b : σ) : MvPowerSeries σ K) = ↑eu⁻¹ * taylorProjection K D w (X (b : σ)) := by
      rw [hPhi, ← _root_.mul_assoc, Units.inv_mul, _root_.one_mul]
    rw [this, map_mul, hb]
  set ρ0 : MvPowerSeries (standardBoundary B c1 ⊕ Fin c2) K ≃ₐ[K] MvPowerSeries (B ⊕ Fin c2) K :=
    renameEquiv K (standardBoundaryRenameEquiv B c1 c2) with hρ0
  set Ψ := compositeStraightening Ψ1 Ψ2 with hΨ
  have hDs2mem' : ∀ t, ∃ Y ∈ TT, IsCoeffwiseExtension Ψ1 (Ds2 t) Y := hDs2mem
  choose Ext hExtTT hExtIs using hDs2mem'
  set Ds : Fin (a2 + 1) → Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K) :=
    Fin.addCases (motive := fun _ => Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) Ext (fun _ => D)
    with hDsdef
  have hDs_cast : ∀ t, Ds (Fin.castAdd 1 t) = Ext t := fun t => Fin.addCases_left t
  have hDs_nat : ∀ t, Ds (Fin.natAdd a2 t) = D := fun t => Fin.addCases_right t
  have hDinc : ∀ g, D (straighteningInclusion Ψ1 g) = 0 := fun g => (hker _).mpr ⟨g, rfl⟩
  have hcn : ∀ (t : Fin a2) (t' : Fin 1), Fin.natAdd a2 t' ≠ Fin.castAdd 1 t := by
    intro t t' h
    have h1 := congrArg Fin.val h
    have h2 := t.isLt
    simp at h1
    omega
  have hDs2w : ∀ t t', Ds2 t (adjoinedVariable Ψ2 t') = if t' = t then 1 else 0 := by
    intro t t'
    apply Ψ2.injective
    rw [hDs2, adjoinedVariable, AlgEquiv.apply_symm_apply]
    by_cases h : t' = t
    · subst h; rw [if_pos rfl, map_one, pderiv_X_self]
    · rw [if_neg h, map_zero, pderiv_X_of_ne (by simpa using h)]
  have hDs2inc : ∀ t g, Ds2 t (straighteningInclusion Ψ2 g) = 0 := by
    intro t g
    apply Ψ2.injective
    rw [hDs2, equiv_apply_straighteningInclusion, pderiv_inr_extendVariables, map_zero]
  have hDsw : ∀ s s', Ds s (adjoinedVariable Ψ s') = if s' = s then 1 else 0 := by
    intro s s'
    induction s using Fin.addCases with
    | left t =>
      rw [hDs_cast]
      induction s' using Fin.addCases with
      | left t' =>
        rw [hΨ, adjoinedVariable_compositeStraightening_castAdd, (hExtIs t).2, hDs2w]
        by_cases h : t' = t
        · subst h; simp [straighteningInclusion_eq_straighteningInclusionAlgHom]
        · rw [if_neg h, if_neg (fun h' => h (Fin.castAdd_inj.mp h')), straighteningInclusion_eq_straighteningInclusionAlgHom, map_zero]
      | right t' => rw [hΨ, adjoinedVariable_compositeStraightening_natAdd, (hExtIs t).1, if_neg (hcn t t')]
    | right t =>
      rw [hDs_nat]
      induction s' using Fin.addCases with
      | left t' => rw [hΨ, adjoinedVariable_compositeStraightening_castAdd, hDinc, if_neg (fun h => hcn t' t h.symm)]
      | right t' =>
        rw [hΨ, adjoinedVariable_compositeStraightening_natAdd, hwv1, hDw, if_pos (by rw [Fin.fin_one_eq_zero t, Fin.fin_one_eq_zero t'])]
  have hDsinc : ∀ s j, Ds s (straighteningInclusion Ψ (X j)) = 0 := by
    intro s j
    rw [hΨ, straighteningInclusion_compositeStraightening]
    induction s using Fin.addCases with
    | left t => rw [hDs_cast, (hExtIs t).2, hDs2inc, straighteningInclusion_eq_straighteningInclusionAlgHom, map_zero]
    | right t => rw [hDs_nat, hDinc]
  have hDsTT : ∀ s, Ds s ∈ TT := by
    intro s
    induction s using Fin.addCases with
    | left t => rw [hDs_cast]; exact hExtTT t
    | right t => rw [hDs_nat]; exact hD
  have h7 : ∀ Y1 ∈ transportSubmodule ρ0 TT2, ∀ Y, IsCoeffwiseExtension Ψ Y1 Y → Y ∈ TT := by
    intro Y1 hY1 Y h
    obtain ⟨h1, h2⟩ := isCoeffwiseExtension_restrictDerivation_of_compositeStraightening Ψ1 Ψ2 D hΨD h
    exact hext1 _ (hext2 _ hY1 _ h2) Y h1
  have hW : ∀ Y ∈ Submodule.span (MvPowerSeries σ K) {Y | ∃ Y1 ∈ transportSubmodule ρ0 TT2, IsCoeffwiseExtension Ψ Y1 Y},
      Y ∈ TT ∧ ∀ s, Y (adjoinedVariable Ψ s) = 0 := by
    intro Y hY
    induction hY using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨Y1, hY1, hx⟩ := hx
      exact ⟨h7 Y1 hY1 x hx, hx.1⟩
    | zero => exact ⟨TT.zero_mem, fun s => by simp⟩
    | add x y _ _ hx hy =>
      exact ⟨TT.add_mem hx.1 hy.1, fun s => by rw [Derivation.add_apply, hx.2, hy.2, add_zero]⟩
    | smul a x _ hx => exact ⟨TT.smul_mem a hx.1, fun s => by rw [Derivation.smul_apply, hx.2, smul_zero]⟩
  set S := Submodule.span (MvPowerSeries σ K) (Set.range Ds ∪ {Y | ∃ Y1 ∈ transportSubmodule ρ0 TT2, IsCoeffwiseExtension Ψ Y1 Y})
    with hS
  have hclaim : ∀ Y1 ∈ extendableSubmodule Ψ1 TT, ∀ Y, IsCoeffwiseExtension Ψ1 Y1 Y → Y ∈ S := by
    intro Y1 hY1
    have hY1' := hY1
    rw [hspan2'] at hY1'
    induction hY1' using Submodule.span_induction with
    | mem x hx =>
      intro Y h
      rcases hx with ⟨t, rfl⟩ | ⟨Y2, hY2, hx⟩
      · rw [isCoeffwiseExtension_unique h (hExtIs t), ← hDs_cast]
        exact Submodule.subset_span (Or.inl ⟨_, rfl⟩)
      · refine Submodule.subset_span (Or.inr ⟨transportDerivation ρ0 Y2, transportDerivation_mem_transportSubmodule ρ0 hY2,
          isCoeffwiseExtension_compositeStraightening Ψ1 Ψ2 h ?_⟩)
        rw [transportDerivation_symm_transportDerivation]; exact hx
    | zero =>
      intro Y h
      rw [isCoeffwiseExtension_unique h isCoeffwiseExtension_zero]; exact S.zero_mem
    | add x y hx hy ihx ihy =>
      intro Y h
      have hx' : x ∈ extendableSubmodule Ψ1 TT := by rw [hspan2']; exact hx
      have hy' : y ∈ extendableSubmodule Ψ1 TT := by rw [hspan2']; exact hy
      obtain ⟨Yx, -, hYx⟩ := hx'
      obtain ⟨Yy, -, hYy⟩ := hy'
      rw [isCoeffwiseExtension_unique h (isCoeffwiseExtension_add hYx hYy)]
      exact S.add_mem (ihx (by rw [hspan2']; exact hx) Yx hYx) (ihy (by rw [hspan2']; exact hy) Yy hYy)
    | smul a x hx ihx =>
      intro Y h
      have hx' : x ∈ extendableSubmodule Ψ1 TT := by rw [hspan2']; exact hx
      obtain ⟨Yx, -, hYx⟩ := hx'
      rw [isCoeffwiseExtension_unique h (isCoeffwiseExtension_smul a hYx)]
      exact S.smul_mem _ (ihx (by rw [hspan2']; exact hx) Yx hYx)
  have h8 : {Y | Y ∈ TT ∧ ∀ s, Y (adjoinedVariable Ψ s) = 0} =
      (Submodule.span (MvPowerSeries σ K) {Y | ∃ Y1 ∈ transportSubmodule ρ0 TT2, IsCoeffwiseExtension Ψ Y1 Y} : Set _) := by
    ext Y
    refine ⟨fun ⟨hY, hYw⟩ => ?_, fun hY => hW Y hY⟩
    have hYw1 : Y w = 0 := by rw [← hwv1, ← adjoinedVariable_compositeStraightening_natAdd Ψ1 Ψ2 0]; exact hYw _
    have hYspan : Y ∈ Submodule.span (MvPowerSeries σ K) {Y | ∃ Y1 ∈ extendableSubmodule Ψ1 TT, IsCoeffwiseExtension Ψ1 Y1 Y} := by
      have : Y ∈ {Y | Y ∈ TT ∧ Y w = 0} := ⟨hY, hYw1⟩
      rw [hspan1] at this; exact this
    have hYS : Y ∈ S := by
      refine (Submodule.span_le.mpr ?_) hYspan
      intro Z hZ
      obtain ⟨Y1, hY1, h⟩ := hZ
      exact hclaim Y1 hY1 Z h
    rw [hS, Submodule.span_union, Submodule.mem_sup] at hYS
    obtain ⟨p, hp, q, hq, hpq⟩ := hYS
    obtain ⟨cf, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hp
    have hq' := hW q hq
    have hcf : cf = 0 := by
      funext s'
      have h1 : (∑ s, cf s • Ds s) (adjoinedVariable Ψ s') = 0 := by
        have := congrArg (fun E : Derivation K _ _ => E (adjoinedVariable Ψ s')) hpq
        simp only [Derivation.add_apply, hq'.2, add_zero] at this
        rw [this]; exact hYw s'
      rw [sum_smul_derivation_apply] at h1
      simp only [hDsw, mul_ite, _root_.mul_one, MulZeroClass.mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h1
      exact h1
    rw [← hpq, hcf]
    simpa using hq
  have h9 : TT = S := by
    apply le_antisymm
    · intro Y hY
      have hY'mem : Y - ∑ s, Y (adjoinedVariable Ψ s) • Ds s ∈ TT :=
        TT.sub_mem hY (Submodule.sum_mem _ fun s _ => TT.smul_mem _ (hDsTT s))
      have hY'w : ∀ s', (Y - ∑ s, Y (adjoinedVariable Ψ s) • Ds s) (adjoinedVariable Ψ s') = 0 := by
        intro s'
        rw [Derivation.sub_apply, sum_smul_derivation_apply]
        simp only [hDsw, mul_ite, _root_.mul_one, MulZeroClass.mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, sub_self]
      have hY'S : Y - ∑ s, Y (adjoinedVariable Ψ s) • Ds s ∈
          Submodule.span (MvPowerSeries σ K) {Y | ∃ Y1 ∈ transportSubmodule ρ0 TT2, IsCoeffwiseExtension Ψ Y1 Y} := by
        have : Y - ∑ s, Y (adjoinedVariable Ψ s) • Ds s ∈ {Y | Y ∈ TT ∧ ∀ s, Y (adjoinedVariable Ψ s) = 0} := ⟨hY'mem, hY'w⟩
        rw [h8] at this; exact this
      have : Y = (Y - ∑ s, Y (adjoinedVariable Ψ s) • Ds s) + ∑ s, Y (adjoinedVariable Ψ s) • Ds s := by abel
      rw [this]
      exact S.add_mem (Submodule.span_mono Set.subset_union_right hY'S)
        (Submodule.sum_mem _ fun s _ => S.smul_mem _ (Submodule.subset_span (Or.inl ⟨s, rfl⟩)))
    · rw [hS, Submodule.span_le]
      rintro Y (⟨s, rfl⟩ | ⟨Y1, hY1, h⟩)
      · exact hDsTT s
      · exact h7 Y1 hY1 Y h
  refine ⟨c2, a2 + 1, Ψ, transportSubmodule ρ0 TT2, by omega, compositeStraightening_X_boundary Ψ1 Ψ2 hb1 hb2, ?_, transportSubmodule_apply_mem_maximalIdeal ρ0 hmax2, Ds,
    fun s f => eq_pderiv_of_apply_adjoinedVariable_of_kills_straighteningInclusion Ψ (Ds s) s (hDsw s) (hDsinc s) f, hDsTT, h7, h8, h9⟩
  rw [show ρ - (a2 + 1) = ρ - 1 - a2 by omega]
  refine isFreeInvolutiveLogModule_transportSubmodule ρ0 hfree2 fun j => ⟨(standardBoundaryEquivBoundary (standardBoundary B c1) c2).symm ((standardBoundaryEquivBoundary B c1).symm (standardBoundaryEquivBoundary B c2 j)), ?_⟩
  rw [hρ0, renameEquiv_symm_X, standardBoundaryEquivBoundary_symm_coe]
  conv_lhs => rw [coe_eq_inl_standardBoundaryEquivBoundary j]
  simp [standardBoundaryRenameEquiv]

theorem hasIteratedStraightening_of_isFreeInvolutiveLogModule (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] :
    ∀ (ρ : ℕ) (σ : Type v) [Fintype σ] [DecidableEq σ] (B : Finset σ)
      (TT : Submodule (MvPowerSeries σ K) (Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))),
      IsFreeInvolutiveLogModule K B TT ρ → HasIteratedStraightening K σ B TT ρ := by
  intro ρ
  induction ρ using Nat.strong_induction_on with
  | _ ρ ih =>
    intro σ _ _ B TT hTT
    by_cases hM : ∀ Y ∈ TT, ∀ f, Y f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K)
    · exact hasIteratedStraightening_of_apply_mem_maximalIdeal hTT hM
    · push_neg at hM
      obtain ⟨Y0, hY0, f0, hf0⟩ := hM
      by_cases hρ : ρ = 0
      · exfalso
        subst hρ
        obtain ⟨b, hb⟩ := hTT.2.1
        obtain ⟨c, hc, -⟩ := hb.2 Y0 hY0
        simp only [Finset.univ_eq_empty, Finset.sum_empty] at hc
        apply hf0
        rw [hc, Derivation.zero_apply]
        exact Ideal.zero_mem _
      · exact hasIteratedStraightening_of_apply_not_mem_maximalIdeal hTT hY0 hf0 (fun σ' _ _ B' TT' h => ih (ρ - 1) (by omega) σ' B' TT' h)

end Ind

theorem isFreeInvolutiveLogModule_iterated_straightening : StraighteningOfModuleExists.{u, v} := fun K _ _ _ σ _ _ B TT ρ hTT => hasIteratedStraightening_of_isFreeInvolutiveLogModule K ρ σ B TT hTT

end

end Foliation.CodimOne.ClosedForms.LogFrobenius
