import Mathlib
import Foliation.CodimOne.ClosedForms.LogFrobeniusTransport
namespace Foliation.CodimOne.ClosedForms end Foliation.CodimOne.ClosedForms

universe u v w

open MvPowerSeries Foliation.CodimOne.PowerSeries

namespace Foliation.CodimOne.ClosedForms.LogFrobenius

noncomputable section

section Comp

variable {K : Type u} [Field K] {σ : Type v} [Fintype σ] [DecidableEq σ] {B : Finset σ} {c1 c2 a2 : ℕ}

def _root_.Foliation.CodimOne.ClosedForms.boundaryToStandardBoundary (B : Finset σ) (c1 : ℕ) (b : B) : standardBoundary B c1 :=
  ⟨Sum.inl b, Finset.mem_map_of_mem _ (Finset.mem_univ b)⟩

theorem boundaryToStandardBoundary_bijective (B : Finset σ) (c1 : ℕ) : Function.Bijective (boundaryToStandardBoundary B c1) := by
  constructor
  · intro b b' h
    have := congrArg Subtype.val h
    exact Sum.inl_injective this
  · rintro ⟨i, hi⟩
    obtain ⟨b, -, hb⟩ := Finset.mem_map.mp hi
    exact ⟨b, Subtype.ext hb⟩

def _root_.Foliation.CodimOne.ClosedForms.standardBoundaryEquivBoundary (B : Finset σ) (c1 : ℕ) : standardBoundary B c1 ≃ B := (Equiv.ofBijective _ (boundaryToStandardBoundary_bijective B c1)).symm

theorem standardBoundaryEquivBoundary_symm_coe (b : B) : (((standardBoundaryEquivBoundary B c1).symm b : standardBoundary B c1) : B ⊕ Fin c1) = Sum.inl b := by
  simp [standardBoundaryEquivBoundary, boundaryToStandardBoundary]

theorem coe_eq_inl_standardBoundaryEquivBoundary (i : standardBoundary B c1) : (i : B ⊕ Fin c1) = Sum.inl (standardBoundaryEquivBoundary B c1 i) := by
  conv_lhs => rw [← (standardBoundaryEquivBoundary B c1).symm_apply_apply i]
  exact standardBoundaryEquivBoundary_symm_coe _

def _root_.Foliation.CodimOne.ClosedForms.standardBoundaryRenameEquiv (B : Finset σ) (c1 c2 : ℕ) : (standardBoundary B c1 ⊕ Fin c2) ≃ (B ⊕ Fin c2) :=
  Equiv.sumCongr (standardBoundaryEquivBoundary B c1) (Equiv.refl _)

def compositeIndexEquiv (B : Finset σ) (c1 c2 a2 : ℕ) :
    ((standardBoundary B c1 ⊕ Fin c2) ⊕ Fin a2) ⊕ Fin 1 ≃ (B ⊕ Fin c2) ⊕ Fin (a2 + 1) :=
  (Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (standardBoundaryRenameEquiv B c1 c2) finSumFinEquiv)

variable (Ψ1 : MvPowerSeries σ K ≃ₐ[K] MvPowerSeries ((B ⊕ Fin c1) ⊕ Fin 1) K)
  (Ψ2 : MvPowerSeries (B ⊕ Fin c1) K ≃ₐ[K] MvPowerSeries ((standardBoundary B c1 ⊕ Fin c2) ⊕ Fin a2) K)

def compositeStraightening : MvPowerSeries σ K ≃ₐ[K] MvPowerSeries ((B ⊕ Fin c2) ⊕ Fin (a2 + 1)) K :=
  Ψ1.trans ((extendByVarEquiv Ψ2).trans (renameEquiv K (compositeIndexEquiv B c1 c2 a2)))

theorem compositeIndexEquiv_symm_inl (j : B ⊕ Fin c2) :
    (compositeIndexEquiv B c1 c2 a2).symm (Sum.inl j) = Sum.inl (Sum.inl ((standardBoundaryRenameEquiv B c1 c2).symm j)) := by
  simp [compositeIndexEquiv]

theorem compositeIndexEquiv_symm_castAdd (t : Fin a2) :
    (compositeIndexEquiv B c1 c2 a2).symm (Sum.inr (Fin.castAdd 1 t)) = Sum.inl (Sum.inr t) := by
  simp [compositeIndexEquiv]

theorem compositeIndexEquiv_symm_natAdd (t : Fin 1) :
    (compositeIndexEquiv B c1 c2 a2).symm (Sum.inr (Fin.natAdd a2 t)) = Sum.inr t := by
  simp [compositeIndexEquiv]

theorem renameEquiv_symm_X {τ τ' : Type*} (e : τ ≃ τ') (s : τ') :
    (renameEquiv K e).symm (X s) = X (e.symm s) := by
  rw [renameEquiv_symm]; exact rename_X _ _

theorem straighteningInclusion_compositeStraightening (g : MvPowerSeries (B ⊕ Fin c2) K) :
    straighteningInclusion (compositeStraightening Ψ1 Ψ2) g = straighteningInclusion Ψ1 (straighteningInclusion Ψ2 ((renameEquiv K (standardBoundaryRenameEquiv B c1 c2)).symm g)) := by
  have key : (renameEquiv K (compositeIndexEquiv B c1 c2 a2)).symm (extendVariables K (α := Fin (a2 + 1)) g) =
      extendVariables K (α := Fin 1) (extendVariables K (α := Fin a2) ((renameEquiv K (standardBoundaryRenameEquiv B c1 c2)).symm g)) := by
    have h := Foliation.CodimOne.PowerSeries.algHom_ext_of_eq_on_X
      ((renameEquiv K (compositeIndexEquiv B c1 c2 a2)).symm.toAlgHom.comp
        (rename (Function.Embedding.inl : (B ⊕ Fin c2) ↪ (B ⊕ Fin c2) ⊕ Fin (a2 + 1))))
      ((rename (Function.Embedding.inl :
          ((standardBoundary B c1 ⊕ Fin c2) ⊕ Fin a2) ↪ ((standardBoundary B c1 ⊕ Fin c2) ⊕ Fin a2) ⊕ Fin 1)).comp
        ((rename (Function.Embedding.inl : (standardBoundary B c1 ⊕ Fin c2) ↪ (standardBoundary B c1 ⊕ Fin c2) ⊕ Fin a2)).comp
          (renameEquiv K (standardBoundaryRenameEquiv B c1 c2)).symm.toAlgHom)) (fun j => by
        show (renameEquiv K (compositeIndexEquiv B c1 c2 a2)).symm (rename (Function.Embedding.inl :
            (B ⊕ Fin c2) ↪ (B ⊕ Fin c2) ⊕ Fin (a2 + 1)) (X j)) =
          rename (Function.Embedding.inl :
            ((standardBoundary B c1 ⊕ Fin c2) ⊕ Fin a2) ↪ ((standardBoundary B c1 ⊕ Fin c2) ⊕ Fin a2) ⊕ Fin 1)
          (rename (Function.Embedding.inl : (standardBoundary B c1 ⊕ Fin c2) ↪ (standardBoundary B c1 ⊕ Fin c2) ⊕ Fin a2)
            ((renameEquiv K (standardBoundaryRenameEquiv B c1 c2)).symm (X j)))
        rw [rename_X, renameEquiv_symm_X, renameEquiv_symm_X, rename_X, rename_X]
        simp only [Function.Embedding.inl_apply]
        rw [compositeIndexEquiv_symm_inl])
    have := congrArg (fun F => F g) h
    rw [extendVariables_eq_rename, extendVariables_eq_rename, extendVariables_eq_rename]
    exact this
  rw [straighteningInclusion, compositeStraightening, AlgEquiv.symm_trans_apply, AlgEquiv.symm_trans_apply, key, extendByVarEquiv_symm_extendVariables]
  rfl

theorem adjoinedVariable_compositeStraightening_castAdd (t : Fin a2) :
    adjoinedVariable (compositeStraightening Ψ1 Ψ2) (Fin.castAdd 1 t) = straighteningInclusion Ψ1 (adjoinedVariable Ψ2 t) := by
  rw [adjoinedVariable, compositeStraightening, AlgEquiv.symm_trans_apply, AlgEquiv.symm_trans_apply, renameEquiv_symm_X, compositeIndexEquiv_symm_castAdd,
    ← extendVariables_X, extendByVarEquiv_symm_extendVariables]
  rfl

theorem adjoinedVariable_compositeStraightening_natAdd (t : Fin 1) : adjoinedVariable (compositeStraightening Ψ1 Ψ2) (Fin.natAdd a2 t) = adjoinedVariable Ψ1 0 := by
  rw [adjoinedVariable, compositeStraightening, AlgEquiv.symm_trans_apply, AlgEquiv.symm_trans_apply, renameEquiv_symm_X, compositeIndexEquiv_symm_natAdd,
    extendByVarEquiv_symm_X_inr, Fin.fin_one_eq_zero t]
  rfl

variable [CharZero K]

theorem isCoeffwiseExtension_compositeStraightening {Y1' : Derivation K (MvPowerSeries (B ⊕ Fin c2) K) (MvPowerSeries (B ⊕ Fin c2) K)}
    {Y'' : Derivation K (MvPowerSeries (B ⊕ Fin c1) K) (MvPowerSeries (B ⊕ Fin c1) K)}
    {Y : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)}
    (h1 : IsCoeffwiseExtension Ψ1 Y'' Y) (h2 : IsCoeffwiseExtension Ψ2 (transportDerivation (renameEquiv K (standardBoundaryRenameEquiv B c1 c2)).symm Y1') Y'') :
    IsCoeffwiseExtension (compositeStraightening Ψ1 Ψ2) Y1' Y := by
  refine ⟨fun s => ?_, fun g => ?_⟩
  · induction s using Fin.addCases with
    | left t => rw [adjoinedVariable_compositeStraightening_castAdd, h1.2, h2.1, straighteningInclusion_eq_straighteningInclusionAlgHom, map_zero]
    | right t => rw [adjoinedVariable_compositeStraightening_natAdd, h1.1]
  · rw [straighteningInclusion_compositeStraightening, h1.2, h2.2, straighteningInclusion_compositeStraightening, transportDerivation_apply, AlgEquiv.symm_symm, AlgEquiv.apply_symm_apply]

theorem isCoeffwiseExtension_restrictDerivation_of_compositeStraightening (D1 : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))
    (hD1 : ∀ f, Ψ1 (D1 f) = MvPowerSeries.pderiv (R := K) (Sum.inr 0) (Ψ1 f))
    {Y1' : Derivation K (MvPowerSeries (B ⊕ Fin c2) K) (MvPowerSeries (B ⊕ Fin c2) K)}
    {Y : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)} (h : IsCoeffwiseExtension (compositeStraightening Ψ1 Ψ2) Y1' Y) :
    IsCoeffwiseExtension Ψ1 (restrictDerivation Ψ1 Y) Y ∧
      IsCoeffwiseExtension Ψ2 (transportDerivation (renameEquiv K (standardBoundaryRenameEquiv B c1 c2)).symm Y1') (restrictDerivation Ψ1 Y) := by
  have hker := apply_eq_zero_iff_exists_straighteningInclusion Ψ1 D1 hD1
  have hDinc : ∀ g, D1 (straighteningInclusion Ψ1 g) = 0 := fun g => (hker _).mpr ⟨g, rfl⟩
  have hD1w : D1 (adjoinedVariable Ψ1 0) = 1 := by
    apply Ψ1.injective
    rw [hD1, adjoinedVariable, AlgEquiv.apply_symm_apply, pderiv_X_self, map_one]
  have hcomm : ⁅D1, Y⁆ = 0 := by
    apply derivation_eq_zero_of_kills_adjoinedVariable_straighteningInclusion (compositeStraightening Ψ1 Ψ2)
    · intro s
      rw [Derivation.commutator_apply, h.1, map_zero, zero_sub, neg_eq_zero]
      induction s using Fin.addCases with
      | left t => rw [adjoinedVariable_compositeStraightening_castAdd, hDinc, map_zero]
      | right t => rw [adjoinedVariable_compositeStraightening_natAdd, hD1w, Derivation.map_one_eq_zero]
    · intro j
      rw [Derivation.commutator_apply, h.2]
      simp only [straighteningInclusion_compositeStraightening, hDinc, map_zero, sub_zero]
  have hY1 : IsCoeffwiseExtension Ψ1 (restrictDerivation Ψ1 Y) Y := by
    refine isCoeffwiseExtension_restrictDerivation Y (fun t => ?_) (fun g => (hker _).mp ?_)
    · rw [Fin.fin_one_eq_zero t, ← adjoinedVariable_compositeStraightening_natAdd Ψ1 Ψ2 0]; exact h.1 _
    · have := congrArg (fun E : Derivation K _ _ => E (straighteningInclusion Ψ1 g)) hcomm
      simp only [Derivation.commutator_apply, Derivation.zero_apply, hDinc, map_zero, sub_zero] at this
      exact this
  refine ⟨hY1, fun t => ?_, fun g => ?_⟩
  · apply straighteningInclusion_injective Ψ1
    rw [← hY1.2, ← adjoinedVariable_compositeStraightening_castAdd, h.1, straighteningInclusion_eq_straighteningInclusionAlgHom, map_zero]
  · apply straighteningInclusion_injective Ψ1
    rw [← hY1.2]
    have e1 : straighteningInclusion Ψ1 (straighteningInclusion Ψ2 g) = straighteningInclusion (compositeStraightening Ψ1 Ψ2) (renameEquiv K (standardBoundaryRenameEquiv B c1 c2) g) := by
      rw [straighteningInclusion_compositeStraightening, AlgEquiv.symm_apply_apply]
    rw [e1, h.2, straighteningInclusion_compositeStraightening, transportDerivation_apply, AlgEquiv.symm_symm]

theorem compositeStraightening_X_boundary (hb1 : ∀ b : B, ∃ e, IsUnit e ∧ Ψ1 (X (b : σ)) = e * X (Sum.inl (Sum.inl b)))
    (hb2 : ∀ b' : standardBoundary B c1, ∃ e, IsUnit e ∧
      Ψ2 (X (b' : B ⊕ Fin c1)) = e * X (Sum.inl (Sum.inl b'))) (b : B) :
    ∃ e, IsUnit e ∧ compositeStraightening Ψ1 Ψ2 (X (b : σ)) = e * X (Sum.inl (Sum.inl b)) := by
  obtain ⟨e1, he1, h1⟩ := hb1 b
  obtain ⟨e2, he2, h2⟩ := hb2 ((standardBoundaryEquivBoundary B c1).symm b)
  rw [standardBoundaryEquivBoundary_symm_coe] at h2
  have hX : (X (Sum.inl (Sum.inl b)) : MvPowerSeries ((B ⊕ Fin c1) ⊕ Fin 1) K) =
      extendVariables K (α := Fin 1) (X (Sum.inl b)) := (extendVariables_X _).symm
  have hren : renameEquiv K (compositeIndexEquiv B c1 c2 a2) (X (Sum.inl (Sum.inl (Sum.inl ((standardBoundaryEquivBoundary B c1).symm b))))) =
      X (Sum.inl (Sum.inl b)) := by
    show rename _ (X _) = _
    rw [rename_X]
    simp [compositeIndexEquiv, standardBoundaryRenameEquiv]
  refine ⟨renameEquiv K (compositeIndexEquiv B c1 c2 a2) (extendByVarEquiv Ψ2 e1) *
    renameEquiv K (compositeIndexEquiv B c1 c2 a2) (rename (Function.Embedding.inl :
      ((standardBoundary B c1 ⊕ Fin c2) ⊕ Fin a2) ↪ ((standardBoundary B c1 ⊕ Fin c2) ⊕ Fin a2) ⊕ Fin 1) e2), ?_, ?_⟩
  · exact ((he1.map (extendByVarEquiv Ψ2)).map (renameEquiv K (compositeIndexEquiv B c1 c2 a2))).mul ((he2.map _).map _)
  · rw [show compositeStraightening Ψ1 Ψ2 (X (b : σ)) = renameEquiv K (compositeIndexEquiv B c1 c2 a2) (extendByVarEquiv Ψ2 (Ψ1 (X (b : σ)))) from rfl,
      h1, map_mul, map_mul, hX, extendByVarEquiv_extendVariables, h2, extendVariables_eq_rename, map_mul, map_mul, rename_X]
    simp only [Function.Embedding.inl_apply]
    rw [hren]
    ring

end Comp

end

end Foliation.CodimOne.ClosedForms.LogFrobenius
