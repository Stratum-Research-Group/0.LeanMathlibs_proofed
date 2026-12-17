import Mathlib
import Foliation.CodimOne.ClosedForms.LogFrobeniusSplitting

universe u v w

open MvPowerSeries Foliation.CodimOne.PowerSeries

namespace Foliation.CodimOne.ClosedForms.LogFrobenius

noncomputable section

section Trans

variable {K : Type u} [Field K] {A A' : Type*} [CommRing A] [CommRing A'] [Algebra K A] [Algebra K A']

theorem transportDerivation_symm_transportDerivation (φ : A ≃ₐ[K] A') (Y : Derivation K A A) : transportDerivation φ.symm (transportDerivation φ Y) = Y :=
  Derivation.ext fun a => by simp

theorem transportDerivation_transportDerivation_symm (φ : A ≃ₐ[K] A') (Y : Derivation K A' A') : transportDerivation φ (transportDerivation φ.symm Y) = Y :=
  Derivation.ext fun a => by simp

theorem transportDerivation_add (φ : A ≃ₐ[K] A') (Y Y' : Derivation K A A) :
    transportDerivation φ (Y + Y') = transportDerivation φ Y + transportDerivation φ Y' := Derivation.ext fun a => by simp

theorem transportDerivation_zero (φ : A ≃ₐ[K] A') : transportDerivation φ (0 : Derivation K A A) = 0 := Derivation.ext fun a => by simp

theorem transportDerivation_smul (φ : A ≃ₐ[K] A') (c : A) (Y : Derivation K A A) :
    transportDerivation φ (c • Y) = φ c • transportDerivation φ Y := Derivation.ext fun a => by simp

theorem transportDerivation_lie (φ : A ≃ₐ[K] A') (Y Y' : Derivation K A A) :
    transportDerivation φ ⁅Y, Y'⁆ = ⁅transportDerivation φ Y, transportDerivation φ Y'⁆ :=
  Derivation.ext fun a => by simp [Derivation.commutator_apply]

theorem transportDerivation_sum_smul {ι : Type*} [Fintype ι] (φ : A ≃ₐ[K] A') (c : ι → A) (b : ι → Derivation K A A) :
    transportDerivation φ (∑ k, c k • b k) = ∑ k, φ (c k) • transportDerivation φ (b k) := by
  refine Derivation.ext fun a => ?_
  rw [transportDerivation_apply, derivation_sum_apply, derivation_sum_apply, map_sum]
  simp [Derivation.smul_apply]

def transportSubmodule (φ : A ≃ₐ[K] A') (M : Submodule A (Derivation K A A)) : Submodule A' (Derivation K A' A') where
  carrier := {Y | transportDerivation φ.symm Y ∈ M}
  add_mem' {Y Y'} hY hY' := by
    show transportDerivation φ.symm (Y + Y') ∈ M
    rw [transportDerivation_add]; exact M.add_mem hY hY'
  zero_mem' := by show transportDerivation φ.symm 0 ∈ M; rw [transportDerivation_zero]; exact M.zero_mem
  smul_mem' c Y hY := by
    show transportDerivation φ.symm (c • Y) ∈ M
    rw [transportDerivation_smul]; exact M.smul_mem _ hY

theorem mem_transportSubmodule (φ : A ≃ₐ[K] A') (M : Submodule A (Derivation K A A)) (Y : Derivation K A' A') :
    Y ∈ transportSubmodule φ M ↔ transportDerivation φ.symm Y ∈ M := Iff.rfl

theorem transportDerivation_mem_transportSubmodule (φ : A ≃ₐ[K] A') {M : Submodule A (Derivation K A A)} {Y : Derivation K A A}
    (hY : Y ∈ M) : transportDerivation φ Y ∈ transportSubmodule φ M := by
  rw [mem_transportSubmodule, transportDerivation_symm_transportDerivation]; exact hY

end Trans

section TransPS

variable {K : Type u} [Field K] {τ1 : Type v} {τ2 : Type w} [Fintype τ1] [DecidableEq τ1] [Fintype τ2]
  [DecidableEq τ2]

theorem isFreeInvolutiveLogModule_transportSubmodule (φ : MvPowerSeries τ1 K ≃ₐ[K] MvPowerSeries τ2 K) {B1 : Finset τ1} {B2 : Finset τ2}
    {M : Submodule (MvPowerSeries τ1 K) (Derivation K (MvPowerSeries τ1 K) (MvPowerSeries τ1 K))} {ρ : ℕ}
    (hM : IsFreeInvolutiveLogModule K B1 M ρ) (hB : ∀ j : B2, ∃ i : B1, φ.symm (X (j : τ2)) = X (i : τ1)) :
    IsFreeInvolutiveLogModule K B2 (transportSubmodule φ M) ρ := by
  obtain ⟨hlog, ⟨b, hb1, hb2⟩, hinv⟩ := hM
  refine ⟨fun Y hY j => ?_, ⟨fun k => transportDerivation φ (b k), fun k => transportDerivation_mem_transportSubmodule φ (hb1 k), fun Y hY => ?_⟩,
    fun Y hY Y' hY' => ?_⟩
  · obtain ⟨i, hi⟩ := hB j
    have h1 := hlog hY i
    have hφ : φ (X (i : τ1)) = X (j : τ2) := by rw [← hi, AlgEquiv.apply_symm_apply]
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp h1
    show Y (X (j : τ2)) ∈ Ideal.span {(X (j : τ2) : MvPowerSeries τ2 K)}
    refine Ideal.mem_span_singleton'.mpr ⟨φ q, ?_⟩
    have := congrArg φ hq
    rw [map_mul, hφ, transportDerivation_apply, AlgEquiv.symm_symm, AlgEquiv.apply_symm_apply, hφ] at this
    exact this
  · obtain ⟨c, hc, hcu⟩ := hb2 _ hY
    refine ⟨fun k => φ (c k), ?_, fun c' hc' => ?_⟩
    · have := congrArg (transportDerivation φ) hc
      rwa [transportDerivation_transportDerivation_symm, transportDerivation_sum_smul] at this
    · have h1 := congrArg (transportDerivation φ.symm) hc'
      rw [transportDerivation_sum_smul] at h1
      simp only [transportDerivation_symm_transportDerivation] at h1
      have h2 := hcu (fun k => φ.symm (c' k)) h1
      funext k
      have : φ.symm (c' k) = c k := congrFun h2 k
      show c' k = φ (c k)
      rw [← this, AlgEquiv.apply_symm_apply]
  · show transportDerivation φ.symm ⁅Y, Y'⁆ ∈ M
    rw [transportDerivation_lie]; exact hinv _ hY _ hY'

theorem transportSubmodule_apply_mem_maximalIdeal (φ : MvPowerSeries τ1 K ≃ₐ[K] MvPowerSeries τ2 K)
    {M : Submodule (MvPowerSeries τ1 K) (Derivation K (MvPowerSeries τ1 K) (MvPowerSeries τ1 K))}
    (hM : ∀ Y ∈ M, ∀ f, Y f ∈ IsLocalRing.maximalIdeal (MvPowerSeries τ1 K)) :
    ∀ Y ∈ transportSubmodule φ M, ∀ f, Y f ∈ IsLocalRing.maximalIdeal (MvPowerSeries τ2 K) := by
  intro Y hY f
  have := hM _ hY (φ.symm f)
  rw [transportDerivation_apply, AlgEquiv.symm_symm, AlgEquiv.apply_symm_apply] at this
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at this ⊢
  exact fun hu => this (hu.map φ.symm)

end TransPS

section GenA

variable {K : Type u} [Field K] [CharZero K]

theorem pderiv_inr_extendVariables {τ : Type v} {α : Type w} [DecidableEq α] (g : MvPowerSeries τ K) (t : α) :
    MvPowerSeries.pderiv (R := K) (Sum.inr t) (extendVariables K (α := α) g) = 0 := by
  ext n
  rw [coeff_pderiv, map_zero, ← sumElim_sumFinsuppEquivProdFinsupp n]
  have hs : Finsupp.sumElim (Finsupp.sumFinsuppEquivProdFinsupp n).1 (Finsupp.sumFinsuppEquivProdFinsupp n).2 +
      Finsupp.single (Sum.inr t) 1 = Finsupp.sumElim (Finsupp.sumFinsuppEquivProdFinsupp n).1
        ((Finsupp.sumFinsuppEquivProdFinsupp n).2 + Finsupp.single t 1) := by
    rw [← Finsupp.sumElim_zero_single, ← Finsupp.sumElim_add, add_zero]
  rw [hs, coeff_extendVariables, if_neg]
  · simp
  · intro h
    have := congrArg (fun e : α →₀ ℕ => e t) h
    simp at this

variable {σ : Type v} [Fintype σ] [DecidableEq σ] {B : Finset σ} {c a : ℕ}

theorem eq_pderiv_of_apply_adjoinedVariable_of_kills_straighteningInclusion (Ψ : MvPowerSeries σ K ≃ₐ[K] MvPowerSeries ((B ⊕ Fin c) ⊕ Fin a) K)
    (E : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) (s : Fin a)
    (h1 : ∀ s', E (adjoinedVariable Ψ s') = if s' = s then 1 else 0) (h2 : ∀ j, E (straighteningInclusion Ψ (X j)) = 0) :
    ∀ f, Ψ (E f) = MvPowerSeries.pderiv (R := K) (Sum.inr s) (Ψ f) := by
  have h : transportDerivation Ψ E - MvPowerSeries.pderiv (R := K) (Sum.inr s) = 0 := by
    apply derivation_eq_zero_of_X
    intro t
    rw [Derivation.sub_apply, transportDerivation_apply]
    rcases t with j | s'
    · rw [← straighteningInclusion_X, h2, map_zero, pderiv_X_of_ne (by simp), sub_zero]
    · have : E (Ψ.symm (X (Sum.inr s'))) = if s' = s then 1 else 0 := h1 s'
      rw [this]
      by_cases hs : s' = s
      · subst hs; rw [if_pos rfl, map_one, pderiv_X_self, sub_self]
      · rw [if_neg hs, map_zero, pderiv_X_of_ne (by simpa using hs), sub_zero]
  intro f
  have := congrArg (fun E' : Derivation K _ _ => E' (Ψ f)) h
  simp only [Derivation.sub_apply, transportDerivation_apply, AlgEquiv.symm_apply_apply, Derivation.zero_apply,
    sub_eq_zero] at this
  exact this

end GenA

section ExtOne

variable {K : Type u} [Field K] {τ : Type v} {τ' : Type w} [Fintype τ] [Fintype τ']

theorem constantCoeff_extendVariables {τ0 : Type*} {α : Type*} (g : MvPowerSeries τ0 K) :
    constantCoeff (extendVariables K (α := α) g) = constantCoeff g := by
  rw [extendVariables_eq_rename, constantCoeff_rename]

theorem extendVariables_X {τ0 : Type*} {α : Type*} (j : τ0) : extendVariables K (α := α) (X j) = X (Sum.inl j) := by
  rw [extendVariables_eq_rename, rename_X]; rfl

def extendByVarFamily (φ : MvPowerSeries τ K →ₐ[K] MvPowerSeries τ' K) : τ ⊕ Fin 1 → MvPowerSeries (τ' ⊕ Fin 1) K :=
  Sum.elim (fun j => extendVariables K (α := Fin 1) (φ (X j))) (fun _ => X (Sum.inr 0))

theorem constantCoeff_extendByVarFamily (φ : MvPowerSeries τ K →ₐ[K] MvPowerSeries τ' K) (s : τ ⊕ Fin 1) :
    constantCoeff (extendByVarFamily φ s) = 0 := by
  rcases s with j | t
  · show constantCoeff (extendVariables K (α := Fin 1) (φ (X j))) = 0
    rw [constantCoeff_extendVariables]; exact (Foliation.CodimOne.PowerSeries.algHomIsSubstOfImages K τ τ' φ).1 j
  · show constantCoeff (X (Sum.inr 0) : MvPowerSeries (τ' ⊕ Fin 1) K) = 0
    simp

def extendByVarAlgHom (φ : MvPowerSeries τ K →ₐ[K] MvPowerSeries τ' K) :
    MvPowerSeries (τ ⊕ Fin 1) K →ₐ[K] MvPowerSeries (τ' ⊕ Fin 1) K :=
  substAlgHom (R := K) (hasSubst_of_constantCoeff_zero (constantCoeff_extendByVarFamily φ))

theorem extendByVarAlgHom_X (φ : MvPowerSeries τ K →ₐ[K] MvPowerSeries τ' K) (s : τ ⊕ Fin 1) :
    extendByVarAlgHom φ (X s) = extendByVarFamily φ s := substAlgHom_X _ s

theorem extendByVarAlgHom_extendVariables (φ : MvPowerSeries τ K →ₐ[K] MvPowerSeries τ' K) (g : MvPowerSeries τ K) :
    extendByVarAlgHom φ (extendVariables K (α := Fin 1) g) = extendVariables K (α := Fin 1) (φ g) := by
  have h := Foliation.CodimOne.PowerSeries.algHom_ext_of_eq_on_X ((extendByVarAlgHom φ).comp (rename (Function.Embedding.inl : τ ↪ τ ⊕ Fin 1)))
    ((rename (Function.Embedding.inl : τ' ↪ τ' ⊕ Fin 1)).comp φ) (fun j => by
      simp only [AlgHom.comp_apply, rename_X]
      rw [extendByVarAlgHom_X]
      show extendVariables K (α := Fin 1) (φ (X j)) = _
      exact extendVariables_eq_rename _)
  have := congrArg (fun F => F g) h
  simp only [AlgHom.comp_apply] at this
  rw [extendVariables_eq_rename, extendVariables_eq_rename]
  exact this

theorem extendByVarAlgHom_X_inr (φ : MvPowerSeries τ K →ₐ[K] MvPowerSeries τ' K) (t : Fin 1) :
    extendByVarAlgHom φ (X (Sum.inr t)) = X (Sum.inr t) := by
  rw [extendByVarAlgHom_X, Fin.fin_one_eq_zero t]; rfl

theorem extendByVarAlgHom_comp_symm (Ψ2 : MvPowerSeries τ K ≃ₐ[K] MvPowerSeries τ' K) :
    (extendByVarAlgHom Ψ2.toAlgHom).comp (extendByVarAlgHom Ψ2.symm.toAlgHom) = AlgHom.id K _ := by
  apply Foliation.CodimOne.PowerSeries.algHom_ext_of_eq_on_X
  intro s
  rcases s with j | t
  · simp only [AlgHom.comp_apply, AlgHom.id_apply]
    rw [extendByVarAlgHom_X]
    show extendByVarAlgHom Ψ2.toAlgHom (extendVariables K (α := Fin 1) (Ψ2.symm (X j))) = _
    rw [extendByVarAlgHom_extendVariables]
    show extendVariables K (α := Fin 1) (Ψ2 (Ψ2.symm (X j))) = _
    rw [AlgEquiv.apply_symm_apply, extendVariables_X]
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, extendByVarAlgHom_X_inr]

def extendByVarEquiv (Ψ2 : MvPowerSeries τ K ≃ₐ[K] MvPowerSeries τ' K) :
    MvPowerSeries (τ ⊕ Fin 1) K ≃ₐ[K] MvPowerSeries (τ' ⊕ Fin 1) K :=
  AlgEquiv.ofAlgHom (extendByVarAlgHom Ψ2.toAlgHom) (extendByVarAlgHom Ψ2.symm.toAlgHom) (extendByVarAlgHom_comp_symm Ψ2)
    (by simpa using extendByVarAlgHom_comp_symm Ψ2.symm)

theorem extendByVarEquiv_extendVariables (Ψ2 : MvPowerSeries τ K ≃ₐ[K] MvPowerSeries τ' K) (g : MvPowerSeries τ K) :
    extendByVarEquiv Ψ2 (extendVariables K (α := Fin 1) g) = extendVariables K (α := Fin 1) (Ψ2 g) :=
  extendByVarAlgHom_extendVariables Ψ2.toAlgHom g

theorem extendByVarEquiv_symm_extendVariables (Ψ2 : MvPowerSeries τ K ≃ₐ[K] MvPowerSeries τ' K) (g : MvPowerSeries τ' K) :
    (extendByVarEquiv Ψ2).symm (extendVariables K (α := Fin 1) g) = extendVariables K (α := Fin 1) (Ψ2.symm g) := by
  rw [AlgEquiv.symm_apply_eq, extendByVarEquiv_extendVariables, AlgEquiv.apply_symm_apply]

theorem extendByVarEquiv_symm_X_inr (Ψ2 : MvPowerSeries τ K ≃ₐ[K] MvPowerSeries τ' K) (t : Fin 1) :
    (extendByVarEquiv Ψ2).symm (X (Sum.inr t)) = X (Sum.inr t) := by
  rw [AlgEquiv.symm_apply_eq]
  exact (extendByVarAlgHom_X_inr Ψ2.toAlgHom t).symm

theorem extendByVarEquiv_apply (Ψ2 : MvPowerSeries τ K ≃ₐ[K] MvPowerSeries τ' K) (f : MvPowerSeries (τ ⊕ Fin 1) K) :
    extendByVarEquiv Ψ2 f = extendByVarAlgHom Ψ2.toAlgHom f := rfl

end ExtOne

end

end Foliation.CodimOne.ClosedForms.LogFrobenius
