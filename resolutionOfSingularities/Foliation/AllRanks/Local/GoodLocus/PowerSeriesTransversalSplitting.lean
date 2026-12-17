import Mathlib
import Foliation.AllRanks.Local.GoodLocus.PowerSeriesIsotropy
import Foliation.CodimOne.PowerSeries.CoeffDerivationLogFrameCommute

universe u v

namespace Foliation.AllRanks.Local.GoodLocus

open IsLocalRing Statement.RationalCharts MvPowerSeries CodimOne.PowerSeries CodimOne.ClosedForms LogFrobenius

noncomputable section

section Gen

variable {K : Type u} [Field K]

theorem algEquiv_mem_maximalIdeal_iff {A A' : Type*} [CommRing A] [CommRing A'] [IsLocalRing A] [IsLocalRing A'] [Algebra K A]
    [Algebra K A'] (e : A ≃ₐ[K] A') (f : A) : e f ∈ maximalIdeal A' ↔ f ∈ maximalIdeal A := by
  simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  exact not_congr (isUnit_map_iff e f)

theorem algHom_mem_maximalIdeal_sq {A A' : Type*} [CommRing A] [CommRing A'] [IsLocalRing A] [IsLocalRing A'] [Algebra K A]
    [Algebra K A'] (e : A →ₐ[K] A') (he : ∀ f ∈ maximalIdeal A, e f ∈ maximalIdeal A') {f : A}
    (hf : f ∈ maximalIdeal A ^ 2) : e f ∈ maximalIdeal A' ^ 2 := by
  rw [pow_two] at hf ⊢
  refine Submodule.mul_induction_on hf ?_ ?_
  · intro x hx y hy
    rw [map_mul]; exact Ideal.mul_mem_mul (he x hx) (he y hy)
  · intro x y hx hy
    rw [map_add]; exact add_mem hx hy

variable {τ : Type v} [Fintype τ] [DecidableEq τ] [CharZero K]

theorem mvPowerSeries_C_eq_algebraMap (x : K) : (C x : MvPowerSeries τ K) = algebraMap K (MvPowerSeries τ K) x := by
  simp [MvPowerSeries.algebraMap_apply]

theorem derivation_mem_maximalIdeal_of_X (D : Derivation K (MvPowerSeries τ K) (MvPowerSeries τ K))
    (hD : ∀ s, D (X s) ∈ maximalIdeal (MvPowerSeries τ K)) : ∀ f, D f ∈ maximalIdeal (MvPowerSeries τ K) := by
  have hsq : ∀ q ∈ maximalIdeal (MvPowerSeries τ K) ^ 2, D q ∈ maximalIdeal (MvPowerSeries τ K) := by
    intro q hq
    rw [pow_two] at hq
    refine Submodule.mul_induction_on hq ?_ ?_
    · intro x hx y hy
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (Ideal.mul_mem_right _ _ hx) (Ideal.mul_mem_right _ _ hy)
    · intro x y hx hy
      rw [map_add]; exact add_mem hx hy
  have hC : ∀ x : K, D (C x) = 0 := fun x => by rw [mvPowerSeries_C_eq_algebraMap, D.map_algebraMap]
  intro f
  have hg := mvPowerSeries_sub_C_constantCoeff_mem_maximalIdeal f
  have hl := sub_linearTerm_mem_sq _ hg
  have e : f = ((f - C (constantCoeff f)) - ∑ j, C (constantCoeff (MvPowerSeries.pderiv (R := K) j (f - C (constantCoeff f)))) * X j) +
      ∑ j, C (constantCoeff (MvPowerSeries.pderiv (R := K) j (f - C (constantCoeff f)))) * X j + C (constantCoeff f) := by ring
  rw [e, map_add, map_add, hC, add_zero, map_sum]
  refine add_mem (hsq _ hl) (Ideal.sum_mem _ fun j _ => ?_)
  rw [Derivation.leibniz, hC, smul_zero, add_zero, smul_eq_mul]
  exact Ideal.mul_mem_left _ _ (hD j)

end Gen

section Trans

variable {K : Type u} [Field K] [CharZero K] {σ : Type v} [Fintype σ] [DecidableEq σ] {B : Finset σ} {c a : ℕ}
  (Ψ : MvPowerSeries σ K ≃ₐ[K] MvPowerSeries ((B ⊕ Fin c) ⊕ Fin a) K)

theorem straighteningInclusion_mem_maximalIdeal {g : MvPowerSeries (B ⊕ Fin c) K} (hg : g ∈ maximalIdeal (MvPowerSeries (B ⊕ Fin c) K)) :
    straighteningInclusion Ψ g ∈ maximalIdeal (MvPowerSeries σ K) := by
  rw [straighteningInclusion, ← algEquiv_mem_maximalIdeal_iff Ψ, AlgEquiv.apply_symm_apply, mvPowerSeries_mem_maximalIdeal_iff, constantCoeff_extendVariables]
  exact (mvPowerSeries_mem_maximalIdeal_iff g).1 hg

theorem straighteningInclusion_mem_maximalIdeal_sq {g : MvPowerSeries (B ⊕ Fin c) K} (hg : g ∈ maximalIdeal (MvPowerSeries (B ⊕ Fin c) K) ^ 2) :
    straighteningInclusion Ψ g ∈ maximalIdeal (MvPowerSeries σ K) ^ 2 := by
  rw [straighteningInclusion_eq_straighteningInclusionAlgHom]
  exact algHom_mem_maximalIdeal_sq (straighteningInclusionAlgHom Ψ) (fun f hf => by rw [← straighteningInclusion_eq_straighteningInclusionAlgHom]; exact straighteningInclusion_mem_maximalIdeal Ψ hf) hg

theorem straighteningInclusion_C (x : K) : straighteningInclusion Ψ (C x) = C x := by
  rw [straighteningInclusion_eq_straighteningInclusionAlgHom, mvPowerSeries_C_eq_algebraMap, mvPowerSeries_C_eq_algebraMap, AlgHom.commutes]

theorem straighteningInclusion_mul (g h : MvPowerSeries (B ⊕ Fin c) K) : straighteningInclusion Ψ (g * h) = straighteningInclusion Ψ g * straighteningInclusion Ψ h := by
  rw [straighteningInclusion_eq_straighteningInclusionAlgHom, straighteningInclusion_eq_straighteningInclusionAlgHom, straighteningInclusion_eq_straighteningInclusionAlgHom, map_mul]

theorem straighteningInclusion_sub (g h : MvPowerSeries (B ⊕ Fin c) K) : straighteningInclusion Ψ (g - h) = straighteningInclusion Ψ g - straighteningInclusion Ψ h := by
  rw [straighteningInclusion_eq_straighteningInclusionAlgHom, straighteningInclusion_eq_straighteningInclusionAlgHom, straighteningInclusion_eq_straighteningInclusionAlgHom, map_sub]

theorem straighteningInclusion_sum {ι : Type*} (s : Finset ι) (g : ι → MvPowerSeries (B ⊕ Fin c) K) :
    straighteningInclusion Ψ (∑ i ∈ s, g i) = ∑ i ∈ s, straighteningInclusion Ψ (g i) := by
  rw [straighteningInclusion_eq_straighteningInclusionAlgHom, map_sum]; simp [straighteningInclusion_eq_straighteningInclusionAlgHom]

theorem derivation_mem_maximalIdeal_of_adjoinedVariable_straighteningInclusion (D : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))
    (hw : ∀ t, D (adjoinedVariable Ψ t) ∈ maximalIdeal (MvPowerSeries σ K))
    (hg : ∀ j, D (straighteningInclusion Ψ (X j)) ∈ maximalIdeal (MvPowerSeries σ K)) :
    ∀ f, D f ∈ maximalIdeal (MvPowerSeries σ K) := by
  have h := derivation_mem_maximalIdeal_of_X (LogFrobenius.transportDerivation Ψ D) (fun s => by
    rw [LogFrobenius.transportDerivation_apply, algEquiv_mem_maximalIdeal_iff]
    rcases s with j | t
    · rw [← straighteningInclusion_X]; exact hg j
    · exact hw t)
  intro f
  have := h (Ψ f)
  rwa [LogFrobenius.transportDerivation_apply, AlgEquiv.symm_apply_apply, algEquiv_mem_maximalIdeal_iff] at this

theorem splitVariables_extendVariables {τ α : Type*} (g : MvPowerSeries τ K) :
    splitVariables (extendVariables K (α := α) g) = C g := by
  classical
  ext e d
  rw [coeff_coeff_splitVariables, coeff_extendVariables, coeff_C]
  split_ifs <;> simp

theorem splitVariables_X_inr {τ α : Type*} (t : α) :
    splitVariables (X (Sum.inr t) : MvPowerSeries (τ ⊕ α) K) = X t := by
  classical
  ext e d
  rw [coeff_coeff_splitVariables, coeff_X, coeff_X]
  by_cases he : e = Finsupp.single t 1 <;> by_cases hd : d = 0 <;> simp [he, hd, sumElim_eq_single_inr, coeff_one]

def coeffwiseExtension (Y1 : Derivation K (MvPowerSeries (B ⊕ Fin c) K) (MvPowerSeries (B ⊕ Fin c) K)) :
    Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K) :=
  LogFrobenius.transportDerivation (Ψ.trans iteratedPowerSeriesEquiv).symm (coeffwiseDerivation Y1)

theorem isCoeffwiseExtension_coeffwiseExtension (Y1 : Derivation K (MvPowerSeries (B ⊕ Fin c) K) (MvPowerSeries (B ⊕ Fin c) K)) :
    IsCoeffwiseExtension Ψ Y1 (coeffwiseExtension Ψ Y1) := by
  refine ⟨fun t => ?_, fun g => ?_⟩
  · rw [coeffwiseExtension, LogFrobenius.transportDerivation_apply, AlgEquiv.symm_symm, AlgEquiv.trans_apply, adjoinedVariable, AlgEquiv.apply_symm_apply]
    change (Ψ.trans iteratedPowerSeriesEquiv).symm (coeffwiseDerivation Y1 (splitVariables (X (Sum.inr t)))) = 0
    rw [splitVariables_X_inr, coeffwiseDerivation_X, map_zero]
  · rw [coeffwiseExtension, LogFrobenius.transportDerivation_apply, AlgEquiv.symm_symm, AlgEquiv.trans_apply, equiv_apply_straighteningInclusion]
    change (Ψ.trans iteratedPowerSeriesEquiv).symm (coeffwiseDerivation Y1 (splitVariables (extendVariables K g))) = straighteningInclusion Ψ (Y1 g)
    rw [splitVariables_extendVariables, coeffwiseDerivation_C, AlgEquiv.symm_apply_eq, AlgEquiv.trans_apply, equiv_apply_straighteningInclusion]
    exact (splitVariables_extendVariables _).symm

theorem restrictDerivation_smul (r : MvPowerSeries σ K) (Y : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) :
    restrictDerivation Ψ (r • Y) =
      killCompl (Function.Embedding.inl : (B ⊕ Fin c) ↪ (B ⊕ Fin c) ⊕ Fin a) (Ψ r) • restrictDerivation Ψ Y := by
  ext g
  rw [restrictDerivation_apply, Derivation.smul_apply, Derivation.smul_apply, restrictDerivation_apply, smul_eq_mul, smul_eq_mul, map_mul,
    map_mul]

theorem restrictDerivation_add (Y Y' : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) :
    restrictDerivation Ψ (Y + Y') = restrictDerivation Ψ Y + restrictDerivation Ψ Y' := by
  ext g
  rw [restrictDerivation_apply, Derivation.add_apply, Derivation.add_apply, restrictDerivation_apply, restrictDerivation_apply, map_add, map_add]

theorem restrictDerivation_zero : restrictDerivation Ψ (0 : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) = 0 := by
  ext g
  rw [restrictDerivation_apply, Derivation.zero_apply, map_zero, map_zero, Derivation.zero_apply]

theorem restrictDerivation_eq_zero_of_pderiv_w {D : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)} {t : Fin a}
    (hD : ∀ f, Ψ (D f) = MvPowerSeries.pderiv (R := K) (Sum.inr t) (Ψ f)) : restrictDerivation Ψ D = 0 := by
  ext g
  rw [restrictDerivation_apply, hD, equiv_apply_straighteningInclusion, pderiv_inr_extendVariables, map_zero, Derivation.zero_apply]

theorem restrictDerivation_of_isCoeffwiseExtension {Y1 : Derivation K (MvPowerSeries (B ⊕ Fin c) K) (MvPowerSeries (B ⊕ Fin c) K)}
    {Y : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)} (h : IsCoeffwiseExtension Ψ Y1 Y) : restrictDerivation Ψ Y = Y1 := by
  ext g
  rw [restrictDerivation_apply, h.2, killCompl_equiv_apply_straighteningInclusion]

theorem killCompl_mem_maximalIdeal {r : MvPowerSeries σ K} (hr : r ∈ maximalIdeal (MvPowerSeries σ K)) :
    killCompl (Function.Embedding.inl : (B ⊕ Fin c) ↪ (B ⊕ Fin c) ⊕ Fin a) (Ψ r) ∈
      maximalIdeal (MvPowerSeries (B ⊕ Fin c) K) := by
  rw [mvPowerSeries_mem_maximalIdeal_iff, ← coeff_zero_eq_constantCoeff_apply, coeff_killCompl, Finsupp.embDomain_zero,
    coeff_zero_eq_constantCoeff_apply, ← mvPowerSeries_mem_maximalIdeal_iff, algEquiv_mem_maximalIdeal_iff]
  exact hr

theorem killCompl_mem_maximalIdeal_iff (r : MvPowerSeries σ K) :
    killCompl (Function.Embedding.inl : (B ⊕ Fin c) ↪ (B ⊕ Fin c) ⊕ Fin a) (Ψ r) ∈
      maximalIdeal (MvPowerSeries (B ⊕ Fin c) K) ↔ r ∈ maximalIdeal (MvPowerSeries σ K) := by
  rw [mvPowerSeries_mem_maximalIdeal_iff, ← coeff_zero_eq_constantCoeff_apply, coeff_killCompl, Finsupp.embDomain_zero,
    coeff_zero_eq_constantCoeff_apply, ← mvPowerSeries_mem_maximalIdeal_iff, algEquiv_mem_maximalIdeal_iff]

theorem pderiv_w_apply_adjoinedVariable {D : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)} {t : Fin a}
    (hD : ∀ f, Ψ (D f) = MvPowerSeries.pderiv (R := K) (Sum.inr t) (Ψ f)) (s : Fin a) : D (adjoinedVariable Ψ s) = if s = t then 1 else 0 := by
  apply Ψ.injective
  rw [hD, adjoinedVariable, AlgEquiv.apply_symm_apply]
  by_cases hs : s = t
  · subst hs; rw [pderiv_X_self, if_pos rfl, map_one]
  · rw [pderiv_X_of_ne (by simpa using hs), if_neg hs, map_zero]

theorem pderiv_w_apply_straighteningInclusion {D : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)} {t : Fin a}
    (hD : ∀ f, Ψ (D f) = MvPowerSeries.pderiv (R := K) (Sum.inr t) (Ψ f)) (g : MvPowerSeries (B ⊕ Fin c) K) : D (straighteningInclusion Ψ g) = 0 := by
  apply Ψ.injective
  rw [hD, equiv_apply_straighteningInclusion, pderiv_inr_extendVariables, map_zero]

theorem exists_rep_pderiv_w_extension
    {TT : Submodule (MvPowerSeries σ K) (Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))}
    {TT' : Submodule (MvPowerSeries (B ⊕ Fin c) K)
      (Derivation K (MvPowerSeries (B ⊕ Fin c) K) (MvPowerSeries (B ⊕ Fin c) K))}
    {Ds : Fin a → Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)} {q' : ℕ}
    {b' : Fin q' → Derivation K (MvPowerSeries (B ⊕ Fin c) K) (MvPowerSeries (B ⊕ Fin c) K)} (hb' : IsBasisOfDerivationSubmodule K TT' b')
    {Y : Fin q' → Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)} (hY : ∀ k, IsCoeffwiseExtension Ψ (b' k) (Y k))
    (hspan : TT = Submodule.span (MvPowerSeries σ K) (Set.range Ds ∪ {Y | ∃ Y1 ∈ TT', IsCoeffwiseExtension Ψ Y1 Y}))
    {Z : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)} (hZ : Z ∈ TT) :
    ∃ (g : Fin a → MvPowerSeries σ K) (h : Fin q' → MvPowerSeries σ K), Z = ∑ t, g t • Ds t + ∑ k, h k • Y k := by
  rw [hspan] at hZ
  induction hZ using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨t, rfl⟩ | ⟨Y1, hY1, hE⟩
    · refine ⟨Pi.single t 1, 0, ?_⟩
      simp [Pi.single_apply, ite_smul]
    · obtain ⟨cY, hcY, -⟩ := hb'.2 Y1 hY1
      refine ⟨0, fun k => straighteningInclusion Ψ (cY k), ?_⟩
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add]
      exact isCoeffwiseExtension_unique hE (hcY ▸ isCoeffwiseExtension_sum hY cY)
  | zero => exact ⟨0, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨g, h, rfl⟩ := hx
    obtain ⟨g', h', rfl⟩ := hy
    refine ⟨g + g', h + h', ?_⟩
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    abel
  | smul r x _ hx =>
    obtain ⟨g, h, rfl⟩ := hx
    refine ⟨r • g, r • h, ?_⟩
    simp [Finset.smul_sum, smul_smul, smul_add]

theorem rep_pderiv_w_extension_apply {Ds : Fin a → Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)} {q' : ℕ}
    {Y : Fin q' → Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)} (g : Fin a → MvPowerSeries σ K)
    (h : Fin q' → MvPowerSeries σ K) (f : MvPowerSeries σ K) :
    (∑ t, g t • Ds t + ∑ k, h k • Y k) f = ∑ t, g t * Ds t f + ∑ k, h k * Y k f := by
  rw [Derivation.add_apply, derivation_finsetSum_apply, derivation_finsetSum_apply]
  simp [Derivation.smul_apply]

def restrictDerivationAddHom : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K) →+
    Derivation K (MvPowerSeries (B ⊕ Fin c) K) (MvPowerSeries (B ⊕ Fin c) K) :=
  AddMonoidHom.mk' (restrictDerivation Ψ) (restrictDerivation_add Ψ)

theorem restrictDerivationAddHom_apply (Y : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) : restrictDerivationAddHom Ψ Y = restrictDerivation Ψ Y := rfl

theorem restrictDerivation_rep_pderiv_w_extension {Ds : Fin a → Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)}
    (hDs : ∀ t f, Ψ (Ds t f) = MvPowerSeries.pderiv (R := K) (Sum.inr t) (Ψ f)) {q' : ℕ}
    {b' : Fin q' → Derivation K (MvPowerSeries (B ⊕ Fin c) K) (MvPowerSeries (B ⊕ Fin c) K)}
    {Y : Fin q' → Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)} (hY : ∀ k, IsCoeffwiseExtension Ψ (b' k) (Y k))
    (g : Fin a → MvPowerSeries σ K) (h : Fin q' → MvPowerSeries σ K) :
    restrictDerivation Ψ (∑ t, g t • Ds t + ∑ k, h k • Y k) =
      ∑ k, killCompl (Function.Embedding.inl : (B ⊕ Fin c) ↪ (B ⊕ Fin c) ⊕ Fin a) (Ψ (h k)) • b' k := by
  rw [← restrictDerivationAddHom_apply, map_add, map_sum, map_sum]
  simp only [restrictDerivationAddHom_apply, restrictDerivation_smul, restrictDerivation_eq_zero_of_pderiv_w Ψ (hDs _), restrictDerivation_of_isCoeffwiseExtension Ψ (hY _), smul_zero, Finset.sum_const_zero,
    zero_add]

end Trans

theorem isotropy_conormal_of_powerSeries_splitting : PowerSeriesExtensionPreservesStronglyGood.{u, v} := by
  intro K _ _ _ σ _ _ B TT c a q Ψ TT' Ds hTT' hM' hDs hDsT hExtT hspan
  obtain ⟨-, -, h3, h4, h5⟩ := isotropy_conormal_of_vanishing_at_origin K (B ⊕ Fin c) TT' hM'
  obtain ⟨b0, hb0⟩ := hTT'.2.1
  set Y0 : Fin q → Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K) := fun k => coeffwiseExtension Ψ (b0 k) with hY0
  have hY0e : ∀ k, IsCoeffwiseExtension Ψ (b0 k) (Y0 k) := fun k => isCoeffwiseExtension_coeffwiseExtension Ψ (b0 k)
  have hYm : ∀ Y1 ∈ TT', ∀ Y, IsCoeffwiseExtension Ψ Y1 Y → ∀ f, Y f ∈ maximalIdeal (MvPowerSeries σ K) :=
    fun Y1 hY1 Y hY => derivation_mem_maximalIdeal_of_adjoinedVariable_straighteningInclusion Ψ Y (fun t => by rw [hY.1 t]; exact zero_mem _)
      (fun j => by rw [hY.2]; exact straighteningInclusion_mem_maximalIdeal Ψ (hM' Y1 hY1 _))
  have hTm : ∀ T ∈ TT, ∀ j, T (straighteningInclusion Ψ (X j)) ∈ maximalIdeal (MvPowerSeries σ K) := by
    intro T hT j
    obtain ⟨g, h, rfl⟩ := exists_rep_pderiv_w_extension Ψ hb0 hY0e hspan hT
    rw [rep_pderiv_w_extension_apply]
    simp only [pderiv_w_apply_straighteningInclusion Ψ (hDs _), MulZeroClass.mul_zero, Finset.sum_const_zero, zero_add]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (hYm _ (hb0.1 k) _ (hY0e k) _)
  have hrestrT : ∀ Z ∈ TT, restrictDerivation Ψ Z ∈ TT' := by
    intro Z hZ
    obtain ⟨g, h, rfl⟩ := exists_rep_pderiv_w_extension Ψ hb0 hY0e hspan hZ
    rw [restrictDerivation_rep_pderiv_w_extension Ψ hDs hY0e]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hb0.1 k)
  have hrestrM : ∀ Z ∈ maximalIdeal (MvPowerSeries σ K) • TT,
      restrictDerivation Ψ Z ∈ maximalIdeal (MvPowerSeries (B ⊕ Fin c) K) • TT' := by
    intro Z hZ
    refine Submodule.smul_induction_on (p := fun Z =>
      restrictDerivation Ψ Z ∈ maximalIdeal (MvPowerSeries (B ⊕ Fin c) K) • TT') hZ ?_ ?_
    · intro r hr T hT
      rw [restrictDerivation_smul]
      exact Submodule.smul_mem_smul (killCompl_mem_maximalIdeal Ψ hr) (hrestrT T hT)
    · intro x y hx hy
      rw [restrictDerivation_add]; exact add_mem hx hy

  have hii : ∀ (q' : ℕ) (b' : Fin q' → Derivation K (MvPowerSeries (B ⊕ Fin c) K) (MvPowerSeries (B ⊕ Fin c) K)),
      IsBasisOfDerivationSubmodule K TT' b' → ∀ Y : Fin q' → Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K),
        (∀ k, IsCoeffwiseExtension Ψ (b' k) (Y k)) → IsSingularDerivationBasis TT Y := by
    intro q' b' hb' Y hY
    refine ⟨fun k => ⟨hExtT _ (hb'.1 k) _ (hY k), hYm _ (hb'.1 k) _ (hY k)⟩, ?_, ?_⟩
    · intro Z hZ
      obtain ⟨g, h, hgh⟩ := exists_rep_pderiv_w_extension Ψ hb' hY hspan hZ.1
      have hg : ∀ t, g t ∈ maximalIdeal (MvPowerSeries σ K) := by
        intro t
        have := hZ.2 (adjoinedVariable Ψ t)
        rw [hgh, rep_pderiv_w_extension_apply] at this
        simp only [pderiv_w_apply_adjoinedVariable Ψ (hDs _), (hY _).1, MulZeroClass.mul_zero, Finset.sum_const_zero, add_zero, mul_ite, _root_.mul_one,
          Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
        exact this
      refine ⟨fun k => (C (constantCoeff (h k)) : MvPowerSeries σ K), ?_⟩
      have e : Z - ∑ k, (C (constantCoeff (h k)) : MvPowerSeries σ K) • Y k =
          ∑ t, g t • Ds t + ∑ k, (h k - (C (constantCoeff (h k)) : MvPowerSeries σ K)) • Y k := by
        rw [hgh]
        simp only [sub_smul, Finset.sum_sub_distrib]
        abel
      rw [e]
      exact add_mem (Submodule.sum_mem _ fun t _ => Submodule.smul_mem_smul (hg t) (hDsT t))
        (Submodule.sum_mem _ fun k _ => Submodule.smul_mem_smul (mvPowerSeries_sub_C_constantCoeff_mem_maximalIdeal _) (hExtT _ (hb'.1 k) _ (hY k)))
    · intro β hβ k
      have h1 := hrestrM _ hβ
      have e : restrictDerivation Ψ (∑ k, β k • Y k) =
          ∑ k, killCompl (Function.Embedding.inl : (B ⊕ Fin c) ↪ (B ⊕ Fin c) ⊕ Fin a) (Ψ (β k)) • b' k := by
        have := restrictDerivation_rep_pderiv_w_extension Ψ hDs hY 0 β
        simpa using this
      rw [e] at h1
      exact (killCompl_mem_maximalIdeal_iff Ψ _).1 ((h3 q' b' hb').2.2 _ h1 k)

  have hcc : ∀ (c0 : ℕ) (e : Fin c0 ≃ B ⊕ Fin c), IsInvariantCotangentBasis TT (fun i => straighteningInclusion Ψ (X (e i))) := by
    intro c0 e
    refine ⟨fun i => ⟨straighteningInclusion_mem_maximalIdeal Ψ (mvPowerSeries_X_mem_maximalIdeal _), fun T hT => hTm T hT _⟩, ?_, ?_⟩
    · intro g hg
      set G := Ψ g with hG
      have hGm : G ∈ maximalIdeal (MvPowerSeries ((B ⊕ Fin c) ⊕ Fin a) K) := (algEquiv_mem_maximalIdeal_iff Ψ g).2 hg.1
      have hL : ∀ t, constantCoeff (MvPowerSeries.pderiv (R := K) (Sum.inr t) G) = 0 := by
        intro t
        rw [hG, ← hDs, ← mvPowerSeries_mem_maximalIdeal_iff, algEquiv_mem_maximalIdeal_iff]
        exact hg.2 _ (hDsT t)
      have hsq := sub_linearTerm_mem_sq G hGm
      rw [Fintype.sum_sum_type] at hsq
      simp only [hL, map_zero, MulZeroClass.zero_mul, Finset.sum_const_zero, add_zero] at hsq
      have h2 := algHom_mem_maximalIdeal_sq (Ψ.symm : MvPowerSeries ((B ⊕ Fin c) ⊕ Fin a) K →ₐ[K] MvPowerSeries σ K)
        (fun f hf => by
          rw [AlgEquiv.coe_toAlgHom, ← algEquiv_mem_maximalIdeal_iff Ψ, AlgEquiv.apply_symm_apply]; exact hf) hsq
      refine ⟨fun i => C (constantCoeff (MvPowerSeries.pderiv (R := K) (Sum.inl (e i)) G)), ?_⟩
      rw [AlgEquiv.coe_toAlgHom, map_sub, map_sum, hG, AlgEquiv.symm_apply_apply] at h2
      rw [← Equiv.sum_comp e (fun j => Ψ.symm (C (constantCoeff (MvPowerSeries.pderiv (R := K) (Sum.inl j) (Ψ g))) *
        X (Sum.inl j)))] at h2
      convert h2 using 3 with i
      show C (constantCoeff (MvPowerSeries.pderiv (R := K) (Sum.inl (e i)) G)) * straighteningInclusion Ψ (X (e i)) = _
      rw [straighteningInclusion_X, map_mul, mvPowerSeries_C_eq_algebraMap, mvPowerSeries_C_eq_algebraMap, AlgEquiv.commutes, hG]
    · intro β hβ i
      have h1 := algHom_mem_maximalIdeal_sq (Ψ : MvPowerSeries σ K →ₐ[K] MvPowerSeries ((B ⊕ Fin c) ⊕ Fin a) K)
        (fun f hf => by rw [AlgEquiv.coe_toAlgHom, algEquiv_mem_maximalIdeal_iff]; exact hf) hβ
      set b'' : (B ⊕ Fin c) ⊕ Fin a → MvPowerSeries ((B ⊕ Fin c) ⊕ Fin a) K :=
        Sum.elim (fun j => Ψ (β (e.symm j))) 0 with hb''
      have e1 : (Ψ : MvPowerSeries σ K →ₐ[K] MvPowerSeries ((B ⊕ Fin c) ⊕ Fin a) K)
          (∑ i, β i * straighteningInclusion Ψ (X (e i))) = ∑ s, b'' s * X s := by
        rw [Fintype.sum_sum_type, AlgEquiv.coe_toAlgHom, map_sum]
        simp only [hb'', Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, MulZeroClass.zero_mul, Finset.sum_const_zero, add_zero]
        rw [← Equiv.sum_comp e (fun j => Ψ (β (e.symm j)) * X (Sum.inl j))]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, straighteningInclusion_X, AlgEquiv.apply_symm_apply, Equiv.symm_apply_apply]
      rw [e1] at h1
      have h2 := constantCoeff_pderiv_of_mem_sq (Sum.inl (e i)) h1
      rw [constantCoeff_pderiv_sum_mul_X] at h2
      simp only [hb'', Sum.elim_inl, Equiv.symm_apply_apply] at h2
      rw [← algEquiv_mem_maximalIdeal_iff Ψ, mvPowerSeries_mem_maximalIdeal_iff]
      exact h2

  have hact : ∀ Y1 ∈ TT', ∀ Y, IsCoeffwiseExtension Ψ Y1 Y → ∀ i,
      Y (straighteningInclusion Ψ (X i)) - ∑ l, C (linearPartMatrix K Y1 i l) * straighteningInclusion Ψ (X l) ∈ maximalIdeal (MvPowerSeries σ K) ^ 2 := by
    intro Y1 hY1 Y hY i
    have := straighteningInclusion_mem_maximalIdeal_sq Ψ (h5 Y1 hY1 i)
    rw [straighteningInclusion_sub, straighteningInclusion_sum] at this
    rw [hY.2]
    simpa only [straighteningInclusion_mul, straighteningInclusion_C] using this
  refine ⟨fun Y1 => ⟨coeffwiseExtension Ψ Y1, isCoeffwiseExtension_coeffwiseExtension Ψ Y1⟩, hii, hcc, hact, ?_⟩

  set e : Fin (Fintype.card (B ⊕ Fin c)) ≃ B ⊕ Fin c := (Fintype.equivFin (B ⊕ Fin c)).symm with he
  set A : Fin q → Matrix (Fin (Fintype.card (B ⊕ Fin c))) (Fin (Fintype.card (B ⊕ Fin c))) K := fun j =>
    Matrix.reindexAlgEquiv K K e.symm (linearPartMatrix K (b0 j)) with hA
  have hw : IsActionWitness TT Y0 (fun i => straighteningInclusion Ψ (X (e i)))
      (fun j i l => algebraMap K (MvPowerSeries σ K) (A j i l)) := by
    refine ⟨hii q b0 hb0 Y0 hY0e, hcc _ e, fun j i => ?_⟩
    have h := hact (b0 j) (hb0.1 j) (Y0 j) (hY0e j) (e i)
    rw [← Equiv.sum_comp e (fun l => C (linearPartMatrix K (b0 j) (e i) l) * straighteningInclusion Ψ (X l))] at h
    simpa [hA, Matrix.reindexAlgEquiv_apply, MvPowerSeries.algebraMap_apply] using h
  rw [isStronglyGood_iff_of_residueField_isAlgClosed mvPowerSeries_residue_algebraMap_surjective A hw, isStronglyGood_iff_no_nilpotent_linearPartMatrix_combination K (B ⊕ Fin c) TT' hM' q b0 hb0]
  have hsum : ∀ cv : Fin q → K, ∑ j, cv j • A j = Matrix.reindexAlgEquiv K K e.symm (∑ j, cv j • linearPartMatrix K (b0 j)) := by
    intro cv
    simp [hA, map_sum, map_smul]
  simp only [hsum, matrix_isNilpotent_reindexAlgEquiv_iff]

end

end Foliation.AllRanks.Local.GoodLocus
