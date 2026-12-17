import Foliation.AllRanks.Global.LocalGoodness.LogTangentLocalisation
import Foliation.AllRanks.Global.InvariantIdeals.BaseChangeOfFoliation
import Foliation.AllRanks.Global.InvariantIdeals.AdmissibleCoverFiniteness

universe u

namespace Foliation.AllRanks.Global.LocalGoodness

open Desingularization.LogRegularModels Compat.Torification InvariantIdeals Statement.RationalCharts

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

noncomputable abbrev algebraFrac (C : Subalgebra k E) : Algebra C (fractionFieldIn C) :=
  algebraOfLe (fractionFieldIn C) C (fun a ha => IntermediateField.subset_adjoin k _ ha)

attribute [local instance] algebraFrac

instance instIsScalarTowerFracE (C : Subalgebra k E) : IsScalarTower C (fractionFieldIn C) (Derivation k E E) :=
  ⟨fun c x θ => Derivation.ext fun a => by
    show ((c • x : fractionFieldIn C) : E) * θ a = (c : E) * ((x : E) * θ a)
    rw [Algebra.smul_def]
    show ((c : E) * (x : E)) * θ a = (c : E) * ((x : E) * θ a)
    rw [mul_assoc]⟩

set_option synthInstance.maxHeartbeats 200000

variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K))

def fracPreservingSubmodule (C : Subalgebra k E) : Submodule (fractionFieldIn C) (Derivation k E E) where
  carrier := {θ | θ ∈ extendedFoliation K F ∧ θ ∈ derivationsPreserving (fractionFieldIn C)}
  add_mem' {a b} ha hb := ⟨add_mem ha.1 hb.1, fun x hx => by
    rw [Derivation.add_apply]; exact add_mem (ha.2 x hx) (hb.2 x hx)⟩
  zero_mem' := ⟨zero_mem _, fun x _ => by rw [Derivation.zero_apply]; exact zero_mem _⟩
  smul_mem' c θ hθ := by
    have e : c • θ = (c : E) • θ := Derivation.ext fun _ => rfl
    rw [e]
    exact ⟨Submodule.smul_mem _ _ hθ.1, fun x hx => by
      rw [Derivation.smul_apply, smul_eq_mul]; exact mul_mem c.2 (hθ.2 x hx)⟩

theorem finrank_fracPreservingSubmodule [CharZero k] (hK : Algebra.IsAlgebraic K E) (C : Subalgebra k E) (hKC : K ≤ fractionFieldIn C)
    [Module.Finite K F] : Module.finrank (fractionFieldIn C) (fracPreservingSubmodule K F C) = Module.finrank K F := by
  obtain ⟨θ, hli, hiff⟩ := extendedFoliation_inter_derivationsPreserving K (fractionFieldIn C) hK hKC F
  have hmem : ∀ i, θ i ∈ fracPreservingSubmodule K F C := fun i => (hiff (θ i)).2
    ⟨fun j => if j = i then 1 else 0, fun j => by by_cases h : j = i <;> simp [h],
      by simp [ite_smul, Finset.sum_ite_eq']⟩
  let b : Fin (Module.finrank K F) → fracPreservingSubmodule K F C := fun i => ⟨θ i, hmem i⟩
  have hli' : LinearIndependent (fractionFieldIn C) b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h1 : ∑ j, ((g j : fractionFieldIn C) : E) • θ j = 0 := by
      have h := congrArg Subtype.val hg
      rw [Submodule.coe_sum, Submodule.coe_zero] at h
      rw [← h]
      exact Finset.sum_congr rfl (fun j _ => Derivation.ext fun _ => rfl)
    exact Subtype.ext (Fintype.linearIndependent_iff.1 hli (fun j => (g j : E)) h1 i)
  have hsp : ⊤ ≤ Submodule.span (fractionFieldIn C) (Set.range b) := by
    rintro ⟨η, hη⟩ -
    obtain ⟨c, hc, he⟩ := (hiff η).1 hη
    subst he
    have : (⟨∑ i, c i • θ i, hη⟩ : fracPreservingSubmodule K F C) = ∑ i, (⟨c i, hc i⟩ : fractionFieldIn C) • b i := by
      apply Subtype.ext
      show ∑ i, c i • θ i = ((∑ i, (⟨c i, hc i⟩ : fractionFieldIn C) • b i : fracPreservingSubmodule K F C) : Derivation k E E)
      rw [Submodule.coe_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      show c i • θ i = (((⟨c i, hc i⟩ : fractionFieldIn C) • b i : fracPreservingSubmodule K F C) : Derivation k E E)
      exact Derivation.ext fun _ => rfl
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli' hsp), Fintype.card_fin]

def inclusionFracSpan (C : Subalgebra k E) (P : Set E) : logDerivationExtensionSubmodule K F C P →ₗ[C] fracPreservingSubmodule K F C where
  toFun θ := ⟨θ.1, ((mem_foliationLogDerivationExtensions_iff K F C P θ.1).1 θ.2).1,
    fun _ ha => der_mem_fractionFieldIn C θ.1 ((mem_foliationLogDerivationExtensions_iff K F C P θ.1).1 θ.2).2.1 ha⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem exists_smul_mem_foliationLogDerivationExtensions (C : Subalgebra k E) (hfg : C.FG) {P : Set E} (hPC : P ⊆ C)
    {η : Derivation k E E} (hη : η ∈ fracPreservingSubmodule K F C) : ∃ d ∈ C, d ≠ 0 ∧ d • η ∈ foliationLogDerivationExtensions K F C P := by
  classical
  obtain ⟨s, hs⟩ := hfg
  have hsC : ∀ x ∈ s, x ∈ C := fun x hx => hs ▸ Algebra.subset_adjoin hx
  have hden : ∀ x ∈ s, ∃ a ∈ C, ∃ b ∈ C, b ≠ 0 ∧ η x = a / b := fun x hx =>
    exists_div_ne_zero_of_mem_fractionFieldIn _ (hη.2 x (IntermediateField.subset_adjoin k _ (hsC x hx)))
  choose! a ha b hb hb0 he using hden
  set d1 := ∏ x ∈ s, b x with hd1
  have hd1C : d1 ∈ C := prod_mem fun x hx => hb x hx
  have hd10 : d1 ≠ 0 := Finset.prod_ne_zero_iff.2 fun x hx => hb0 x hx
  have hgen : ∀ x ∈ s, d1 * η x ∈ C := by
    intro x hx
    rw [hd1, ← Finset.mul_prod_erase s b hx, he x hx]
    have e : (b x * ∏ y ∈ s.erase x, b y) * (a x / b x) = (∏ y ∈ s.erase x, b y) * a x := by
      field_simp [hb0 x hx]
    rw [e]
    exact mul_mem (prod_mem fun y hy => hb y (Finset.mem_of_mem_erase hy)) (ha x hx)
  have hd1pres : ∀ c ∈ C, d1 * η c ∈ C := by
    intro c hc
    rw [← hs] at hc
    induction hc using Algebra.adjoin_induction with
    | mem y hy => exact hgen y hy
    | algebraMap r => rw [Derivation.map_algebraMap, mul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add, mul_add]; exact add_mem hx hy
    | mul x y hx' hy' hx hy =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add]
      have e1 : d1 * (x * η y) = x * (d1 * η y) := by ring
      have e2 : d1 * (y * η x) = y * (d1 * η x) := by ring
      rw [e1, e2]
      exact add_mem (mul_mem (hs ▸ hx') hy) (mul_mem (hs ▸ hy') hx)
  by_cases hq : ∃ q ∈ spanIn C P, q ≠ 0
  · obtain ⟨q, hqP, hq0⟩ := hq
    have hqC : q ∈ C := spanIn_sub C hPC hqP
    refine ⟨q * d1, mul_mem hqC hd1C, mul_ne_zero hq0 hd10, ?_⟩
    rw [mem_foliationLogDerivationExtensions_iff]
    refine ⟨Submodule.smul_mem _ _ hη.1, fun c hc => ?_, fun x hx _ => ?_⟩
    · rw [Derivation.smul_apply, smul_eq_mul, mul_assoc]; exact mul_mem hqC (hd1pres c hc)
    · rw [Derivation.smul_apply, smul_eq_mul, mul_assoc, mul_comm]
      have := Submodule.smul_mem (Submodule.span C P) (⟨d1 * η x, hd1pres x hx⟩ : C) hqP
      rwa [Subalgebra.smul_def, smul_eq_mul] at this
  · push_neg at hq
    refine ⟨d1, hd1C, hd10, ?_⟩
    rw [mem_foliationLogDerivationExtensions_iff]
    refine ⟨Submodule.smul_mem _ _ hη.1, fun c hc => ?_, fun x _ hxP => ?_⟩
    · rw [Derivation.smul_apply, smul_eq_mul]; exact hd1pres c hc
    · rw [hq x hxP, map_zero]; exact zero_mem (Submodule.span C P)

theorem isLocalizedModule_inclusionFracSpan (C : Subalgebra k E) (hfg : C.FG) {P : Set E} (hPC : P ⊆ C) :
    IsLocalizedModule (nonZeroDivisors C) (inclusionFracSpan K F C P) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨s, hs⟩
    have hs0 : (s : E) ≠ 0 := fun h => (mem_nonZeroDivisors_iff_ne_zero.1 hs) (Subtype.ext h)
    rw [Module.End.isUnit_iff]
    constructor
    · intro x y h
      rw [Module.algebraMap_end_apply, Module.algebraMap_end_apply] at h
      apply Subtype.ext
      have h' := congrArg Subtype.val h
      have e : ∀ θ : Derivation k E E, s • θ = (s : E) • θ := fun θ => Derivation.ext fun _ => rfl
      change s • x.1 = s • y.1 at h'
      rw [e, e] at h'
      exact smul_right_injective _ hs0 h'
    · rintro ⟨θ, hθ⟩
      have hinv : (s : E)⁻¹ ∈ fractionFieldIn C := inv_mem (IntermediateField.subset_adjoin k _ s.2)
      refine ⟨(⟨(s : E)⁻¹, hinv⟩ : fractionFieldIn C) • ⟨θ, hθ⟩, ?_⟩
      rw [Module.algebraMap_end_apply]
      apply Subtype.ext
      show s • ((s : E)⁻¹ • θ) = θ
      have e : s • ((s : E)⁻¹ • θ) = (s : E) • ((s : E)⁻¹ • θ) := Derivation.ext fun _ => rfl
      rw [e, smul_smul, mul_inv_cancel₀ hs0, one_smul]
  · rintro ⟨η, hη⟩
    obtain ⟨d, hd, hd0, hdη⟩ := exists_smul_mem_foliationLogDerivationExtensions K F C hfg hPC hη
    have hdnz : (⟨d, hd⟩ : C) ∈ nonZeroDivisors C :=
      mem_nonZeroDivisors_of_ne_zero (fun h => hd0 (congrArg Subtype.val h))
    refine ⟨(⟨d • η, hdη⟩, ⟨⟨d, hd⟩, hdnz⟩), Subtype.ext ?_⟩
    show (⟨d, hd⟩ : C) • η = d • η
    exact Derivation.ext fun _ => rfl
  · intro a b h
    refine ⟨1, ?_⟩
    rw [one_smul, one_smul]
    have h' : ((inclusionFracSpan K F C P a : fracPreservingSubmodule K F C) : Derivation k E E) = ((inclusionFracSpan K F C P b : fracPreservingSubmodule K F C) : Derivation k E E) := by
      rw [h]
    exact Subtype.ext h'

set_option maxHeartbeats 1000000 in

theorem finrank_tsharp [CharZero k] (hK : Algebra.IsAlgebraic K E) [Module.Finite K F] (C : Subalgebra k E)
    (hfg : C.FG) (hKC : K ≤ fractionFieldIn C) {P : Set E} (hPC : P ⊆ C) :
    Module.finrank C (foliationLogDerivations K F C P) = Module.finrank K F := by
  haveI : IsFractionRing C (fractionFieldIn C) :=
    algebraOfLe_isFractionRing (fractionFieldIn C) C (fun a ha => IntermediateField.subset_adjoin k _ ha) (fun x hx => exists_div_ne_zero_of_mem_fractionFieldIn x hx)
  haveI := isLocalizedModule_inclusionFracSpan K F C hfg hPC
  have h1 := (restrictLinearEquiv K hK F C P hKC).finrank_eq
  have h2 := IsLocalizedModule.finrank_eq (nonZeroDivisors C) (inclusionFracSpan K F C P) le_rfl
  have h3 := IsLocalization.finrank_eq (fractionFieldIn C) (nonZeroDivisors C) (N := fracPreservingSubmodule K F C) le_rfl
  rw [← h1, ← h2, ← h3]
  exact finrank_fracPreservingSubmodule K F hK C hKC

end Foliation.AllRanks.Global.LocalGoodness
