import Foliation.AllRanks.Global.LocalGoodness.ListedPieceStatements
import Foliation.AllRanks.Global.KummerCharts.KummerChartAdmissibleCover
import Foliation.AllRanks.Global.InvariantIdeals.LogarithmicDerivationsExtended
import Foliation.AllRanks.Global.InvariantIdeals.SeidenbergBlowupCharts

universe u

namespace Foliation.AllRanks.Global.LocalGoodness

open Desingularization.LogRegularModels Compat.Torification InvariantIdeals Statement.RationalCharts

section Loc

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

abbrev algebraAway (C : Subalgebra k E) (g : E) : Algebra C (awayIn C g) :=
  (Subalgebra.inclusion (KummerCharts.le_awayIn C g)).toRingHom.toAlgebra

theorem mem_span_iff_spanIn {C : Subalgebra k E} {P : Set E} {x : E} :
    x ∈ spanIn C P ↔ x ∈ Submodule.span C P := Iff.rfl

theorem derivation_inv_mem_awayIn (C : Subalgebra k E) (θ : Derivation k E E) {g : E} (hg : g ∈ C) (hg0 : g ≠ 0)
    (hθ : ∀ c ∈ C, θ c ∈ C) : θ g⁻¹ ∈ awayIn C g := by
  have h := derivation_div θ 1 g hg0
  rw [one_div, Derivation.map_one_eq_zero, zero_div, zero_sub] at h
  rw [h]
  have hi := KummerCharts.inv_mem_awayIn C g
  have hθg : θ g ∈ awayIn C g := KummerCharts.le_awayIn C g (hθ g hg)
  exact neg_mem (mul_mem hi (by rw [div_eq_mul_inv]; exact mul_mem hθg hi))

theorem derivation_mapsTo_awayIn (C : Subalgebra k E) (θ : Derivation k E E) {g : E} (hg : g ∈ C) (hg0 : g ≠ 0)
    (hθ : ∀ c ∈ C, θ c ∈ C) : ∀ x ∈ awayIn C g, θ x ∈ awayIn C g := by
  intro x hx
  unfold awayIn at hx
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with hy | hy
    · exact KummerCharts.le_awayIn C g (hθ y hy)
    · rw [Set.mem_singleton_iff] at hy
      rw [hy]; exact derivation_inv_mem_awayIn C θ hg hg0 hθ
  | algebraMap r => rw [Derivation.map_algebraMap]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

theorem derivation_mapsTo_spanIn_awayIn (C : Subalgebra k E) (θ : Derivation k E E) {g : E} (hg : g ∈ C) (hg0 : g ≠ 0)
    {P : Set E} (hPC : P ⊆ C) (hθ : ∀ c ∈ C, θ c ∈ C) (hθP : ∀ x ∈ C, x ∈ spanIn C P → θ x ∈ spanIn C P) :
    ∀ x ∈ awayIn C g, x ∈ spanIn (awayIn C g) P → θ x ∈ spanIn (awayIn C g) P := by
  intro x hxC hx
  clear hxC
  change x ∈ Submodule.span (awayIn C g) P at hx
  change θ x ∈ Submodule.span (awayIn C g) P
  induction hx using Submodule.span_induction with
  | mem y hy =>
    have h1 := hθP y (hPC hy) (Submodule.subset_span hy)
    exact spanIn_mono_ring (KummerCharts.le_awayIn C g) h1
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x hx' hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    refine add_mem ?_ ?_
    · exact Submodule.smul_mem _ a hx
    · have ha : θ (a : E) ∈ awayIn C g := derivation_mapsTo_awayIn C θ hg hg0 hθ a a.2
      have := Submodule.smul_mem _ (⟨θ a, ha⟩ : awayIn C g) hx'
      rwa [Subalgebra.smul_def, smul_eq_mul, mul_comm] at this

theorem foliationLogDerivationExtensions_subset_awayIn (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (C : Subalgebra k E)
    {g : E} (hg : g ∈ C) (hg0 : g ≠ 0) {P : Set E} (hPC : P ⊆ C) :
    foliationLogDerivationExtensions K F C P ⊆ foliationLogDerivationExtensions K F (awayIn C g) P := by
  intro θ hθ
  rw [mem_foliationLogDerivationExtensions_iff] at hθ ⊢
  exact ⟨hθ.1, derivation_mapsTo_awayIn C θ hg hg0 hθ.2.1, derivation_mapsTo_spanIn_awayIn C θ hg hg0 hPC hθ.2.1 hθ.2.2⟩

theorem exists_pow_mul_mem_span (C : Subalgebra k E) {g : E} (hg : g ∈ C) (hg0 : g ≠ 0) {P : Set E} {z : E}
    (hz : z ∈ spanIn (awayIn C g) P) : ∃ M : ℕ, g ^ M * z ∈ spanIn C P := by
  change z ∈ Submodule.span (awayIn C g) P at hz
  induction hz using Submodule.span_induction with
  | mem y hy => exact ⟨0, by rw [pow_zero, one_mul]; exact Submodule.subset_span hy⟩
  | zero => exact ⟨0, by rw [mul_zero]; exact zero_mem (Submodule.span C P)⟩
  | add x y _ _ hx hy =>
    obtain ⟨M₁, h₁⟩ := hx
    obtain ⟨M₂, h₂⟩ := hy
    refine ⟨M₁ + M₂, ?_⟩
    have e : g ^ (M₁ + M₂) * (x + y) = g ^ M₂ * (g ^ M₁ * x) + g ^ M₁ * (g ^ M₂ * y) := by ring
    rw [e]
    have hg2 : (⟨g ^ M₂, pow_mem hg _⟩ : C) • (g ^ M₁ * x) ∈ Submodule.span C P := Submodule.smul_mem _ _ h₁
    have hg1 : (⟨g ^ M₁, pow_mem hg _⟩ : C) • (g ^ M₂ * y) ∈ Submodule.span C P := Submodule.smul_mem _ _ h₂
    exact add_mem hg2 hg1
  | smul a x _ hx =>
    obtain ⟨M, hM⟩ := hx
    obtain ⟨a', ha', n, hn⟩ := KummerCharts.exists_eq_div_pow_of_mem_awayIn C g hg hg0 a.2
    refine ⟨n + M, ?_⟩
    have e : g ^ (n + M) * (a • x) = a' * (g ^ M * x) := by
      rw [Subalgebra.smul_def, smul_eq_mul, hn, pow_add]; field_simp
    rw [e]
    have := Submodule.smul_mem (Submodule.span C P) (⟨a', ha'⟩ : C) hM
    rwa [Subalgebra.smul_def, smul_eq_mul] at this

end Loc

section Loc2

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem exists_pow_mul_mem (C : Subalgebra k E) {g : E} (hg : g ∈ C) (hg0 : g ≠ 0) {z : E}
    (hz : z ∈ awayIn C g) : ∃ n : ℕ, g ^ n * z ∈ C := by
  obtain ⟨a, ha, n, rfl⟩ := KummerCharts.exists_eq_div_pow_of_mem_awayIn C g hg hg0 hz
  exact ⟨n, by rw [mul_div_cancel₀ _ (pow_ne_zero _ hg0)]; exact ha⟩

theorem pow_mul_mem_of_le (C : Subalgebra k E) {g : E} (hg : g ∈ C) {n N : ℕ} (h : n ≤ N) {z : E}
    (hz : g ^ n * z ∈ C) : g ^ N * z ∈ C := by
  have e : g ^ N * z = g ^ (N - n) * (g ^ n * z) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel h]
  rw [e]; exact mul_mem (pow_mem hg _) hz

theorem pow_mul_mem_span_of_le (C : Subalgebra k E) {g : E} (hg : g ∈ C) {P : Set E} {n N : ℕ} (h : n ≤ N)
    {z : E} (hz : g ^ n * z ∈ spanIn C P) : g ^ N * z ∈ spanIn C P := by
  have e : g ^ N * z = g ^ (N - n) * (g ^ n * z) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel h]
  rw [e]
  have := Submodule.smul_mem (Submodule.span C P) (⟨g ^ (N - n), pow_mem hg _⟩ : C) hz
  rwa [Subalgebra.smul_def, smul_eq_mul] at this

theorem exists_pow_smul_mem_foliationLogDerivationExtensions (K : IntermediateField k E) (F : Submodule K (Derivation k K K))
    (C : Subalgebra k E) (hfg : C.FG) {g : E} (hg : g ∈ C) (hg0 : g ≠ 0) {P : Set E} (hPC : P ⊆ C)
    {θ : Derivation k E E} (hθ : θ ∈ foliationLogDerivationExtensions K F (awayIn C g) P) :
    ∃ N : ℕ, (g ^ N) • θ ∈ foliationLogDerivationExtensions K F C P := by
  rw [mem_foliationLogDerivationExtensions_iff] at hθ
  obtain ⟨hF, hC, hS⟩ := hθ
  have hfg' := hfg
  obtain ⟨s, hs⟩ := hfg
  haveI : Algebra.FiniteType k C := (Subalgebra.fg_iff_finiteType C).1 hfg'
  haveI : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing k C
  obtain ⟨T, hT⟩ := (IsNoetherian.noetherian (boundaryIdeal C P) : (boundaryIdeal C P).FG)
  have hsC : ∀ x ∈ s, x ∈ C := fun x hx => hs ▸ Algebra.subset_adjoin hx
  have hTP : ∀ t ∈ T, (t : E) ∈ spanIn C P := fun t ht =>
    (mem_boundaryIdeal_iff C P hPC t).1 (hT ▸ Ideal.subset_span ht)
  have h1 : ∀ x ∈ s, ∃ n : ℕ, g ^ n * θ x ∈ C := fun x hx =>
    exists_pow_mul_mem C hg hg0 (hC x (KummerCharts.le_awayIn C g (hsC x hx)))
  have h2 : ∀ t ∈ T, ∃ n : ℕ, g ^ n * θ t ∈ spanIn C P := fun t ht =>
    exists_pow_mul_mem_span C hg hg0 (hS t (KummerCharts.le_awayIn C g t.2) (spanIn_mono_ring (KummerCharts.le_awayIn C g) (hTP t ht)))
  choose! n1 hn1 using h1
  choose! n2 hn2 using h2
  refine ⟨s.sum n1 + T.sum n2, ?_⟩
  set N := s.sum n1 + T.sum n2 with hN
  have hv : ∀ x, ((g ^ N) • θ) x = g ^ N * θ x := fun x => by rw [Derivation.smul_apply, smul_eq_mul]
  have hCN : ∀ c ∈ C, g ^ N * θ c ∈ C := by
    intro c hc
    rw [← hs] at hc
    induction hc using Algebra.adjoin_induction with
    | mem y hy =>
      exact pow_mul_mem_of_le C hg (le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hy)
        (Nat.le_add_right _ _)) (hn1 y hy)
    | algebraMap r => rw [Derivation.map_algebraMap, mul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add, mul_add]; exact add_mem hx hy
    | mul x y hx' hy' hx hy =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add]
      have e1 : g ^ N * (x * θ y) = x * (g ^ N * θ y) := by ring
      have e2 : g ^ N * (y * θ x) = y * (g ^ N * θ x) := by ring
      rw [e1, e2]
      exact add_mem (mul_mem (hs ▸ hx') hy) (mul_mem (hs ▸ hy') hx)
  rw [mem_foliationLogDerivationExtensions_iff]
  refine ⟨Submodule.smul_mem _ _ hF, fun c hc => by rw [hv]; exact hCN c hc, ?_⟩
  intro x hx hxP
  rw [hv]
  have hmem : (⟨x, hx⟩ : C) ∈ Submodule.span C (T : Set C) := by
    rw [hT]; exact (mem_boundaryIdeal_iff C P hPC ⟨x, hx⟩).2 hxP
  suffices H : ∀ y : C, y ∈ Submodule.span C (T : Set C) → g ^ N * θ y ∈ spanIn C P from H _ hmem
  intro y hy
  induction hy using Submodule.span_induction with
  | mem t ht =>
    exact pow_mul_mem_span_of_le C hg (le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ht)
      (Nat.le_add_left _ _)) (hn2 t ht)
  | zero => rw [ZeroMemClass.coe_zero, map_zero, mul_zero]; exact zero_mem (Submodule.span C P)
  | add x y _ _ hx hy => rw [Subalgebra.coe_add, map_add, mul_add]; exact add_mem hx hy
  | smul a y hy' hy =>
    rw [smul_eq_mul, Subalgebra.coe_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add]
    have e1 : g ^ N * ((a : E) * θ y) = (a : E) * (g ^ N * θ y) := by ring
    have e2 : g ^ N * ((y : E) * θ a) = (g ^ N * θ a) * (y : E) := by ring
    rw [e1, e2]
    refine add_mem ?_ ?_
    · have := Submodule.smul_mem (Submodule.span C P) a hy
      rwa [Subalgebra.smul_def, smul_eq_mul] at this
    · have hyP : (y : E) ∈ spanIn C P := (mem_boundaryIdeal_iff C P hPC y).1 (hT ▸ hy')
      have := Submodule.smul_mem (Submodule.span C P) (⟨g ^ N * θ a, hCN a a.2⟩ : C) hyP
      rwa [Subalgebra.smul_def, smul_eq_mul] at this

def logDerivationExtensionSubmodule (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (C : Subalgebra k E) (P : Set E) :
    Submodule C (Derivation k E E) where
  carrier := foliationLogDerivationExtensions K F C P
  add_mem' := by
    intro a b ha hb
    rw [mem_foliationLogDerivationExtensions_iff] at ha hb ⊢
    refine ⟨add_mem ha.1 hb.1, fun c hc => ?_, fun x hx hxP => ?_⟩
    · rw [Derivation.add_apply]; exact add_mem (ha.2.1 c hc) (hb.2.1 c hc)
    · rw [Derivation.add_apply]; exact add_mem (ha.2.2 x hx hxP) (hb.2.2 x hx hxP)
  zero_mem' := by
    rw [mem_foliationLogDerivationExtensions_iff]
    exact ⟨zero_mem _, fun c _ => by rw [Derivation.zero_apply]; exact zero_mem _,
      fun x _ _ => by rw [Derivation.zero_apply]; exact zero_mem (Submodule.span C P)⟩
  smul_mem' := by
    intro c a ha
    have e : c • a = (c : E) • a := Derivation.ext fun _ => rfl
    rw [e]
    rw [mem_foliationLogDerivationExtensions_iff] at ha ⊢
    refine ⟨Submodule.smul_mem _ _ ha.1, fun x hx => ?_, fun x hx hxP => ?_⟩
    · rw [Derivation.smul_apply, smul_eq_mul]; exact mul_mem c.2 (ha.2.1 x hx)
    · rw [Derivation.smul_apply, smul_eq_mul]
      have := Submodule.smul_mem (Submodule.span C P) c (ha.2.2 x hx hxP)
      rwa [Subalgebra.smul_def, smul_eq_mul] at this

theorem mem_logDerivationExtensionSubmodule {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {C : Subalgebra k E} {P : Set E}
    {θ : Derivation k E E} : θ ∈ logDerivationExtensionSubmodule K F C P ↔ θ ∈ foliationLogDerivationExtensions K F C P := Iff.rfl

def restrictLinear (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (C : Subalgebra k E) (P : Set E) :
    logDerivationExtensionSubmodule K F C P →ₗ[C] foliationLogDerivations K F C P where
  toFun θ := ⟨restrictDerivationSubalgebra C θ.1 ((mem_foliationLogDerivationExtensions_iff K F C P θ.1).1 θ.2).2.1,
    ⟨⟨θ.1, ((mem_foliationLogDerivationExtensions_iff K F C P θ.1).1 θ.2).1, fun _ => rfl⟩,
      fun x hx => ((mem_foliationLogDerivationExtensions_iff K F C P θ.1).1 θ.2).2.2 x x.2 hx⟩⟩
  map_add' _ _ := Subtype.ext (Derivation.ext fun _ => Subtype.ext rfl)
  map_smul' _ _ := Subtype.ext (Derivation.ext fun _ => Subtype.ext rfl)

theorem restrictLinear_bijective [CharZero k] (K : IntermediateField k E) (hK : Algebra.IsAlgebraic K E)
    (F : Submodule K (Derivation k K K)) (C : Subalgebra k E) (P : Set E) (hKC : K ≤ fractionFieldIn C) :
    Function.Bijective (restrictLinear K F C P) := by
  constructor
  · intro a b h
    apply Subtype.ext
    apply derivation_ext_of_agree_on_chart K hK C hKC
    intro c hc
    have := congrArg (fun δ : foliationLogDerivations K F C P => ((δ.1 ⟨c, hc⟩ : C) : E)) h
    exact this
  · rintro ⟨δ, hδ⟩
    obtain ⟨θ, hθF, hθ⟩ := hδ.1
    have hθC : ∀ c ∈ C, θ c ∈ C := fun c hc => by rw [hθ ⟨c, hc⟩]; exact (δ ⟨c, hc⟩).2
    have hmem : θ ∈ foliationLogDerivationExtensions K F C P := (mem_foliationLogDerivationExtensions_iff K F C P θ).2
      ⟨hθF, hθC, fun x hx hxP => by rw [hθ ⟨x, hx⟩]; exact hδ.2 ⟨x, hx⟩ hxP⟩
    refine ⟨⟨θ, hmem⟩, Subtype.ext (Derivation.ext fun c => Subtype.ext ?_)⟩
    exact hθ c

noncomputable def restrictLinearEquiv [CharZero k] (K : IntermediateField k E) (hK : Algebra.IsAlgebraic K E)
    (F : Submodule K (Derivation k K K)) (C : Subalgebra k E) (P : Set E) (hKC : K ≤ fractionFieldIn C) :
    logDerivationExtensionSubmodule K F C P ≃ₗ[C] foliationLogDerivations K F C P :=
  LinearEquiv.ofBijective (restrictLinear K F C P) (restrictLinear_bijective K hK F C P hKC)

end Loc2

section Loc3

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

attribute [local instance] algebraAway

theorem algebraAway_coe (C : Subalgebra k E) (g : E) (c : C) :
    ((algebraMap C (awayIn C g) c : awayIn C g) : E) = (c : E) := rfl

instance instIsScalarTowerAwayE (C : Subalgebra k E) (g : E) : IsScalarTower C (awayIn C g) (Derivation k E E) :=
  ⟨fun c x θ => Derivation.ext fun a => by
    show ((c • x : awayIn C g) : E) * θ a = (c : E) * ((x : E) * θ a)
    rw [Algebra.smul_def, Subalgebra.coe_mul, algebraAway_coe, mul_assoc]⟩

def tsharpInclusionAway (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (C : Subalgebra k E)
    {g : E} (hg : g ∈ C) (hg0 : g ≠ 0) {P : Set E} (hPC : P ⊆ C) :
    logDerivationExtensionSubmodule K F C P →ₗ[C] logDerivationExtensionSubmodule K F (awayIn C g) P where
  toFun θ := ⟨θ.1, foliationLogDerivationExtensions_subset_awayIn K F C hg hg0 hPC θ.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem isLocalizedModule_tsharpInclusionAway (K : IntermediateField k E) (F : Submodule K (Derivation k K K))
    (C : Subalgebra k E) (hfg : C.FG) {g : E} (hg : g ∈ C) (hg0 : g ≠ 0) {P : Set E} (hPC : P ⊆ C) :
    IsLocalizedModule (Submonoid.powers (⟨g, hg⟩ : C)) (tsharpInclusionAway K F C hg hg0 hPC) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨s, n, rfl⟩
    rw [Module.End.isUnit_iff]
    have hs : ((⟨g, hg⟩ ^ n : C) : E) = g ^ n := rfl
    have hs0 : (g ^ n : E) ≠ 0 := pow_ne_zero _ hg0
    constructor
    · intro a b h
      rw [Module.algebraMap_end_apply, Module.algebraMap_end_apply] at h
      apply Subtype.ext
      have h' := congrArg Subtype.val h
      have e : ∀ θ : Derivation k E E, (⟨g, hg⟩ ^ n : C) • θ = (g ^ n : E) • θ := fun θ =>
        Derivation.ext fun _ => rfl
      change (⟨g, hg⟩ ^ n : C) • a.1 = (⟨g, hg⟩ ^ n : C) • b.1 at h'
      rw [e, e] at h'
      exact smul_right_injective _ hs0 h'
    · rintro ⟨θ, hθ⟩
      have hinv : (g ^ n)⁻¹ ∈ awayIn C g := by rw [← inv_pow]; exact pow_mem (KummerCharts.inv_mem_awayIn C g) n
      refine ⟨(⟨(g ^ n)⁻¹, hinv⟩ : awayIn C g) • ⟨θ, hθ⟩, ?_⟩
      rw [Module.algebraMap_end_apply]
      apply Subtype.ext
      show (⟨g, hg⟩ ^ n : C) • ((g ^ n)⁻¹ • θ) = θ
      have e : (⟨g, hg⟩ ^ n : C) • ((g ^ n)⁻¹ • θ) = (g ^ n : E) • ((g ^ n)⁻¹ • θ) :=
        Derivation.ext fun _ => rfl
      rw [e, smul_smul, mul_inv_cancel₀ hs0, one_smul]
  · rintro ⟨θ, hθ⟩
    obtain ⟨N, hN⟩ := exists_pow_smul_mem_foliationLogDerivationExtensions K F C hfg hg hg0 hPC hθ
    refine ⟨(⟨(g ^ N) • θ, hN⟩, ⟨⟨g, hg⟩ ^ N, N, rfl⟩), Subtype.ext ?_⟩
    show (⟨g, hg⟩ ^ N : C) • θ = (g ^ N) • θ
    exact Derivation.ext fun _ => rfl
  · intro a b h
    refine ⟨1, ?_⟩
    rw [one_smul, one_smul]
    have h' : ((tsharpInclusionAway K F C hg hg0 hPC a : logDerivationExtensionSubmodule K F (awayIn C g) P) : Derivation k E E) =
        ((tsharpInclusionAway K F C hg hg0 hPC b : logDerivationExtensionSubmodule K F (awayIn C g) P) : Derivation k E E) := by rw [h]
    exact Subtype.ext h'

theorem isLocalization_awayIn (C : Subalgebra k E) {g : E} (hg : g ∈ C) (hg0 : g ≠ 0) :
    IsLocalization (Submonoid.powers (⟨g, hg⟩ : C)) (awayIn C g) :=
  KummerCharts.awayIn_isLocalization C g hg hg0

end Loc3

end Foliation.AllRanks.Global.LocalGoodness
