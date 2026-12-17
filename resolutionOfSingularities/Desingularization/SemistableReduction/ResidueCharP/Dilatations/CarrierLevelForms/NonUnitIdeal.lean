import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ResidueImage
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.BlowupChartAlgebra
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Submodule
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem exists_finite_span_eq_of_isNoetherianRing {O : Subalgebra vk.integer K} (hN : IsNoetherianRing O) {S : Set K} (hS : S ⊆ O) :
    ∃ T' : Set K, T'.Finite ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span O T' = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span O S := by
  have h1 : IsNoetherian O (1 : Submodule O K) := by
    rw [Submodule.one_eq_span]; exact isNoetherian_span_of_finite O (Set.finite_singleton 1)
  have hle : Submodule.span O S ≤ 1 := Submodule.span_le.2 fun x hx => mem_one_submodule_of_mem (hS hx)
  obtain ⟨F, hF⟩ := isNoetherian_submodule.1 h1 _ hle
  exact ⟨F, F.finite_toSet, congrArg (fun M : Submodule O K => (M : Set K)) hF⟩

def nonUnitIdeal (O ξ : Subalgebra vk.integer K) : Submodule O K := Submodule.span O {f | f ∈ O ∧ f ∈ nonunitsIn ξ}

theorem mem_nonUnitIdeal_iff {O ξ : Subalgebra vk.integer K} (hξ : IsLocalSubalgebra ξ) (hOξ : O ≤ ξ) {f : K} :
    f ∈ nonUnitIdeal O ξ ↔ f ∈ O ∧ f ∈ nonunitsIn ξ := by
  constructor
  · intro hf
    induction hf using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => exact ⟨O.zero_mem, zero_mem_nonunitsIn ξ⟩
    | add x y _ _ a b => exact ⟨O.add_mem a.1 b.1, add_mem_nonunitsIn hξ a.2 b.2⟩
    | smul r x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul]
      exact ⟨O.mul_mem r.2 hx.1, mul_mem_nonunitsIn (hOξ r.2) hx.2⟩
  · intro hf; exact Submodule.subset_span hf

def infSubmodule {O ξ : Subalgebra vk.integer K} (hOξ : O ≤ ξ) (I : Submodule O K) (M : Submodule ξ K) : Submodule O K where
  carrier := {f | f ∈ I ∧ f ∈ M}
  add_mem' ha hb := ⟨I.add_mem ha.1 hb.1, M.add_mem ha.2 hb.2⟩
  zero_mem' := ⟨I.zero_mem, M.zero_mem⟩
  smul_mem' r f hf := ⟨I.smul_mem r hf.1, by
    have := M.smul_mem (⟨r, hOξ r.2⟩ : ξ) hf.2
    rw [Subalgebra.smul_def] at this ⊢; exact this⟩

theorem mem_infSubmodule_iff {O ξ : Subalgebra vk.integer K} (hOξ : O ≤ ξ) {I : Submodule O K} {M : Submodule ξ K} {f : K} :
    f ∈ infSubmodule hOξ I M ↔ f ∈ I ∧ f ∈ M := Iff.rfl

theorem exists_pow_mul_mem_of_forall_mem_spec (hB : SpecLocalizationProperties vk) {O : Subalgebra vk.integer K} (hN : IsNoetherianRing O) (hO : GlobalPrincipalization.IsAffineChart O) {φ : K} (hφ : φ ∈ O)
    (hφ0 : φ ≠ 0) {S : Set K} (hS : S ⊆ O) (T : Submodule O K)
    (h : ∀ m ∈ S, ∀ R ∈ spec O, IsUnitIn R φ → ∃ b ∈ O, IsUnitIn R b ∧ b * m ∈ T) :
    ∃ t : ℕ, ∀ m ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span O S, φ ^ t * m ∈ T := by
  obtain ⟨F, hFS, hFf, hF⟩ := hB.fin_span (exists_finite_span_eq_of_isNoetherianRing hN hS) hS
  have key : ∀ m ∈ F, ∃ n : ℕ, φ ^ n * m ∈ T := by
    intro m hm
    obtain ⟨n, hn⟩ := exists_pow_mem_span_of_forall_isUnitIn hB hO hφ hφ0 (S := {a | a ∈ O ∧ a * m ∈ T}) (by
      intro R hR hRφ
      obtain ⟨b, hbO, hbU, hb⟩ := h m (hFS hm) R hR hRφ
      exact ⟨b, ⟨hbO, hb⟩, hbU⟩)
    refine ⟨n, ?_⟩
    have : ∀ f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span O {a | a ∈ O ∧ a * m ∈ T}, f * m ∈ T := by
      intro f hf
      induction hf using Submodule.span_induction with
      | mem x hx => exact hx.2
      | zero => rw [zero_mul]; exact T.zero_mem
      | add x y _ _ a b => rw [add_mul]; exact T.add_mem a b
      | smul r x _ hx =>
        have := T.smul_mem r hx
        rw [Subalgebra.smul_def, smul_eq_mul] at this ⊢; rwa [mul_assoc]
    exact this _ hn
  choose! nf hnf using key
  refine ⟨hFf.toFinset.sup nf, fun z hz => ?_⟩
  rw [← hF] at hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    have hle : nf x ≤ hFf.toFinset.sup nf := Finset.le_sup (hFf.mem_toFinset.2 hx)
    rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc]
    have := T.smul_mem (⟨φ ^ (hFf.toFinset.sup nf - nf x), O.pow_mem hφ _⟩ : O) (hnf x hx)
    rwa [Subalgebra.smul_def, smul_eq_mul] at this
  | zero => rw [mul_zero]; exact T.zero_mem
  | add x y _ _ a b => rw [mul_add]; exact T.add_mem a b
  | smul r x _ hx =>
    have := T.smul_mem r hx
    rw [Subalgebra.smul_def, smul_eq_mul] at this ⊢; rwa [mul_left_comm]

theorem exists_sum_eq_of_mem_span_union_range {R : Subalgebra vk.integer K} {r c : ℕ} {x : Fin r → K} {y : Fin c → K} {m : K}
    (h : m ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (Set.range x ∪ Set.range y)) :
    ∃ (a : Fin r → K) (b : Fin c → K), (∀ i, a i ∈ R) ∧ (∀ l, b l ∈ R) ∧
      m = ∑ i, a i * x i + ∑ l, b l * y l := by
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span at h
  rw [SetLike.mem_coe, Submodule.span_union, Submodule.mem_sup] at h
  obtain ⟨u, hu, w, hw, rfl⟩ := h
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hu
  obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hw
  refine ⟨fun i => a i, fun l => b l, fun i => (a i).2, fun l => (b l).2, ?_⟩
  simp [Subalgebra.smul_def]

def sqMaxIdealSupSpan (ξ : Subalgebra vk.integer K) {r : ℕ} (x : Fin r → K) : Submodule ξ K :=
  Submodule.span ξ (nonunitsIn ξ) * Submodule.span ξ (nonunitsIn ξ) ⊔ Submodule.span ξ (Set.range x)

def nonUnitProducts (O ξ : Subalgebra vk.integer K) : Set K :=
  {f | ∃ a a', (a ∈ O ∧ a ∈ nonunitsIn ξ) ∧ (a' ∈ O ∧ a' ∈ nonunitsIn ξ) ∧ f = a * a'}

theorem exists_eq_inv_mul_of_mem_nonunitsIn {O R ξ : Subalgebra vk.integer K} (hLoc : IsLocalizationOf O R) (hOξ : O ≤ ξ) {u : K} (hu : u ∈ R)
    (huN : u ∈ nonunitsIn ξ) : ∃ a ∈ O, ∃ s ∈ O, IsUnitIn R s ∧ a ∈ nonunitsIn ξ ∧ u = s⁻¹ * a := by
  obtain ⟨a, haO, s, hsO, hsU, rfl⟩ := hLoc.2 u hu
  have e : s * (a / s) = a := by field_simp [hsU.2.1]
  refine ⟨a, haO, s, hsO, hsU, ?_, by rw [div_eq_inv_mul]⟩
  rw [← e]; exact mul_mem_nonunitsIn (hOξ hsO) huN

theorem mul_mem_span_nonUnitProducts {O R ξ : Subalgebra vk.integer K} (hLoc : IsLocalizationOf O R) (hOξ : O ≤ ξ) {u v : K} (hu : u ∈ R)
    (huN : u ∈ nonunitsIn ξ) (hv : v ∈ R) (hvN : v ∈ nonunitsIn ξ) : u * v ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (nonUnitProducts O ξ) := by
  obtain ⟨a, haO, s, hsO, hsU, haN, rfl⟩ := exists_eq_inv_mul_of_mem_nonunitsIn hLoc hOξ hu huN
  obtain ⟨a', haO', s', hsO', hsU', haN', rfl⟩ := exists_eq_inv_mul_of_mem_nonunitsIn hLoc hOξ hv hvN
  have e : s⁻¹ * a * (s'⁻¹ * a') = (s * s')⁻¹ * (a * a') := by rw [mul_inv]; ring
  rw [e]
  have hR : (s * s')⁻¹ ∈ R := (isUnitIn_mul hsU hsU').2.2
  have := (Submodule.span R (nonUnitProducts O ξ)).smul_mem (⟨_, hR⟩ : R)
    (Submodule.subset_span (⟨a, a', ⟨haO, haN⟩, ⟨haO', haN'⟩, rfl⟩ : a * a' ∈ nonUnitProducts O ξ))
  rw [Subalgebra.smul_def, smul_eq_mul] at this; exact this

theorem exists_pow_mul_mem_nonUnitIdeal_sq_sup_span (hB : SpecLocalizationProperties vk) {O ξ : Subalgebra vk.integer K} (hN : IsNoetherianRing O) (hO : GlobalPrincipalization.IsAffineChart O) (hξ : ξ ∈ spec O) {φ : K}
    (hφ : φ ∈ O) (hφ0 : φ ≠ 0) {r c : ℕ} (x : Fin r → K) (hx : ∀ i, x i ∈ O)
    (hloc : ∀ R ∈ spec O, R ≤ ξ → IsUnitIn R φ → ∃ y : Fin c → K,
      closureIdeal ξ R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (Set.range x ∪ Set.range y) ∧ IsMinimalGeneratingSystem ξ (Fin.append x y)) :
    ∃ t : ℕ, ∀ m ∈ infSubmodule (le_of_mem_spec hξ) (nonUnitIdeal O ξ) (sqMaxIdealSupSpan ξ x),
      φ ^ t * m ∈ nonUnitIdeal O ξ * nonUnitIdeal O ξ ⊔ Submodule.span O (Set.range x) := by
  have hOξ := le_of_mem_spec hξ
  have hξl := (hB.spec_iff.1 hξ).1
  have hS : ((infSubmodule hOξ (nonUnitIdeal O ξ) (sqMaxIdealSupSpan ξ x) : Submodule O K) : Set K) ⊆ O :=
    fun m hm => ((mem_nonUnitIdeal_iff hξl hOξ).1 hm.1).1
  obtain ⟨t, ht⟩ := exists_pow_mul_mem_of_forall_mem_spec hB hN hO hφ hφ0 hS
    (nonUnitIdeal O ξ * nonUnitIdeal O ξ ⊔ Submodule.span O (Set.range x)) (by
    intro m hm R hR hRφ
    have hmI := (mem_nonUnitIdeal_iff hξl hOξ).1 hm.1
    by_cases hc : ∃ i ∈ O, ¬ IsUnitIn ξ i ∧ IsUnitIn R i
    · obtain ⟨i, hiO, hiξ, hiR⟩ := hc
      refine ⟨i, hiO, hiR, Submodule.mem_sup_left (Submodule.mul_mem_mul ?_ hm.1)⟩
      exact (mem_nonUnitIdeal_iff hξl hOξ).2 ⟨hiO, hOξ hiO, hiξ⟩
    · push_neg at hc
      have hRξ := le_of_forall_not_isUnitIn hB hR hOξ (fun i hi h1 h2 => hc i hi h1 h2)
      have hLoc := (hB.spec_iff.1 hR).2
      obtain ⟨y, hcl, hMG⟩ := hloc R hR hRξ hRφ
      have hmR : m ∈ closureIdeal ξ R := (mem_closureIdeal_iff hRξ).2 ⟨le_of_mem_spec hR hmI.1, hmI.2⟩
      have hyR : ∀ l, y l ∈ R ∧ y l ∈ nonunitsIn ξ := fun l => (mem_closureIdeal_iff hRξ).1 (by
        rw [hcl]; exact Submodule.subset_span (Or.inr ⟨l, rfl⟩))
      rw [hcl] at hmR
      obtain ⟨a, b, ha, hb, hm'⟩ := exists_sum_eq_of_mem_span_union_range hmR
      obtain ⟨q, hq, u, hu, hqu⟩ := Submodule.mem_sup.1 hm.2
      obtain ⟨cc, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ξ).1 hu
      have hg : ∀ l, Fin.append (fun i => a i - (cc i : K)) b l ∈ ξ := by
        intro l
        refine Fin.addCases (fun i => ?_) (fun i => ?_) l
        · rw [Fin.append_left]; exact ξ.sub_mem (hRξ (ha i)) (cc i).2
        · rw [Fin.append_right]; exact hRξ (hb i)
      have hsum : ∑ l, Fin.append (fun i => a i - (cc i : K)) b l * Fin.append x y l = q := by
        rw [Fin.sum_univ_add]
        simp only [Fin.append_left, Fin.append_right, sub_mul, Finset.sum_sub_distrib]
        have e2 : ∑ i, (cc i : K) * x i = ∑ i, cc i • x i := by simp [Subalgebra.smul_def]
        rw [e2]
        linear_combination hm'.symm - hqu
      have hbN : ∀ l, b l ∈ nonunitsIn ξ := by
        intro l
        have := hMG.2 _ hg (by rw [hsum]; exact hq) (Fin.natAdd r l)
        rwa [Fin.append_right] at this
      have hmem : m ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (Set.range x ∪ nonUnitProducts O ξ) := by
        rw [hm']
        refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => ?_) (Submodule.sum_mem _ fun l _ => ?_)
        · have := (Submodule.span R (Set.range x ∪ nonUnitProducts O ξ)).smul_mem (⟨a i, ha i⟩ : R)
            (Submodule.subset_span (Or.inl ⟨i, rfl⟩))
          rw [Subalgebra.smul_def, smul_eq_mul] at this; exact this
        · exact Submodule.span_mono Set.subset_union_right
            (mul_mem_span_nonUnitProducts hLoc hOξ (hb l) (hbN l) (hyR l).1 (hyR l).2)
      obtain ⟨s, hsO, hsU, hs⟩ := (hB.span_loc hLoc).1 hmem
      refine ⟨s, hsO, hsU, ?_⟩
      refine (Submodule.span_le.2 ?_) hs
      rintro f (⟨i, rfl⟩ | ⟨a1, a2, h1, h2, rfl⟩)
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩)
      · exact Submodule.mem_sup_left (Submodule.mul_mem_mul ((mem_nonUnitIdeal_iff hξl hOξ).2 h1)
          ((mem_nonUnitIdeal_iff hξl hOξ).2 h2)))
  exact ⟨t, fun m hm => ht m (Submodule.subset_span hm)⟩

end Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.BlowupChartAlgebra
