import Desingularization.SemistableReduction.SncBlowups.ResidueImageIntegrality
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsChartBlowupSnc
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def nonUnitSpan (O ξ : Subalgebra k K) : Submodule O K := Submodule.span O {f | f ∈ O ∧ f ∈ Desingularization.LogRegularModels.nonUnits ξ}

theorem mem_nonUnitSpan {O ξ : Subalgebra k K} (hξ : IsLocalSubalgebra ξ) (hOξ : O ≤ ξ) {f : K} :
    f ∈ nonUnitSpan O ξ ↔ f ∈ O ∧ f ∈ Desingularization.LogRegularModels.nonUnits ξ := by
  constructor
  · intro hf
    induction hf using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => exact ⟨O.zero_mem, zero_mem_nonUnits ξ⟩
    | add x y _ _ a b => exact ⟨O.add_mem a.1 b.1, add_mem_nonUnits hξ a.2 b.2⟩
    | smul r x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul]
      exact ⟨O.mul_mem r.2 hx.1, mul_mem_nonUnits (hOξ r.2) hx.2⟩
  · intro hf; exact Submodule.subset_span hf

def interSubmodule {O ξ : Subalgebra k K} (hOξ : O ≤ ξ) (I : Submodule O K) (M : Submodule ξ K) : Submodule O K where
  carrier := {f | f ∈ I ∧ f ∈ M}
  add_mem' ha hb := ⟨I.add_mem ha.1 hb.1, M.add_mem ha.2 hb.2⟩
  zero_mem' := ⟨I.zero_mem, M.zero_mem⟩
  smul_mem' r f hf := ⟨I.smul_mem r hf.1, by
    have := M.smul_mem (⟨r, hOξ r.2⟩ : ξ) hf.2
    rw [Subalgebra.smul_def] at this ⊢; exact this⟩

theorem mem_interSubmodule {O ξ : Subalgebra k K} (hOξ : O ≤ ξ) {I : Submodule O K} {M : Submodule ξ K} {f : K} :
    f ∈ interSubmodule hOξ I M ↔ f ∈ I ∧ f ∈ M := Iff.rfl

theorem exists_pow_mul_mem_of_forall_spec_isUnitIn (hB : SubalgebraSpectrumProperties k) {O : Subalgebra k K} (hO : Desingularization.LogRegularModels.IsAffineChart O) {φ : K} (hφ : φ ∈ O)
    (hφ0 : φ ≠ 0) {S : Set K} (hS : S ⊆ O) (T : Submodule O K)
    (h : ∀ m ∈ S, ∀ R ∈ Desingularization.LogRegularModels.spec O, Desingularization.LogRegularModels.IsUnitIn R φ → ∃ b ∈ O, Desingularization.LogRegularModels.IsUnitIn R b ∧ b * m ∈ T) :
    ∃ t : ℕ, ∀ m ∈ Desingularization.LogRegularModels.spanIn O S, φ ^ t * m ∈ T := by
  obtain ⟨F, hFS, hFf, hF⟩ := hB.fin_span (hB.chart hO).1 hS
  have key : ∀ m ∈ F, ∃ n : ℕ, φ ^ n * m ∈ T := by
    intro m hm
    obtain ⟨n, hn⟩ := exists_pow_mem_spanIn_of_forall_isUnitIn hB hO hφ hφ0 (S := {a | a ∈ O ∧ a * m ∈ T}) (by
      intro R hR hRφ
      obtain ⟨b, hbO, hbU, hb⟩ := h m (hFS hm) R hR hRφ
      exact ⟨b, ⟨hbO, hb⟩, hbU⟩)
    refine ⟨n, ?_⟩
    have : ∀ f ∈ Desingularization.LogRegularModels.spanIn O {a | a ∈ O ∧ a * m ∈ T}, f * m ∈ T := by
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

theorem exists_sum_eq_of_mem_spanIn_union_range {R : Subalgebra k K} {r c : ℕ} {x : Fin r → K} {y : Fin c → K} {m : K}
    (h : m ∈ Desingularization.LogRegularModels.spanIn R (Set.range x ∪ Set.range y)) :
    ∃ (a : Fin r → K) (b : Fin c → K), (∀ i, a i ∈ R) ∧ (∀ l, b l ∈ R) ∧
      m = ∑ i, a i * x i + ∑ l, b l * y l := by
  unfold Desingularization.LogRegularModels.spanIn at h
  rw [SetLike.mem_coe, Submodule.span_union, Submodule.mem_sup] at h
  obtain ⟨u, hu, w, hw, rfl⟩ := h
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hu
  obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hw
  refine ⟨fun i => a i, fun l => b l, fun i => (a i).2, fun l => (b l).2, ?_⟩
  simp [Subalgebra.smul_def]

def maximalIdealSqSupSpan (ξ : Subalgebra k K) {r : ℕ} (x : Fin r → K) : Submodule ξ K :=
  Submodule.span ξ (Desingularization.LogRegularModels.nonUnits ξ) * Submodule.span ξ (Desingularization.LogRegularModels.nonUnits ξ) ⊔ Submodule.span ξ (Set.range x)

def nonUnitProducts (O ξ : Subalgebra k K) : Set K :=
  {f | ∃ a a', (a ∈ O ∧ a ∈ Desingularization.LogRegularModels.nonUnits ξ) ∧ (a' ∈ O ∧ a' ∈ Desingularization.LogRegularModels.nonUnits ξ) ∧ f = a * a'}

theorem exists_eq_inv_mul_of_isLocalizationOf {O R ξ : Subalgebra k K} (hLoc : IsLocalizationOf O R) (hOξ : O ≤ ξ) {u : K} (hu : u ∈ R)
    (huN : u ∈ Desingularization.LogRegularModels.nonUnits ξ) : ∃ a ∈ O, ∃ s ∈ O, Desingularization.LogRegularModels.IsUnitIn R s ∧ a ∈ Desingularization.LogRegularModels.nonUnits ξ ∧ u = s⁻¹ * a := by
  obtain ⟨a, haO, s, hsO, hsU, rfl⟩ := hLoc.2 u hu
  have e : s * (a / s) = a := by field_simp [hsU.2.1]
  refine ⟨a, haO, s, hsO, hsU, ?_, by rw [div_eq_inv_mul]⟩
  rw [← e]; exact mul_mem_nonUnits (hOξ hsO) huN

theorem mul_mem_spanIn_nonUnitProducts_of_isLocalizationOf {O R ξ : Subalgebra k K} (hLoc : IsLocalizationOf O R) (hOξ : O ≤ ξ) {u v : K} (hu : u ∈ R)
    (huN : u ∈ Desingularization.LogRegularModels.nonUnits ξ) (hv : v ∈ R) (hvN : v ∈ Desingularization.LogRegularModels.nonUnits ξ) : u * v ∈ Desingularization.LogRegularModels.spanIn R (nonUnitProducts O ξ) := by
  obtain ⟨a, haO, s, hsO, hsU, haN, rfl⟩ := exists_eq_inv_mul_of_isLocalizationOf hLoc hOξ hu huN
  obtain ⟨a', haO', s', hsO', hsU', haN', rfl⟩ := exists_eq_inv_mul_of_isLocalizationOf hLoc hOξ hv hvN
  have e : s⁻¹ * a * (s'⁻¹ * a') = (s * s')⁻¹ * (a * a') := by rw [mul_inv]; ring
  rw [e]
  have hR : (s * s')⁻¹ ∈ R := (isUnitIn_mul hsU hsU').2.2
  have := (Submodule.span R (nonUnitProducts O ξ)).smul_mem (⟨_, hR⟩ : R)
    (Submodule.subset_span (⟨a, a', ⟨haO, haN⟩, ⟨haO', haN'⟩, rfl⟩ : a * a' ∈ nonUnitProducts O ξ))
  rw [Subalgebra.smul_def, smul_eq_mul] at this; exact this

theorem exists_pow_mul_mem_nonUnitSpan_sq_sup_span (hB : SubalgebraSpectrumProperties k) {O ξ : Subalgebra k K} (hO : Desingularization.LogRegularModels.IsAffineChart O) (hξ : ξ ∈ Desingularization.LogRegularModels.spec O) {φ : K}
    (hφ : φ ∈ O) (hφ0 : φ ≠ 0) {r c : ℕ} (x : Fin r → K) (hx : ∀ i, x i ∈ O)
    (hloc : ∀ R ∈ Desingularization.LogRegularModels.spec O, R ≤ ξ → Desingularization.LogRegularModels.IsUnitIn R φ → ∃ y : Fin c → K,
      closureIdeal ξ R = Desingularization.LogRegularModels.spanIn R (Set.range x ∪ Set.range y) ∧ IsMinimalGeneratingSystem ξ (Fin.append x y)) :
    ∃ t : ℕ, ∀ m ∈ interSubmodule (le_of_mem_spec hξ) (nonUnitSpan O ξ) (maximalIdealSqSupSpan ξ x),
      φ ^ t * m ∈ nonUnitSpan O ξ * nonUnitSpan O ξ ⊔ Submodule.span O (Set.range x) := by
  have hOξ := le_of_mem_spec hξ
  have hξl := (hB.spec_iff.1 hξ).1
  have hS : ((interSubmodule hOξ (nonUnitSpan O ξ) (maximalIdealSqSupSpan ξ x) : Submodule O K) : Set K) ⊆ O :=
    fun m hm => ((mem_nonUnitSpan hξl hOξ).1 hm.1).1
  obtain ⟨t, ht⟩ := exists_pow_mul_mem_of_forall_spec_isUnitIn hB hO hφ hφ0 hS
    (nonUnitSpan O ξ * nonUnitSpan O ξ ⊔ Submodule.span O (Set.range x)) (by
    intro m hm R hR hRφ
    have hmI := (mem_nonUnitSpan hξl hOξ).1 hm.1
    by_cases hc : ∃ i ∈ O, ¬ Desingularization.LogRegularModels.IsUnitIn ξ i ∧ Desingularization.LogRegularModels.IsUnitIn R i
    · obtain ⟨i, hiO, hiξ, hiR⟩ := hc
      refine ⟨i, hiO, hiR, Submodule.mem_sup_left (Submodule.mul_mem_mul ?_ hm.1)⟩
      exact (mem_nonUnitSpan hξl hOξ).2 ⟨hiO, hOξ hiO, hiξ⟩
    · push_neg at hc
      have hRξ := le_of_forall_not_isUnitIn hB hR hOξ (fun i hi h1 h2 => hc i hi h1 h2)
      have hLoc := (hB.spec_iff.1 hR).2
      obtain ⟨y, hcl, hMG⟩ := hloc R hR hRξ hRφ
      have hmR : m ∈ closureIdeal ξ R := (mem_closureIdeal hRξ).2 ⟨le_of_mem_spec hR hmI.1, hmI.2⟩
      have hyR : ∀ l, y l ∈ R ∧ y l ∈ Desingularization.LogRegularModels.nonUnits ξ := fun l => (mem_closureIdeal hRξ).1 (by
        rw [hcl]; exact Submodule.subset_span (Or.inr ⟨l, rfl⟩))
      rw [hcl] at hmR
      obtain ⟨a, b, ha, hb, hm'⟩ := exists_sum_eq_of_mem_spanIn_union_range hmR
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
      have hbN : ∀ l, b l ∈ Desingularization.LogRegularModels.nonUnits ξ := by
        intro l
        have := hMG.2 _ hg (by rw [hsum]; exact hq) (Fin.natAdd r l)
        rwa [Fin.append_right] at this
      have hmem : m ∈ Desingularization.LogRegularModels.spanIn R (Set.range x ∪ nonUnitProducts O ξ) := by
        rw [hm']
        refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => ?_) (Submodule.sum_mem _ fun l _ => ?_)
        · have := (Submodule.span R (Set.range x ∪ nonUnitProducts O ξ)).smul_mem (⟨a i, ha i⟩ : R)
            (Submodule.subset_span (Or.inl ⟨i, rfl⟩))
          rw [Subalgebra.smul_def, smul_eq_mul] at this; exact this
        · exact Submodule.span_mono Set.subset_union_right
            (mul_mem_spanIn_nonUnitProducts_of_isLocalizationOf hLoc hOξ (hb l) (hbN l) (hyR l).1 (hyR l).2)
      obtain ⟨s, hsO, hsU, hs⟩ := (hB.span_loc hLoc).1 hmem
      refine ⟨s, hsO, hsU, ?_⟩
      refine (Submodule.span_le.2 ?_) hs
      rintro f (⟨i, rfl⟩ | ⟨a1, a2, h1, h2, rfl⟩)
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩)
      · exact Submodule.mem_sup_left (Submodule.mul_mem_mul ((mem_nonUnitSpan hξl hOξ).2 h1)
          ((mem_nonUnitSpan hξl hOξ).2 h2)))
  exact ⟨t, fun m hm => ht m (Submodule.subset_span hm)⟩

theorem exists_pow_mem_spanIn_of_prod_mem_radical (hB : SubalgebraSpectrumProperties k) {O ξ : Subalgebra k K} (hO : Desingularization.LogRegularModels.IsAffineChart O) (hξ : ξ ∈ Desingularization.LogRegularModels.spec O) {φ : K}
    (hφ : φ ∈ O) (hφ0 : φ ≠ 0) {p : K} {r : ℕ} (x : Fin r → K) (hx : ∀ i, x i ∈ O)
    (hloc : ∀ R ∈ Desingularization.LogRegularModels.spec O, R ≤ ξ → Desingularization.LogRegularModels.IsUnitIn R φ → (∏ i, x i) ∈ Desingularization.LogRegularModels.radical R {p}) :
    ∃ t : ℕ, φ ^ t ∈ Desingularization.LogRegularModels.spanIn O ({a | a ∈ O ∧ a * ∏ i, x i ∈ Desingularization.LogRegularModels.radical O {p}} ∪ {f | f ∈ O ∧ f ∈ Desingularization.LogRegularModels.nonUnits ξ}) := by
  have hOξ := le_of_mem_spec hξ
  have hP : (∏ i, x i) ∈ O := Subalgebra.prod_mem _ fun i _ => hx i
  refine exists_pow_mem_spanIn_of_forall_isUnitIn hB hO hφ hφ0 (fun R hR hRφ => ?_)
  by_cases hc : ∃ i ∈ O, ¬ Desingularization.LogRegularModels.IsUnitIn ξ i ∧ Desingularization.LogRegularModels.IsUnitIn R i
  · obtain ⟨i, hiO, hiξ, hiR⟩ := hc
    exact ⟨i, Or.inr ⟨hiO, hOξ hiO, hiξ⟩, hiR⟩
  · push_neg at hc
    have hRξ := le_of_forall_not_isUnitIn hB hR hOξ (fun i hi h1 h2 => hc i hi h1 h2)
    have hLoc := (hB.spec_iff.1 hR).2
    obtain ⟨_, n, w, hw, hn⟩ := mem_radical_singleton.1 (hloc R hR hRξ hRφ)
    obtain ⟨a, haO, s, hsO, hsU, rfl⟩ := hLoc.2 w hw
    refine ⟨s, ?_, hsU⟩
    left
    refine ⟨hsO, mem_radical_singleton.2 ⟨O.mul_mem hsO hP, n + 1, s ^ n * a * ∏ i, x i,
      O.mul_mem (O.mul_mem (O.pow_mem hsO n) haO) hP, ?_⟩⟩
    have hs0 := hsU.2.1
    rw [mul_pow, pow_succ (∏ i, x i), hn]
    field_simp
    ring
end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsChartBlowupSnc
