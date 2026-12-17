import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SemistableReductionCriteria.RegularFunctionFieldModels
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HorizontalRanks

section
variable {k : Type u} [Field k] {vk : Valuation k ℝ≥0} {K : Type u} [Field K] [Algebra k K]
  {R : Subalgebra vk.integer K} {R' : Subalgebra k K}

theorem mem_iff_of_coe_eq (h : (R : Set K) = (R' : Set K)) (x : K) : x ∈ R ↔ x ∈ R' := by
  have := congrArg (fun s : Set K => x ∈ s) h
  simpa using this

theorem isUnitIn_iff_of_coe_eq (h : (R : Set K) = (R' : Set K)) (x : K) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R x ↔ Desingularization.LogRegularModels.IsUnitIn R' x := by
  simp only [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn, Desingularization.LogRegularModels.IsUnitIn, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HorizontalRanks.mem_iff_of_coe_eq h]

theorem nonunitsIn_eq_nonUnits_of_coe_eq (h : (R : Set K) = (R' : Set K)) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R = Desingularization.LogRegularModels.nonUnits R' := by
  ext x; simp only [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn, Desingularization.LogRegularModels.nonUnits, Set.mem_ofPred_eq, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HorizontalRanks.mem_iff_of_coe_eq h, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HorizontalRanks.isUnitIn_iff_of_coe_eq h]

theorem span_eq_spanIn_of_coe_eq (h : (R : Set K) = (R' : Set K)) (S : Set K) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R S = Desingularization.LogRegularModels.spanIn R' S := by
  ext x
  simp only [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span, Desingularization.LogRegularModels.spanIn, SetLike.mem_coe]
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact Submodule.zero_mem _
    | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
    | smul r a _ ha => exact Submodule.smul_mem _ (⟨(r : K), (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HorizontalRanks.mem_iff_of_coe_eq h _).1 r.2⟩ : R') ha
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact Submodule.zero_mem _
    | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
    | smul r a _ ha => exact Submodule.smul_mem _ (⟨(r : K), (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HorizontalRanks.mem_iff_of_coe_eq h _).2 r.2⟩ : R) ha

theorem exists_ne_zero_isPrimitive_C_mul {σ : Type} (q : MvPolynomial σ k) (hq : q ≠ 0) :
    ∃ c : k, c ≠ 0 ∧ Desingularization.SemistableReduction.TerminalPresentations.IsPrimitive vk (MvPolynomial.C c * q) := by
  classical
  have hne : q.support.Nonempty := MvPolynomial.support_nonempty.2 hq
  obtain ⟨m₀, hm₀, hmax⟩ := q.support.exists_max_image (fun m => vk (q.coeff m)) hne
  have h0 : q.coeff m₀ ≠ 0 := MvPolynomial.mem_support_iff.1 hm₀
  have hv0 : vk (q.coeff m₀) ≠ 0 := (Valuation.ne_zero_iff vk).2 h0
  refine ⟨(q.coeff m₀)⁻¹, inv_ne_zero h0, fun m => ?_, m₀, ?_⟩
  · rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀]
    by_cases hm : m ∈ q.support
    · rw [inv_mul_le_iff₀ (pos_iff_ne_zero.2 hv0), mul_one]; exact hmax m hm
    · rw [MvPolynomial.notMem_support_iff.1 hm, map_zero, mul_zero]; exact zero_le_one
  · rw [MvPolynomial.coeff_C_mul, inv_mul_cancel₀ h0, map_one]

theorem ne_zero_of_isPrimitive {σ : Type} {q : MvPolynomial σ k} (h : Desingularization.SemistableReduction.TerminalPresentations.IsPrimitive vk q) : q ≠ 0 := by
  rintro rfl
  obtain ⟨m, hm⟩ := h.2
  simp at hm

theorem mul_mem_nonUnits {x : K} (hx : x ∈ Desingularization.LogRegularModels.nonUnits R') {a : K} (ha : a ∈ R') : a * x ∈ Desingularization.LogRegularModels.nonUnits R' := by
  refine ⟨R'.mul_mem ha hx.1, fun hu => hx.2 ⟨hx.1, ?_, ?_⟩⟩
  · exact fun h0 => hu.2.1 (by rw [h0, mul_zero])
  · have hx0 : x ≠ 0 := fun h0 => hu.2.1 (by rw [h0, mul_zero])
    have ha0 : a ≠ 0 := fun h0 => hu.2.1 (by rw [h0, zero_mul])
    have : x⁻¹ = a * (a * x)⁻¹ := by field_simp
    rw [this]; exact R'.mul_mem ha hu.2.2

theorem isUnitIn_algebraMap_mul {x : K} (hx : Desingularization.LogRegularModels.IsUnitIn R' x) {c : k} (hc : c ≠ 0) :
    Desingularization.LogRegularModels.IsUnitIn R' (algebraMap k K c * x) := by
  have hc' : algebraMap k K c ≠ 0 := (map_ne_zero _).2 hc
  refine ⟨R'.mul_mem (R'.algebraMap_mem c) hx.1, mul_ne_zero hc' hx.2.1, ?_⟩
  rw [mul_inv, ← map_inv₀]
  exact R'.mul_mem (R'.algebraMap_mem _) hx.2.2

theorem forall_mem_monoid_eq_zero_of_unit_ideal (C : Desingularization.LogRegularModels.LogCoordinates R' (R' : Set K)) : ∀ a ∈ C.Q, a = 0 := by
  have hmem : ∀ a ∈ C.Q, a ≠ 0 → ((∏ i, C.e i ^ a i : Kˣ) : K) ∈ Desingularization.LogRegularModels.nonUnits R' := fun a ha h0 => by
    rw [C.maxl]; exact Submodule.subset_span (Or.inl ⟨a, ha, h0, rfl⟩)
  obtain ⟨a₀, ha₀, hint, hrad⟩ := C.bdry
  have h1 : (1 : K) ∈ Desingularization.LogRegularModels.radical R' (R' : Set K) :=
    ⟨R'.one_mem, 1, Submodule.subset_span (by simp)⟩
  rw [hrad] at h1
  obtain ⟨-, n, hn⟩ := h1
  rw [one_pow] at hn
  obtain ⟨c, hc⟩ := (Submodule.mem_span_singleton).1 hn
  have ha0 : a₀ = 0 := by
    by_contra hne
    have hN := hmem a₀ ha₀ hne
    refine hN.2 ⟨hN.1, Units.ne_zero _, ?_⟩
    have : ((∏ i, C.e i ^ a₀ i : Kˣ) : K)⁻¹ = (c : K) := by
      have h2 : (c : K) * ((∏ i, C.e i ^ a₀ i : Kˣ) : K) = 1 := hc
      exact (eq_inv_of_mul_eq_one_left h2).symm
    rw [this]; exact c.2
  intro a ha
  by_contra hne
  obtain ⟨n', hn'⟩ := hint a ha
  rw [ha0, smul_zero, zero_sub] at hn'
  have hN := hmem a ha hne
  have hN' := hmem (-a) hn' (neg_ne_zero.2 hne)
  refine hN.2 ⟨hN.1, Units.ne_zero _, ?_⟩
  have : ((∏ i, C.e i ^ a i : Kˣ) : K)⁻¹ = ((∏ i, C.e i ^ (-a) i : Kˣ) : K) := by
    rw [← Units.val_inv_eq_inv_val, ← Finset.prod_inv_distrib]
    simp only [Pi.neg_apply, zpow_neg]
  rw [this]; exact hN'.1

theorem latticeRank_eq_zero_of_self (C : Desingularization.LogRegularModels.LogCoordinates R' (R' : Set K)) : C.r = 0 := by
  by_contra hr
  have i : Fin C.r := ⟨0, Nat.pos_of_ne_zero hr⟩
  have hle : AddSubgroup.closure (C.Q : Set (Fin C.r → ℤ)) ≤ ⊥ :=
    (AddSubgroup.closure_le _).2 fun a ha => by simpa using Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HorizontalRanks.forall_mem_monoid_eq_zero_of_unit_ideal C a ha
  have hv : (Pi.single i 1 : Fin C.r → ℤ) ∈ (⊥ : AddSubgroup (Fin C.r → ℤ)) := hle (by rw [C.gen]; trivial)
  have := congrFun ((AddSubgroup.mem_bot).1 hv) i
  simp at this

end

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HorizontalRanks
