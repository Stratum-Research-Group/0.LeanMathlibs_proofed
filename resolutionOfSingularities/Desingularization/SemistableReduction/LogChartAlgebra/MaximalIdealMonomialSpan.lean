import Desingularization.SemistableReduction.LogChartAlgebra.TaylorMapRescaling
open scoped BigOperators
open MvPowerSeries IsLocalRing
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.TaylorApproximation
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones
universe u

namespace TaylorChartData
variable {k K : Type u} [Field k] [Field K] [Algebra k K] (Q : TaylorChartData k K)

def extendExponentByZero (b : Fin Q.L.r → ℤ) : Q.TaylorVars → ℤ := Sum.elim b (fun _ => 0)

theorem extendExponentByZero_add (a b : Fin Q.L.r → ℤ) : Q.extendExponentByZero (a + b) = Q.extendExponentByZero a + Q.extendExponentByZero b := by
  funext i; rcases i with i | i <;> simp [extendExponentByZero]

theorem isMonomialExponent_extendExponentByZero {b : Fin Q.L.r → ℤ} (hb : b ∈ Q.L.Q) : Q.IsMonomialExponent (Q.extendExponentByZero b) :=
  ⟨by simpa [extendExponentByZero] using hb, fun _ => by simp [extendExponentByZero], fun _ => by simp [extendExponentByZero]⟩

theorem laurentMonomial_extendExponentByZero (b : Fin Q.L.r → ℤ) : Q.laurentMonomial (Q.extendExponentByZero b) = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial Q.L.e b := by
  rw [laurentMonomial_eq_mul_prod]; simp [extendExponentByZero]

theorem laurentMonomial_single_parameterVar (j : Fin Q.L.c) : Q.laurentMonomial (Pi.single (Sum.inr (Sum.inl j)) 1) = Q.L.y j := by
  rw [laurentMonomial, Finset.prod_eq_single (Sum.inr (Sum.inl j))]
  · simp [coordUnits]
  · intro b _ hb; rw [Pi.single_eq_of_ne hb, zpow_zero]
  · simp

variable [IsLocalRing Q.R]

theorem mem_maximalIdeal_iff_mem_nonU (x : Q.R) : x ∈ maximalIdeal Q.R ↔ (x : K) ∈ Desingularization.LogRegularModels.nonUnits Q.R := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, Desingularization.LogRegularModels.nonUnits, Set.mem_setOf_eq, Q.isU_iff]
  exact ⟨fun h => ⟨x.2, h⟩, fun h => h.2⟩

theorem maximalIdeal_eq_span_monomial : maximalIdeal Q.R = Ideal.span {x | ∃ p, Q.IsMonomialExponent p ∧ p ≠ 0 ∧ x = Q.monomial p} := by
  apply le_antisymm
  · intro x hx
    rw [mem_maximalIdeal_iff_mem_nonU, Q.L.maxl] at hx
    have key : ∀ z ∈ Submodule.span Q.R ({f | ∃ a ∈ Q.L.Q, a ≠ 0 ∧ f = ((∏ i, Q.L.e i ^ a i : Kˣ) : K)} ∪
        Set.range Q.L.y), ∃ w ∈ Ideal.span {x | ∃ p, Q.IsMonomialExponent p ∧ p ≠ 0 ∧ x = Q.monomial p}, (w : K) = z := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        rcases hz with ⟨a, ha, ha0, rfl⟩ | ⟨j, rfl⟩
        · refine ⟨Q.monomial (Q.extendExponentByZero a), Ideal.subset_span ⟨_, Q.isMonomialExponent_extendExponentByZero ha, ?_, rfl⟩, ?_⟩
          · intro h; apply ha0; funext i; have := congrFun h (Sum.inl i); simpa [extendExponentByZero] using this
          · rw [coe_monomial _ (Q.isMonomialExponent_extendExponentByZero ha), laurentMonomial_extendExponentByZero]; rfl
        · refine ⟨Q.monomial (Pi.single (Sum.inr (Sum.inl j)) 1),
            Ideal.subset_span ⟨_, Q.isMonomialExponent_single _ rfl, ?_, rfl⟩, ?_⟩
          · intro h; have := congrFun h (Sum.inr (Sum.inl j)); simp at this
          · rw [coe_monomial _ (Q.isMonomialExponent_single _ rfl), laurentMonomial_single_parameterVar]
      | zero => exact ⟨0, Ideal.zero_mem _, rfl⟩
      | add x y _ _ hx hy =>
        obtain ⟨a, ha, rfl⟩ := hx
        obtain ⟨b, hb, rfl⟩ := hy
        exact ⟨a + b, Ideal.add_mem _ ha hb, rfl⟩
      | smul r x _ hx =>
        obtain ⟨a, ha, rfl⟩ := hx
        exact ⟨r * a, Ideal.mul_mem_left _ _ ha, rfl⟩
    obtain ⟨w, hw, hwx⟩ := key _ hx
    rwa [show x = w from Subtype.ext hwx.symm]
  · rw [Ideal.span_le]
    rintro x ⟨p, hp, hp0, rfl⟩
    by_cases hb : (fun i => p (Sum.inl i)) = 0
    · have : ∃ j, p (Sum.inr (Sum.inl j)) ≠ 0 := by
        by_contra h
        push_neg at h
        apply hp0; funext i
        rcases i with a | j | j
        · exact congrFun hb a
        · exact h j
        · exact hp.2.2 j
      obtain ⟨j, hj⟩ := this
      set s : Q.TaylorVars → ℤ := Pi.single (Sum.inr (Sum.inl j)) 1 with hs
      have hv : Q.IsMonomialExponent (p - s) := by
        refine ⟨?_, fun j' => ?_, fun j' => ?_⟩
        · have : (fun i => (p - s) (Sum.inl i)) = fun i => p (Sum.inl i) := by funext i; simp [hs]
          rw [this]; exact hp.1
        · have h1 := hp.2.1 j'
          by_cases hjj : j' = j
          · subst hjj; have := hp.2.1 j'; simp [hs]; omega
          · simp [hs, Pi.single_apply, hjj, h1]
        · simp [hs, hp.2.2 j']
      have he : p = s + (p - s) := by abel
      rw [he, Q.monomial_add (Q.isMonomialExponent_single _ rfl) hv]
      refine Ideal.mul_mem_right _ _ ((mem_maximalIdeal_iff_mem_nonU Q _).2 ?_)
      rw [coe_monomial _ (Q.isMonomialExponent_single _ rfl), laurentMonomial_single_parameterVar, Q.L.maxl]
      exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
    · set b := fun i => p (Sum.inl i) with hbdef
      have hv : Q.IsMonomialExponent (p - Q.extendExponentByZero b) := by
        refine ⟨?_, fun j' => ?_, fun j' => ?_⟩
        · have : (fun i => (p - Q.extendExponentByZero b) (Sum.inl i)) = 0 := by funext i; simp [extendExponentByZero, hbdef]
          rw [this]; exact Q.L.Q.zero_mem
        · simp [extendExponentByZero, hp.2.1 j']
        · simp [extendExponentByZero, hp.2.2 j']
      have he : p = Q.extendExponentByZero b + (p - Q.extendExponentByZero b) := by abel
      rw [he, Q.monomial_add (Q.isMonomialExponent_extendExponentByZero hp.1) hv]
      refine Ideal.mul_mem_right _ _ ((mem_maximalIdeal_iff_mem_nonU Q _).2 ?_)
      rw [coe_monomial _ (Q.isMonomialExponent_extendExponentByZero hp.1), laurentMonomial_extendExponentByZero]
      exact MonomialSpanIdeals.laurentMonomial_mem_nonUnits Q.L hp.1 hb

theorem exists_finset_closure_eq_isMonomialExponent : ∃ G : Finset (Q.TaylorVars → ℤ), (∀ g ∈ G, Q.IsMonomialExponent g ∧ g ≠ 0) ∧
    ∀ p, Q.IsMonomialExponent p → p ∈ AddSubmonoid.closure (G : Set (Q.TaylorVars → ℤ)) := by
  classical
  obtain ⟨G0, hG0, -⟩ := Q.L.fg.exists_minimal_closure_eq
  set G := (G0.filter (· ≠ 0)).image Q.extendExponentByZero ∪ Finset.univ.image (fun j => (Pi.single (Sum.inr (Sum.inl j)) 1 : Q.TaylorVars → ℤ))
    with hG
  refine ⟨G, ?_, ?_⟩
  · intro g hg
    rcases Finset.mem_union.1 hg with h | h
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
      obtain ⟨ha1, ha0⟩ := Finset.mem_filter.1 ha
      refine ⟨Q.isMonomialExponent_extendExponentByZero (hG0 ▸ AddSubmonoid.subset_closure ha1), ?_⟩
      intro h0; apply ha0; funext i; have := congrFun h0 (Sum.inl i); simpa [extendExponentByZero] using this
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 h
      refine ⟨Q.isMonomialExponent_single _ rfl, ?_⟩
      intro h0; have := congrFun h0 (Sum.inr (Sum.inl j)); simp at this
  · intro p hp
    have hemb : ∀ b ∈ AddSubmonoid.closure (G0 : Set (Fin Q.L.r → ℤ)),
        Q.extendExponentByZero b ∈ AddSubmonoid.closure (G : Set (Q.TaylorVars → ℤ)) := by
      intro b hb
      induction hb using AddSubmonoid.closure_induction with
      | mem g hg =>
        by_cases h0 : g = 0
        · subst h0
          have : Q.extendExponentByZero 0 = 0 := by funext i; rcases i with i | i <;> simp [extendExponentByZero]
          rw [this]; exact AddSubmonoid.zero_mem _
        · exact AddSubmonoid.subset_closure (Finset.mem_union_left _
            (Finset.mem_image.2 ⟨g, Finset.mem_filter.2 ⟨hg, h0⟩, rfl⟩))
      | zero =>
        have : Q.extendExponentByZero 0 = 0 := by funext i; rcases i with i | i <;> simp [extendExponentByZero]
        rw [this]; exact AddSubmonoid.zero_mem _
      | add x y _ _ hx hy => rw [extendExponentByZero_add]; exact AddSubmonoid.add_mem _ hx hy
    have hsplit : p = Q.extendExponentByZero (fun i => p (Sum.inl i)) +
        ∑ j, (p (Sum.inr (Sum.inl j))).toNat • (Pi.single (Sum.inr (Sum.inl j)) 1 : Q.TaylorVars → ℤ) := by
      funext i
      rcases i with a | j | j
      · simp [extendExponentByZero]
      · simp only [Pi.add_apply, extendExponentByZero, Sum.elim_inr, Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
          Sum.inr.injEq, Sum.inl.injEq, zero_add]
        rw [Finset.sum_eq_single j (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
        simp [Int.toNat_of_nonneg (hp.2.1 j)]
      · simp [extendExponentByZero, hp.2.2 j]
    rw [hsplit]
    refine AddSubmonoid.add_mem _ (hemb _ (hG0 ▸ hp.1)) (AddSubmonoid.sum_mem _ fun j _ => ?_)
    exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩))) _

end TaylorChartData
end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.TaylorApproximation
