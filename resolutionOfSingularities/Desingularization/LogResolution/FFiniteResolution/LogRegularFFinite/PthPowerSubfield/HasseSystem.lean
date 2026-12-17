import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.ApproxConstantLift
open scoped BigOperators
open MvPowerSeries IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TaylorChartOrder

open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.LogResolution.BirationalAlgebra.LogCharts Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX

universe u

namespace TaylorChartData
variable {k K : Type u} [Field k] [Field K] [Algebra k K] (Q : TaylorChartData k K)

def embedExponent (b : Fin Q.L.r → ℤ) : Q.TaylorVar → ℤ := Sum.elim b (fun _ => 0)

theorem embedExponent_add (a b : Fin Q.L.r → ℤ) : Q.embedExponent (a + b) = Q.embedExponent a + Q.embedExponent b := by
  funext i; rcases i with i | i <;> simp [embedExponent]

theorem isValidExponent_embedExponent {b : Fin Q.L.r → ℤ} (hb : b ∈ Q.L.Q) : Q.IsValidExponent (Q.embedExponent b) :=
  ⟨by simpa [embedExponent] using hb, fun _ => by simp [embedExponent], fun _ => by simp [embedExponent]⟩

theorem laurentMonomial_embedExponent (b : Fin Q.L.r → ℤ) : Q.laurentMonomial (Q.embedExponent b) = Desingularization.LogResolution.BirationalAlgebra.LogCharts.laurentMonomial Q.L.e b := by
  rw [laurentMonomial_eq_mul_prod_parameters]; simp [embedExponent]

theorem laurentMonomial_single_eq_parameters (j : Fin Q.L.c) : Q.laurentMonomial (Pi.single (Sum.inr (Sum.inl j)) 1) = Q.L.y j := by
  rw [laurentMonomial, Finset.prod_eq_single (Sum.inr (Sum.inl j))]
  · simp [coordUnit]
  · intro b _ hb; rw [Pi.single_eq_of_ne hb, zpow_zero]
  · simp

variable [IsLocalRing Q.R]

theorem maximalIdeal_eq_span_monomial : maximalIdeal Q.R = Ideal.span {x | ∃ p, Q.IsValidExponent p ∧ p ≠ 0 ∧ x = Q.monomial p} := by
  apply le_antisymm
  · intro x hx
    rw [mem_maximalIdeal_iff, Q.L.maxl] at hx
    have key : ∀ z ∈ Submodule.span Q.R ({f | ∃ a ∈ Q.L.Q, a ≠ 0 ∧ f = ((∏ i, Q.L.e i ^ a i : Kˣ) : K)} ∪
        Set.range Q.L.y), ∃ w ∈ Ideal.span {x | ∃ p, Q.IsValidExponent p ∧ p ≠ 0 ∧ x = Q.monomial p}, (w : K) = z := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        rcases hz with ⟨a, ha, ha0, rfl⟩ | ⟨j, rfl⟩
        · refine ⟨Q.monomial (Q.embedExponent a), Ideal.subset_span ⟨_, Q.isValidExponent_embedExponent ha, ?_, rfl⟩, ?_⟩
          · intro h; apply ha0; funext i; have := congrFun h (Sum.inl i); simpa [embedExponent] using this
          · rw [coe_monomial _ (Q.isValidExponent_embedExponent ha), laurentMonomial_embedExponent]; rfl
        · refine ⟨Q.monomial (Pi.single (Sum.inr (Sum.inl j)) 1),
            Ideal.subset_span ⟨_, Q.isValidExponent_single _ rfl, ?_, rfl⟩, ?_⟩
          · intro h; have := congrFun h (Sum.inr (Sum.inl j)); simp at this
          · rw [coe_monomial _ (Q.isValidExponent_single _ rfl), laurentMonomial_single_eq_parameters]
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
      set s : Q.TaylorVar → ℤ := Pi.single (Sum.inr (Sum.inl j)) 1 with hs
      have hv : Q.IsValidExponent (p - s) := by
        refine ⟨?_, fun j' => ?_, fun j' => ?_⟩
        · have : (fun i => (p - s) (Sum.inl i)) = fun i => p (Sum.inl i) := by funext i; simp [hs]
          rw [this]; exact hp.1
        · have h1 := hp.2.1 j'
          by_cases hjj : j' = j
          · subst hjj; have := hp.2.1 j'; simp [hs]; omega
          · simp [hs, hjj, h1]
        · simp [hs, hp.2.2 j']
      have he : p = s + (p - s) := by abel
      rw [he, Q.monomial_add (Q.isValidExponent_single _ rfl) hv]
      refine Ideal.mul_mem_right _ _ ((mem_maximalIdeal_iff Q _).2 ?_)
      rw [coe_monomial _ (Q.isValidExponent_single _ rfl), laurentMonomial_single_eq_parameters, Q.L.maxl]
      exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
    · set b := fun i => p (Sum.inl i) with hbdef
      have hv : Q.IsValidExponent (p - Q.embedExponent b) := by
        refine ⟨?_, fun j' => ?_, fun j' => ?_⟩
        · have : (fun i => (p - Q.embedExponent b) (Sum.inl i)) = 0 := by funext i; simp [embedExponent, hbdef]
          rw [this]; exact Q.L.Q.zero_mem
        · simp [embedExponent, hp.2.1 j']
        · simp [embedExponent, hp.2.2 j']
      have he : p = Q.embedExponent b + (p - Q.embedExponent b) := by abel
      rw [he, Q.monomial_add (Q.isValidExponent_embedExponent hp.1) hv]
      refine Ideal.mul_mem_right _ _ ((mem_maximalIdeal_iff Q _).2 ?_)
      rw [coe_monomial _ (Q.isValidExponent_embedExponent hp.1), laurentMonomial_embedExponent]
      exact laurentMonomial_mem_nonUnits Q.L hp.1 hb

theorem exists_finset_isValidExponent_closure : ∃ G : Finset (Q.TaylorVar → ℤ), (∀ g ∈ G, Q.IsValidExponent g ∧ g ≠ 0) ∧
    ∀ p, Q.IsValidExponent p → p ∈ AddSubmonoid.closure (G : Set (Q.TaylorVar → ℤ)) := by
  classical
  obtain ⟨G0, hG0, -⟩ := Q.L.fg.exists_minimal_closure_eq
  set G := (G0.filter (· ≠ 0)).image Q.embedExponent ∪ Finset.univ.image (fun j => (Pi.single (Sum.inr (Sum.inl j)) 1 : Q.TaylorVar → ℤ))
    with hG
  refine ⟨G, ?_, ?_⟩
  · intro g hg
    rcases Finset.mem_union.1 hg with h | h
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
      obtain ⟨ha1, ha0⟩ := Finset.mem_filter.1 ha
      refine ⟨Q.isValidExponent_embedExponent (hG0 ▸ AddSubmonoid.subset_closure ha1), ?_⟩
      intro h0; apply ha0; funext i; have := congrFun h0 (Sum.inl i); simpa [embedExponent] using this
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 h
      refine ⟨Q.isValidExponent_single _ rfl, ?_⟩
      intro h0; have := congrFun h0 (Sum.inr (Sum.inl j)); simp at this
  · intro p hp
    have hemb : ∀ b ∈ AddSubmonoid.closure (G0 : Set (Fin Q.L.r → ℤ)),
        Q.embedExponent b ∈ AddSubmonoid.closure (G : Set (Q.TaylorVar → ℤ)) := by
      intro b hb
      induction hb using AddSubmonoid.closure_induction with
      | mem g hg =>
        by_cases h0 : g = 0
        · subst h0
          have : Q.embedExponent 0 = 0 := by funext i; rcases i with i | i <;> simp [embedExponent]
          rw [this]; exact AddSubmonoid.zero_mem _
        · exact AddSubmonoid.subset_closure (Finset.mem_union_left _
            (Finset.mem_image.2 ⟨g, Finset.mem_filter.2 ⟨hg, h0⟩, rfl⟩))
      | zero =>
        have : Q.embedExponent 0 = 0 := by funext i; rcases i with i | i <;> simp [embedExponent]
        rw [this]; exact AddSubmonoid.zero_mem _
      | add x y _ _ hx hy => rw [embedExponent_add]; exact AddSubmonoid.add_mem _ hx hy
    have hsplit : p = Q.embedExponent (fun i => p (Sum.inl i)) +
        ∑ j, (p (Sum.inr (Sum.inl j))).toNat • (Pi.single (Sum.inr (Sum.inl j)) 1 : Q.TaylorVar → ℤ) := by
      funext i
      rcases i with a | j | j
      · simp [embedExponent]
      · simp only [Pi.add_apply, embedExponent, Sum.elim_inr, Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
          Sum.inr.injEq, Sum.inl.injEq, zero_add]
        rw [Finset.sum_eq_single j (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
        simp [Int.toNat_of_nonneg (hp.2.1 j)]
      · simp [embedExponent, hp.2.2 j]
    rw [hsplit]
    refine AddSubmonoid.add_mem _ (hemb _ (hG0 ▸ hp.1)) (AddSubmonoid.sum_mem _ fun j _ => ?_)
    exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩))) _

noncomputable def hasseSystem : Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.HasseMonomialData (Desingularization.LogResolution.primeSubfield k) Q.R Q.TaylorVar where
  D := Q.hasseDeriv
  D_zero := Q.hasseDeriv_zero
  leib := Q.hasseDeriv_mul
  isY := Q.isYVar
  isW := Q.isWVar
  Valid := Q.IsValidExponent
  mon := Q.monomial
  valid_add _ _ hp hq := Q.isValidExponent_add hp hq
  mon_add _ _ hp hq := Q.monomial_add hp hq
  valid_zero := Q.isValidExponent_zero
  mon_zero := Q.monomial_zero
  valid_single := Q.isValidExponent_single
  delta _ N hp := Q.monomial_mul_hasseDeriv_monomial hp N
  coeff_eq_zero_of_exists_isW _ N hp hN := Q.coeffProdOneAddXZPow_eq_zero_of_isWVar hp N hN
  ylead := Q.yExponent
  ylead_spec _ hp := Q.yExponent_spec hp
  m_span := Q.maximalIdeal_eq_span_monomial
  gens := Q.exists_finset_isValidExponent_closure

theorem hasseSystem_existsApproxConstantLift (p : ℕ) [Fact p.Prime] [CharP K p] (hp : ringExpChar K = p) : Q.hasseSystem.ExistsApproxConstantLift := by
  intro n u
  obtain ⟨l, hul, hl⟩ := Q.exists_isApproxConstant_lift p hp n u
  refine ⟨l, hul, fun N hNW hN0 => ?_⟩
  by_cases hdeg : N.degree < n
  · have hD : Q.hasseDeriv N l = 0 := by
      apply Subtype.ext
      rw [coe_hasseDeriv]
      have h1 := hl N (lt_trans hdeg (Nat.lt_pow_self (Fact.out : p.Prime).one_lt))
      have hExpZeroOnWVars : ∀ i, Q.isWVar i = true → N i = 0 := hNW
      rw [map_sub, coeff_taylorKillW, if_pos hExpZeroOnWVars, coeff_C, if_neg hN0, sub_zero] at h1
      rw [ZeroMemClass.coe_zero]; exact h1
    show Q.hasseDeriv N l ∈ _
    rw [hD]; exact Ideal.zero_mem _
  · rw [show n - N.degree = 0 by omega, pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top

end TaylorChartData
end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TaylorChartOrder
