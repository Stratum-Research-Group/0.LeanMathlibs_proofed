import Desingularization.SemistableReduction.LevelSubgroups.SeriesInXPowIndependence
universe u

namespace Desingularization.SemistableReduction.AnalyticFrames.AdditiveSeries

noncomputable section
open PowerSeries Module Submodule

attribute [local instance] charP_powerSeries

theorem pow_prime_pow_mem_additiveElements {E Rg : Type u} [Field E] [CommRing Rg] [Algebra E Rg] (p : ℕ) [Fact p.Prime]
    [CharP Rg p] {N : ℕ} (z : Fin N → Rg) {x : Rg} (hx : x ∈ additiveElements (E := E) p z) (j : ℕ) :
    x ^ p ^ j ∈ additiveElements (E := E) p z := by
  induction j with
  | zero => simpa using hx
  | succ j ih => rw [pow_succ, pow_mul]; exact pow_mem_additiveElements p z ih

theorem exists_additivePolyEval_rewrite_of_support_prime_pow (p : ℕ) [Fact p.Prime] {E : Type u} [Field E] [CharP E p] {N : ℕ}
    (ψ : Fin N → PowerSeries E) (hψ : ∀ i n, PowerSeries.coeff n (ψ i) ≠ 0 → ∃ e, n = p ^ e)
    (hψ0 : ψ ≠ 0) : ∃ M₀ : ℕ, ∀ M, M₀ ≤ M →
      ∃ (m : ℕ) (χ : Fin m → Fin N → Polynomial E), 0 < m ∧
        (∀ l n, PowerSeries.coeff n (Desingularization.SemistableReduction.AlgClosedValuedFields.additivePolyEval p (χ l) ψ) ≠ 0 → p ^ M ∣ n) ∧
        ∀ f : MvPolynomial (Fin N) E,
          (∀ n, PowerSeries.coeff n (MvPolynomial.aeval ψ f) ≠ 0 → p ^ M ∣ n) →
          ∃! f' : MvPolynomial (Fin m) E,
            MvPolynomial.aeval ψ f = MvPolynomial.aeval (fun l => Desingularization.SemistableReduction.AlgClosedValuedFields.additivePolyEval p (χ l) ψ) f' := by
  classical
  have hp1 := (Fact.out : p.Prime).one_lt
  have hsh : ∀ i, IsAdditiveSeries p (ψ i) := hψ
  obtain ⟨n, hn⟩ := Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.exists_forall_ge_gradedFinrank_eq (E := E) p ψ
  obtain ⟨Fk, hFk⟩ := Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.exists_finset_of_forall_apply_eq_zero (X := ℕ) (V := Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.powSpanFiltration (E := E) p ψ (n + 1))
    (fun k => (coeff k : E⟦X⟧ →ₗ[E] E).comp (Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.powSpanFiltration (E := E) p ψ (n + 1)).subtype)
    (fun x hx => Subtype.ext (PowerSeries.ext fun k => by simpa using hx k))
  refine ⟨Fk.sup id + 1, fun M hM => ?_⟩
  have hUF : ∀ x ∈ additiveElements (E := E) p ψ ⊓ Subalgebra.toSubmodule (subalgebraSeriesInXPow (E := E) p M),
      x ^ p ∈ additiveElements (E := E) p ψ ⊓ Subalgebra.toSubmodule (subalgebraSeriesInXPow (E := E) p M) :=
    fun x hx => mem_inf.2 ⟨pow_mem_additiveElements p ψ (mem_inf.1 hx).1, Subalgebra.pow_mem _ (mem_inf.1 hx).2 _⟩
  have hUL : ∀ x ∈ additiveElements (E := E) p ψ ⊓ Subalgebra.toSubmodule (subalgebraSeriesInXPow (E := E) p M),
      ∃ e, x ∈ Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.powSpanFiltration (E := E) p ψ e :=
    fun x hx => exists_mem_filtration_of_mem_additiveElements p ψ (mem_inf.1 hx).1
  have hU0 : (additiveElements (E := E) p ψ ⊓ Subalgebra.toSubmodule (subalgebraSeriesInXPow (E := E) p M)) ⊓ Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.powSpanFiltration p ψ (n + 1) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨hxU, hxL⟩ := mem_inf.1 hx
    have hxV : x ∈ subalgebraSeriesInXPow (E := E) p M := (mem_inf.1 hxU).2
    have hxS := isAdditiveSeries_of_mem_additiveElements p ψ hsh (mem_inf.1 hxU).1
    have := hFk ⟨x, hxL⟩ (fun k hk => by
      by_contra hc
      have hc' : coeff k x ≠ 0 := by simpa using hc
      have hk0 : k ≠ 0 := by
        rintro rfl; exact hc' (coeff_zero_eq_zero_of_isAdditiveSeries p hxS)
      have h1 : p ^ M ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) (hxV k hc')
      have h2 : k ≤ Fk.sup id := Finset.le_sup (f := id) hk
      have h3 : M < p ^ M := Nat.lt_pow_self hp1
      omega)
    exact (mem_bot E).2 (congrArg Subtype.val this)
  obtain ⟨m, χ, hχU, hχli, hUspan⟩ := Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.exists_basis_pow_pow p ψ _ hUF hn hU0 hUL
  have hχA : ∀ l, χ l ∈ additiveElements (E := E) p ψ := fun l => (mem_inf.1 (hχU l)).1
  have hχV : ∀ l, χ l ∈ subalgebraSeriesInXPow (E := E) p M := fun l => (mem_inf.1 (hχU l)).2
  choose χp hχp using fun l => exists_additivePolyEval_eq_of_mem_additiveElements p ψ (hχA l)
  have hχfun : (fun l => Desingularization.SemistableReduction.AlgClosedValuedFields.additivePolyEval p (χp l) ψ) = χ := funext fun l => (hχp l).symm
  refine ⟨m, χp, ?_, ?_, ?_⟩
  · by_contra hm
    obtain ⟨i, hi⟩ : ∃ i, ψ i ≠ 0 := by
      by_contra h; push Not at h; exact hψ0 (funext h)
    have hyU : ψ i ^ p ^ M ∈ additiveElements (E := E) p ψ ⊓ Subalgebra.toSubmodule (subalgebraSeriesInXPow (E := E) p M) :=
      mem_inf.2 ⟨subset_span ⟨(i, M), rfl⟩, pow_prime_pow_mem_subalgebraSeriesInXPow p (ψ i) M⟩
    have := hUspan hyU
    have hm0 : m = 0 := by omega
    subst hm0
    rw [Set.range_eq_empty, span_empty] at this
    exact pow_ne_zero _ hi ((mem_bot E).1 this)
  · intro l k hk
    rw [← hχp l] at hk
    exact hχV l k hk
  intro f hf
  have hfV : MvPolynomial.aeval ψ f ∈ subalgebraSeriesInXPow (E := E) p M := hf
  obtain ⟨r, β, ex, hβA, hinj, hexM, hlead, hlow, hAβ⟩ := exists_complement_mod_subalgebraSeriesInXPow p ψ hsh M
  have hUP : additiveElements (E := E) p ψ ⊓ Subalgebra.toSubmodule (subalgebraSeriesInXPow (E := E) p M) ≤
      Subalgebra.toSubmodule (Algebra.adjoin E (Set.range χ)) :=
    hUspan.trans (span_le.2 (by
      rintro _ ⟨q, rfl⟩
      exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_range_self q.1)) _))
  have hAPβ : ∀ a ∈ additiveElements (E := E) p ψ,
      a ∈ Subalgebra.toSubmodule (Algebra.adjoin E (Set.range χ)) ⊔ span E (Set.range β) :=
    fun a ha => sup_le_sup_right hUP _ (hAβ ha)
  have hβp : ∀ j, β j ^ p ∈
      Subalgebra.toSubmodule (Algebra.adjoin E (Set.range χ)) ⊔ span E (Set.range β) :=
    fun j => hAPβ _ (pow_mem_additiveElements p ψ (hβA j))
  have hFt : MvPolynomial.aeval ψ f ∈
      Algebra.adjoin E (((Algebra.adjoin E (Set.range χ)) : Set E⟦X⟧) ∪ Set.range β) := by
    have h1 : Algebra.adjoin E (Set.range ψ) ≤
        Algebra.adjoin E (((Algebra.adjoin E (Set.range χ)) : Set E⟦X⟧) ∪ Set.range β) := by
      apply Algebra.adjoin_le
      rintro _ ⟨i, rfl⟩
      have hzi : ψ i ∈ additiveElements (E := E) p ψ := subset_span ⟨(i, 0), by simp⟩
      obtain ⟨y, hy, w, hw, hyw⟩ := mem_sup.1 (hAPβ _ hzi)
      rw [← hyw]
      refine add_mem (Algebra.subset_adjoin (Or.inl hy)) ?_
      have hw' : w ∈ Subalgebra.toSubmodule (Algebra.adjoin E (Set.range β)) :=
        (Algebra.span_le_adjoin E _) hw
      exact Algebra.adjoin_mono Set.subset_union_right hw'
    apply h1
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨f, rfl⟩
  obtain ⟨x, hxP, hxF⟩ := Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.exists_sum_mul_truncMonomial_of_mem p _ β (Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.mem_spanMulTruncMonomial_of_mem_adjoin p _ β hβp hFt)
  have hx0 := eq_zero_of_sum_mul_mem_subalgebraSeriesInXPow p M χ hχV β ex hinj hexM hlead hlow x hxP _ hxF hfV
  have hF0 : MvPolynomial.aeval ψ f = x 0 := by
    rw [hxF, Finset.sum_eq_single 0 (fun k _ hk => by rw [hx0 k hk, zero_mul]) (by simp)]
    simp [Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.truncMonomial]
  obtain ⟨f', hf'⟩ : ∃ f', MvPolynomial.aeval χ f' = x 0 := by
    have := hxP 0
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    exact this
  rw [hχfun]
  refine ⟨f', hF0.trans hf'.symm, fun f'' hf'' => ?_⟩
  have hf3 : MvPolynomial.aeval ψ f = MvPolynomial.aeval χ f'' := hf''
  have hpbw : ∀ J, LinearIndependent E (Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.truncMonomial p (frobeniusPowFamily p χ J)) := by
    intro J
    have hA : ∀ i, frobeniusPowFamily p χ J i ∈ additiveElements (E := E) p ψ :=
      fun i => pow_prime_pow_mem_additiveElements p ψ (hχA _) _
    have hind : LinearIndependent E (frobeniusPowFamily p χ J) := by
      have := hχli.comp
        (fun i : Fin (m * J) => ((finProdFinEquiv.symm i).1, ((finProdFinEquiv.symm i).2 : ℕ)))
        (by
          intro i i' h
          simp only [Prod.mk.injEq] at h
          apply finProdFinEquiv.symm.injective
          exact Prod.ext h.1 (Fin.ext h.2))
      exact this
    exact linearIndependent_truncatedMonomials_of_isAdditiveSeries p _ (fun i => isAdditiveSeries_of_mem_additiveElements p ψ hsh (hA i)) hind
  have h2 : MvPolynomial.aeval χ (f'' - f') = 0 := by
    rw [map_sub, ← hf3, hF0, hf', sub_self]
  exact sub_eq_zero.1 (eq_zero_of_aeval_eq_zero_of_linearIndependent_frobeniusPow p χ hpbw _ h2)

end
end Desingularization.SemistableReduction.AnalyticFrames.AdditiveSeries
