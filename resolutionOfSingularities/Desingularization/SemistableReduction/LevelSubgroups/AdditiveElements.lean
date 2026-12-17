import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.BoundedPowerSeries.CoordinateFunctions
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.ArcSettings
open Module Submodule

universe u

namespace Desingularization.SemistableReduction.AnalyticFrames.AdditiveSeries

noncomputable section
variable {E : Type u} {Rg : Type u} [Field E] [CommRing Rg] [Algebra E Rg] (p : ℕ) [Fact p.Prime]
  [CharP Rg p] {N : ℕ} (z : Fin N → Rg)

def additiveElements : Submodule E Rg := span E (Set.range fun q : Fin N × ℕ => z q.1 ^ p ^ q.2)

theorem exists_mem_filtration_of_mem_additiveElements {x : Rg} (hx : x ∈ additiveElements (E := E) p z) : ∃ e, x ∈ Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.powSpanFiltration (E := E) p z e := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨i, n⟩, rfl⟩ := hx
    exact ⟨n + 1, Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.pow_pow_mem_powSpanFiltration p z (Nat.lt_succ_self n) i⟩
  | zero => exact ⟨0, zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨max a b, add_mem (Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.powSpanFiltration_mono p z (le_max_left a b) ha) (Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.powSpanFiltration_mono p z (le_max_right a b) hb)⟩
  | smul c x _ hx =>
    obtain ⟨a, ha⟩ := hx
    exact ⟨a, smul_mem _ _ ha⟩

theorem pow_mem_additiveElements {x : Rg} (hx : x ∈ additiveElements (E := E) p z) : x ^ p ∈ additiveElements (E := E) p z := by
  have := Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.pow_mem_span_image_pow p hx
  refine span_le.2 ?_ this
  rintro _ ⟨_, ⟨⟨i, n⟩, rfl⟩, rfl⟩
  exact subset_span ⟨(i, n + 1), by simp only; rw [← pow_mul, ← pow_succ]⟩

omit [CharP Rg p] in
theorem map_additivePolyEval {R S : Type u} [CommRing R] [CommRing S] [Algebra E R] [Algebra E S] (φ : R →ₐ[E] S)
    (χ : Fin N → Polynomial E) (w : Fin N → R) :
    φ (Desingularization.SemistableReduction.AlgClosedValuedFields.additivePolyEval p χ w) = Desingularization.SemistableReduction.AlgClosedValuedFields.additivePolyEval p χ (fun i => φ (w i)) := by
  simp only [Desingularization.SemistableReduction.AlgClosedValuedFields.additivePolyEval, map_sum, Polynomial.sum, map_mul, map_pow, AlgHom.commutes]

theorem exists_additivePolyEval_eq_of_mem_additiveElements {x : Rg} (hx : x ∈ additiveElements (E := E) p z) :
    ∃ χ : Fin N → Polynomial E, x = Desingularization.SemistableReduction.AlgClosedValuedFields.additivePolyEval p χ z := by
  classical
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨i, n⟩, rfl⟩ := hx
    refine ⟨Pi.single i (Polynomial.X ^ n), ?_⟩
    simp only [Desingularization.SemistableReduction.AlgClosedValuedFields.additivePolyEval]
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, Polynomial.sum_zero_index])
      (by simp)]
    rw [Pi.single_eq_same, ← Polynomial.monomial_one_right_eq_X_pow, Polynomial.sum_monomial_index]
    · simp
    · simp
  | zero => exact ⟨0, by simp [Desingularization.SemistableReduction.AlgClosedValuedFields.additivePolyEval]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    refine ⟨a + b, ?_⟩
    simp only [Desingularization.SemistableReduction.AlgClosedValuedFields.additivePolyEval, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.sum_add_index] <;> simp [add_mul]
  | smul c x _ hx =>
    obtain ⟨a, rfl⟩ := hx
    refine ⟨c • a, ?_⟩
    simp only [Desingularization.SemistableReduction.AlgClosedValuedFields.additivePolyEval, Pi.smul_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.sum_smul_index]
    · simp only [Polynomial.sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_mul, Algebra.smul_def, mul_assoc]
    · simp

omit [CharP Rg p] in
theorem sum_pow_mul_digits_eq_of_lt : ∀ (J a : ℕ), a < p ^ J → ∑ j ∈ Finset.range J, p ^ j * (a / p ^ j % p) = a := by
  have hp := (Fact.out : p.Prime).pos
  intro J
  induction J with
  | zero => intro a ha; simp at ha; simp [ha]
  | succ J ih =>
    intro a ha
    rw [Finset.sum_range_succ']
    have h1 : ∀ j ∈ Finset.range J, p ^ (j + 1) * (a / p ^ (j + 1) % p) = p * (p ^ j * (a / p / p ^ j % p)) := by
      intro j _
      rw [pow_succ', Nat.div_div_eq_div_mul, mul_assoc]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, ih (a / p) (by
      rw [Nat.div_lt_iff_lt_mul hp, ← pow_succ]; exact ha)]
    simp only [pow_zero, Nat.div_one, one_mul]
    exact Nat.div_add_mod a p

def frobeniusPowFamily {m : ℕ} (χ : Fin m → Rg) (J : ℕ) (i : Fin (m * J)) : Rg :=
  χ (finProdFinEquiv.symm i).1 ^ p ^ ((finProdFinEquiv.symm i).2 : ℕ)

omit [CharP Rg p] in
theorem eq_zero_of_aeval_eq_zero_of_linearIndependent_frobeniusPow {m : ℕ} (χ : Fin m → Rg) (hpbw : ∀ J, LinearIndependent E (Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.truncMonomial p (frobeniusPowFamily p χ J)))
    (q : MvPolynomial (Fin m) E) (hq : MvPolynomial.aeval χ q = 0) : q = 0 := by
  classical
  have hp1 := (Fact.out : p.Prime).one_lt
  have hp := (Fact.out : p.Prime).pos
  set B := q.support.sup fun a => ∑ l, a l with hB
  set J := B + 1 with hJ
  have hbd : ∀ a ∈ q.support, ∀ l, a l < p ^ J := by
    intro a ha l
    have h1 : a l ≤ ∑ l, a l := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
    have h2 : ∑ l, a l ≤ B := Finset.le_sup (f := fun a => ∑ l, a l) ha
    have h3 : J < p ^ J := Nat.lt_pow_self hp1
    omega
  let kd : (Fin m →₀ ℕ) → (Fin (m * J) → Fin p) := fun a i =>
    ⟨a (finProdFinEquiv.symm i).1 / p ^ ((finProdFinEquiv.symm i).2 : ℕ) % p, Nat.mod_lt _ hp⟩
  have hmon : ∀ a ∈ q.support, Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.truncMonomial p (frobeniusPowFamily p χ J) (kd a) = ∏ l, χ l ^ a l := by
    intro a ha
    simp only [Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.truncMonomial, frobeniusPowFamily, kd]
    rw [← Fintype.prod_equiv finProdFinEquiv (fun x : Fin m × Fin J => (χ x.1 ^ p ^ (x.2 : ℕ)) ^
      (a x.1 / p ^ (x.2 : ℕ) % p)) _ (fun x => by simp)]
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun l _ => ?_
    simp_rw [← pow_mul]
    rw [Finset.prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range (fun j => p ^ j * (a l / p ^ j % p)) J,
      sum_pow_mul_digits_eq_of_lt p J (a l) (hbd a ha l)]
  have hinj : Function.Injective fun a : q.support => kd a := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    ext l
    have hd : ∀ j : Fin J, a l / p ^ (j : ℕ) % p = b l / p ^ (j : ℕ) % p := by
      intro j
      have := congrFun h (finProdFinEquiv (l, j))
      simp only [kd, Equiv.symm_apply_apply, Fin.mk.injEq] at this
      exact this
    rw [← sum_pow_mul_digits_eq_of_lt p J (a l) (hbd a ha l), ← sum_pow_mul_digits_eq_of_lt p J (b l) (hbd b hb l)]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hd ⟨j, Finset.mem_range.1 hj⟩]
  have hli := (hpbw J).comp _ hinj
  have hsum : ∑ a : q.support, MvPolynomial.coeff a q • Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.truncMonomial p (frobeniusPowFamily p χ J) (kd a) = 0 := by
    rw [← hq, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.sum_coe_sort q.support
      (fun a => MvPolynomial.coeff a q • Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.truncMonomial p (frobeniusPowFamily p χ J) (kd a))]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [hmon a ha, Algebra.smul_def]
  have hc := Fintype.linearIndependent_iff.1 hli _ hsum
  rw [← MvPolynomial.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  intro a ha
  exact (MvPolynomial.mem_support_iff.1 ha) (hc ⟨a, ha⟩)

end
end Desingularization.SemistableReduction.AnalyticFrames.AdditiveSeries
