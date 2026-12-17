import Desingularization.LogResolution.IsometricExtensions.PowOrthonormalBoxBasis
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.PthPowerSpan

universe u
namespace Desingularization.LogResolution.FiberSystems.TaylorLevelComponents

variable {E : Type u} [NormedField E] [IsUltrametricDist E] {σ : Type} [Fintype σ] [DecidableEq σ]

noncomputable def addXPow (u : σ → E) (e : σ → ℕ) : MvPowerSeries σ E := ∏ m, (C (u m) + X m) ^ e m

noncomputable def powIdeal (σ : Type) (E : Type u) [NormedField E] (q : ℕ) : Ideal (MvPowerSeries σ E) :=
  Ideal.span (Set.range fun m : σ => (X m : MvPowerSeries σ E) ^ q)

lemma addXPow_add (u : σ → E) (e f : σ → ℕ) : addXPow u (e + f) = addXPow u e * addXPow u f := by
  simp [addXPow, pow_add, Finset.prod_mul_distrib]

lemma coeff_eq_zero_of_mem_powIdeal {q : ℕ} {f : MvPowerSeries σ E} (hf : f ∈ powIdeal σ E q) (J : σ →₀ ℕ)
    (hJ : ∀ m, J m < q) : coeff J f = 0 := by
  obtain ⟨c, rfl⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hf
  rw [map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [X_pow_eq, coeff_mul_monomial, if_neg]
  rw [Finsupp.single_le_iff]; exact not_le.2 (hJ m)

lemma coeff_eq_of_mk_eq {q : ℕ} {f g : MvPowerSeries σ E}
    (h : Ideal.Quotient.mk (powIdeal σ E q) f = Ideal.Quotient.mk (powIdeal σ E q) g) (J : σ →₀ ℕ)
    (hJ : ∀ m, J m < q) : coeff J f = coeff J g := by
  have := coeff_eq_zero_of_mem_powIdeal (Ideal.Quotient.eq.1 h) J hJ
  rwa [map_sub, sub_eq_zero] at this

variable {p : ℕ} [hp : Fact p.Prime] [CharP E p]

lemma charP_mvPowerSeries : CharP (MvPowerSeries σ E) p :=
  charP_of_injective_ringHom (f := (C : E →+* MvPowerSeries σ E))
    (fun a b h => by simpa using congrArg constantCoeff h) p

lemma mk_C_add_X_pow (N : ℕ) (c : E) (m : σ) :
    Ideal.Quotient.mk (powIdeal σ E (p ^ N)) ((C c + X m) ^ p ^ N) =
      Ideal.Quotient.mk (powIdeal σ E (p ^ N)) (C (c ^ p ^ N)) := by
  have := charP_mvPowerSeries (σ := σ) (E := E) (p := p)
  have h0 : Ideal.Quotient.mk (powIdeal σ E (p ^ N)) ((X m : MvPowerSeries σ E) ^ p ^ N) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨m, rfl⟩)
  rw [add_pow_char_pow, map_add, h0, add_zero, map_pow C]

lemma mk_addXPow_eq_mod_mul_div (u : σ → E) (N : ℕ) (e : σ → ℕ) :
    Ideal.Quotient.mk (powIdeal σ E (p ^ N)) (addXPow u e) =
      Ideal.Quotient.mk (powIdeal σ E (p ^ N)) (addXPow u (fun m => e m % p ^ N) *
        C (monomial u (fun m => e m / p ^ N) ^ p ^ N)) := by
  have he : ∀ m, e m = e m % p ^ N + p ^ N * (e m / p ^ N) := fun m => (Nat.mod_add_div _ _).symm
  have h1 : addXPow u e = addXPow u (fun m => e m % p ^ N) *
      ∏ m, ((C (u m) + X m) ^ p ^ N) ^ (e m / p ^ N) := by
    simp only [addXPow, ← Finset.prod_mul_distrib, ← pow_mul, ← pow_add]
    exact Finset.prod_congr rfl fun m _ => by rw [← he m]
  rw [h1, map_mul, map_mul, map_prod]
  congr 1
  calc ∏ m, Ideal.Quotient.mk (powIdeal σ E (p ^ N)) (((C (u m) + X m) ^ p ^ N) ^ (e m / p ^ N))
      = ∏ m, Ideal.Quotient.mk (powIdeal σ E (p ^ N)) (C (u m ^ p ^ N)) ^ (e m / p ^ N) :=
        Finset.prod_congr rfl fun m _ => by rw [map_pow, mk_C_add_X_pow]
    _ = Ideal.Quotient.mk (powIdeal σ E (p ^ N)) (C (∏ m, (u m ^ p ^ N) ^ (e m / p ^ N))) := by
        simp only [map_prod, map_pow]
    _ = _ := by
        congr 2
        simp only [monomial, ← Finset.prod_pow, ← pow_mul]
        exact Finset.prod_congr rfl fun m _ => by rw [mul_comm]

variable (u : σ → E) (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u)

noncomputable def levelComponents (N : ℕ) (x : E) : (σ → Fin (p ^ (N + 1))) → E :=
  Classical.choose ((isPowOrthonormalBasis_boxBasis_pow_succ hu N).span x)

lemma eq_sum_boxBasis_mul_levelComponents_pow (N : ℕ) (x : E) :
    x = ∑ I, boxBasis u (p ^ (N + 1)) I * levelComponents u hu N x I ^ p ^ (N + 1) :=
  Classical.choose_spec ((isPowOrthonormalBasis_boxBasis_pow_succ hu N).span x)

noncomputable def taylorPolynomial (N : ℕ) (x : E) : MvPowerSeries σ E :=
  ∑ I : σ → Fin (p ^ (N + 1)), addXPow u (fun m => (I m : ℕ)) * C (levelComponents u hu N x I ^ p ^ (N + 1))

lemma mk_taylorPolynomial_eq_of_eq_sum (N : ℕ) (x : E) {ι : Type} [Fintype ι] (e : ι → σ → ℕ) (a : ι → E)
    (hx : x = ∑ i, monomial u (e i) * a i ^ p ^ (N + 1)) :
    Ideal.Quotient.mk (powIdeal σ E (p ^ (N + 1))) (taylorPolynomial u hu N x) =
      Ideal.Quotient.mk (powIdeal σ E (p ^ (N + 1))) (∑ i, addXPow u (e i) * C (a i ^ p ^ (N + 1))) := by
  classical
  have hq : 0 < p ^ (N + 1) := pow_pos hp.out.pos _
  let r : ι → σ → Fin (p ^ (N + 1)) := fun i m => ⟨e i m % p ^ (N + 1), Nat.mod_lt _ hq⟩
  let b : ι → E := fun i => monomial u (fun m => e i m / p ^ (N + 1)) * a i
  have hmon : ∀ i, monomial u (e i) * a i ^ p ^ (N + 1) =
      boxBasis u (p ^ (N + 1)) (r i) * b i ^ p ^ (N + 1) := by
    intro i
    have he : e i = (fun m => e i m % p ^ (N + 1)) + p ^ (N + 1) • (fun m => e i m / p ^ (N + 1)) := by
      funext m; simp [Nat.mod_add_div]
    conv_lhs => rw [he, monomial_add, monomial_nsmul]
    simp only [boxBasis, r, b, mul_pow]; ring
  let c : (σ → Fin (p ^ (N + 1))) → E := fun I => ∑ i ∈ Finset.univ.filter (fun i => r i = I), b i
  have hc : ∀ I, c I ^ p ^ (N + 1) =
      ∑ i ∈ Finset.univ.filter (fun i => r i = I), b i ^ p ^ (N + 1) := fun I => by
    simp only [c]; rw [sum_pow_char_pow]
  have hxc : x = ∑ I, boxBasis u (p ^ (N + 1)) I * c I ^ p ^ (N + 1) := by
    conv_lhs => rw [hx]
    simp_rw [hmon, hc, Finset.mul_sum]
    rw [← Finset.sum_fiberwise Finset.univ r (fun i => boxBasis u (p ^ (N + 1)) (r i) * b i ^ p ^ (N + 1))]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.1 hi).2]
  have hdc : levelComponents u hu N x = c :=
    eq_of_sum_mul_pow_eq (isPowOrthonormalBasis_boxBasis_pow_succ hu N) (N + 1) rfl _ _ ((eq_sum_boxBasis_mul_levelComponents_pow u hu N x).symm.trans hxc)
  have ht : taylorPolynomial u hu N x = ∑ i, addXPow u (fun m => (r i m : ℕ)) * C (b i ^ p ^ (N + 1)) := by
    simp only [taylorPolynomial, hdc]
    simp_rw [hc, map_sum, Finset.mul_sum]
    rw [← Finset.sum_fiberwise Finset.univ r
      (fun i => addXPow u (fun m => (r i m : ℕ)) * C (b i ^ p ^ (N + 1)))]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.1 hi).2]
  rw [ht, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul (Ideal.Quotient.mk _) (addXPow u (e i)), mk_addXPow_eq_mod_mul_div u (N + 1) (e i), ← map_mul]
  congr 1
  simp only [b, mul_pow, map_mul, mul_assoc]
  rfl

lemma coeff_taylorPolynomial_eq_add (N k : ℕ) (x : E) (J : σ →₀ ℕ) (hJ : ∀ m, J m < p ^ (N + 1)) :
    coeff J (taylorPolynomial u hu N x) = coeff J (taylorPolynomial u hu (N + k) x) := by
  apply coeff_eq_of_mk_eq _ J hJ
  have hpow : ∀ y : E, (y ^ p ^ k) ^ p ^ (N + 1) = y ^ p ^ (N + k + 1) := by
    intro y; rw [← pow_mul, ← pow_add, show k + (N + 1) = N + k + 1 by omega]
  rw [mk_taylorPolynomial_eq_of_eq_sum u hu N x (fun I : σ → Fin (p ^ (N + k + 1)) => fun m => (I m : ℕ))
    (fun I => levelComponents u hu (N + k) x I ^ p ^ k)]
  · simp only [taylorPolynomial, hpow]
  · simp only [hpow]; exact eq_sum_boxBasis_mul_levelComponents_pow u hu (N + k) x

end Desingularization.LogResolution.FiberSystems.TaylorLevelComponents
