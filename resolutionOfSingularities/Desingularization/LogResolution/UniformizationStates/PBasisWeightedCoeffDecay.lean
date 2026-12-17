import Desingularization.LogResolution.UniformizationStates.WeightedCoeffDecay
import Desingularization.LogResolution.UniformizationStates.PBasisStabilization
open scoped NNReal
open MvPowerSeries MvPowerSeries.WithPiTopology

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.ConvergentArcs

theorem ne_zero_of_isPBasis {K : Type u} [Field K] (p : ℕ) [hp : Fact p.Prime] [CharP K p] {n : ℕ} {t : Fin n → K}
    (hτ : IsPBasis t) (i : Fin n) : t i ≠ 0 := by
  have hq : ringExpChar K = p := ringExpChar.eq K p
  have h : ∀ f : K, ∃! a : (Fin n → Fin p) → K, f = ∑ I, (∏ i, t i ^ (I i : ℕ)) * a I ^ p := by
    have h' : ∀ f : K, ∃! a : (Fin n → Fin (ringExpChar K)) → K,
        f = ∑ I, (∏ i, t i ^ (I i : ℕ)) * a I ^ ringExpChar K := hτ
    rw [hq] at h'; exact h'
  intro h0
  set I₀ : Fin n → Fin p := Function.update (fun _ => ⟨0, hp.out.pos⟩) i ⟨1, hp.out.one_lt⟩
  set b : (Fin n → Fin p) → K := fun I => if I = I₀ then 1 else 0
  have hb : (0 : K) = ∑ I, (∏ j, t j ^ (I j : ℕ)) * b I ^ p := by
    rw [Finset.sum_eq_single I₀ (fun I _ hI => by simp [b, hI, zero_pow hp.out.ne_zero])
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [I₀, h0]), zero_mul]
  have hz : (0 : K) = ∑ I : Fin n → Fin p, (∏ j, t j ^ (I j : ℕ)) * (fun _ => (0 : K)) I ^ p := by
    simp [zero_pow hp.out.ne_zero]
  have := (h 0).unique hb hz
  have h1 := congrFun this I₀
  simp [b] at h1

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]
  {P : Type u} [Field P] [Algebra k P] {n : ℕ}

theorem coeff_eq_finsum_taylor_of_isPBasis (τ : Fin n → K)
    (p : ℕ) [Fact p.Prime] [CharP k p] (hτ : IsPBasis τ)
    (T : K →ₐ[k] MvPowerSeries (Fin n) K) (hT0 : ∀ g, constantCoeff (T g) = g)
    (hT1 : ∀ i, T (τ i) = C (τ i) + X i)
    (φ χ : K →ₐ[k] PowerSeries P) (δ : Fin n → PowerSeries P)
    (hδ : ∀ i, PowerSeries.constantCoeff (δ i) = 0)
    (hχ0 : ∀ g, PowerSeries.constantCoeff (χ g) = PowerSeries.constantCoeff (φ g))
    (hχτ : ∀ i, χ (τ i) = φ (τ i) + δ i) (g : K) (m : ℕ) :
    PowerSeries.coeff m (χ g) =
      ∑ᶠ d : Fin n →₀ ℕ, PowerSeries.coeff m (φ (coeff d (T g)) * d.prod fun i e => δ i ^ e) := by
  classical
  letI : UniformSpace P := ⊥
  haveI : DiscreteUniformity P := ⟨rfl⟩
  haveI : DiscreteTopology P := ⟨rfl⟩
  let δ' : Fin n → MvPowerSeries Unit P := δ
  have hE : HasEval δ' := ⟨fun i => isTopologicallyNilpotent_of_constantCoeff_zero
    (hδ i), by simp⟩
  let A := MvPowerSeries.aeval (R := MvPowerSeries Unit P) hE
  let Mp : MvPowerSeries (Fin n) K →+* MvPowerSeries (Fin n) (MvPowerSeries Unit P) :=
    MvPowerSeries.map (φ : K →+* PowerSeries P)
  let ψr : K →+* PowerSeries P := A.toRingHom.comp (Mp.comp (T : K →+* MvPowerSeries (Fin n) K))
  have hψr : ∀ g, ψr g = A (Mp (T g)) := fun _ => rfl
  have hcoef : ∀ g m, PowerSeries.coeff m (ψr g) =
      ∑ᶠ d : Fin n →₀ ℕ, PowerSeries.coeff m (φ (coeff d (T g)) * d.prod fun i e => δ i ^ e) := by
    intro g m
    have h1 := (hasSum_aeval hE (Mp (T g))).map (coeff (Finsupp.single () m))
      (continuous_coeff P _)
    have hfin := Summable.hasFiniteSupport_of_discreteTopology _ h1.summable
    rw [hψr]
    change MvPowerSeries.coeff (Finsupp.single () m) _ = _
    rw [← h1.tsum_eq, tsum_eq_finsum hfin]
    apply finsum_congr
    intro d
    simp only [Function.comp_apply, smul_eq_mul, Mp, MvPowerSeries.coeff_map]
    rfl
  let ψ : K →ₐ[k] PowerSeries P :=
    { ψr with
      commutes' := by
        intro c
        change A (Mp (T (algebraMap k K c))) = _
        rw [T.commutes, MvPowerSeries.algebraMap_apply]
        simp only [Mp, MvPowerSeries.map_C]
        rw [← MvPolynomial.coe_C, MvPowerSeries.aeval_coe, MvPolynomial.aeval_C]
        simp }
  have hψ : ∀ g, ψ g = ψr g := fun _ => rfl
  have hψτ : ∀ i, ψ (τ i) = φ (τ i) + δ i := by
    intro i
    rw [hψ, hψr, hT1, map_add, MvPowerSeries.map_C, MvPowerSeries.map_X, map_add,
      ← MvPolynomial.coe_C, ← MvPolynomial.coe_X, MvPowerSeries.aeval_coe, MvPowerSeries.aeval_coe,
      MvPolynomial.aeval_C, MvPolynomial.aeval_X]
    rfl
  have hψ0 : ∀ g, PowerSeries.constantCoeff (ψ g) = PowerSeries.constantCoeff (φ g) := by
    intro g
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hψ, hcoef,
      finsum_eq_single _ (0 : Fin n →₀ ℕ)]
    · simp [hT0]
    · intro d hd
      obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
        by_contra h; push Not at h; exact hd (Finsupp.ext h)
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, Finsupp.prod, map_prod,
        Finset.prod_eq_zero (i := i) (Finsupp.mem_support_iff.2 hi), mul_zero]
      rw [map_pow, hδ, zero_pow hi]
  have heq : χ = ψ := Desingularization.LogResolution.AlgClosedValuedFields.TaylorExpansion.algHom_ext_of_isPBasis (p := p) τ hτ χ ψ (fun g => (hχ0 g).trans (hψ0 g).symm)
    (fun i => by rw [hχτ, hψτ])
  rw [heq, hψ, hcoef]

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]
  {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P] {n : ℕ}

theorem norm_coeff_sub_mul_pow_le_of_isPBasis (τ : Fin n → K)
    (p : ℕ) [Fact p.Prime] [CharP k p] (hτ : IsPBasis τ)
    (T : K →ₐ[k] MvPowerSeries (Fin n) K) (hT0 : ∀ g, constantCoeff (T g) = g)
    (hT1 : ∀ i, T (τ i) = C (τ i) + X i)
    (φ χ : K →ₐ[k] PowerSeries P) (δ : Fin n → PowerSeries P)
    (hδ : ∀ i, PowerSeries.constantCoeff (δ i) = 0)
    (hχ0 : ∀ g, PowerSeries.constantCoeff (χ g) = PowerSeries.constantCoeff (φ g))
    (hχτ : ∀ i, χ (τ i) = φ (τ i) + δ i)
    (v : Valuation K ℝ≥0) {Λ : ℝ} (hΛ : 0 < Λ) (c c0 : ℝ≥0) (hcc : c ^ 2 * c0 ≤ 1)
    (hTb : ∀ g (I : Fin n →₀ ℕ), v (coeff I (T g)) * ∏ i, v (τ i) ^ I i ≤ c ^ (2 * I.degree) * v g)
    (hφb : ∀ h, IsGaussBoundedBy Λ (φ h) (v h)) (hδb : ∀ i, IsGaussBoundedBy Λ (δ i) (c0 * v (τ i))) (g : K) (m : ℕ) :
    ‖PowerSeries.coeff m (χ g) - PowerSeries.coeff m (φ g)‖ * Λ ^ m ≤ ((c ^ 2 * c0 * v g : ℝ≥0) : ℝ) := by
  classical
  set t : (Fin n →₀ ℕ) → P := fun d => PowerSeries.coeff m (φ (coeff d (T g)) * d.prod fun i e => δ i ^ e)
    with ht
  have hfin := finite_support_coeff_taylor_term (fun d => φ (coeff d (T g))) δ hδ m
  rw [coeff_eq_finsum_taylor_of_isPBasis τ p hτ T hT0 hT1 φ χ δ hδ hχ0 hχτ g m]
  set s := hfin.toFinset ∪ {0}
  have hsub : Function.support t ⊆ ↑s := by
    intro d hd; simp only [s, Finset.coe_union, Set.mem_union, Set.Finite.coe_toFinset]; exact Or.inl hd
  rw [finsum_eq_sum_of_support_subset t hsub]
  have ht0 : t 0 = PowerSeries.coeff m (φ g) := by
    simp [t, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hT0]
  rw [← ht0, ← Finset.sum_erase_eq_sub (by simp [s])]
  have hΛm : 0 < Λ ^ m := pow_pos hΛ m
  rw [← le_div_iff₀ hΛm]
  apply norm_sum_le_of_forall_norm_le _ _ (by positivity)
  intro d hd
  have hd0 : d ≠ 0 := Finset.ne_of_mem_erase hd
  rw [le_div_iff₀ hΛm]
  refine (isGaussBoundedBy_taylor_term v hΛ.le τ T φ δ c0 hφb hδb g d m).trans ?_
  have hdeg : d.degree ≠ 0 := by
    intro h0; exact hd0 ((Finsupp.degree_eq_zero_iff d).1 h0)
  norm_cast
  calc c0 ^ d.degree * (v (coeff d (T g)) * ∏ i, v (τ i) ^ d i)
      ≤ c0 ^ d.degree * (c ^ (2 * d.degree) * v g) := mul_le_mul_of_nonneg_left (hTb g d) (by positivity)
    _ = (c ^ 2 * c0) ^ d.degree * v g := by rw [mul_pow, pow_mul]; ring
    _ ≤ c ^ 2 * c0 * v g := mul_le_mul_of_nonneg_right (pow_le_of_le_one (by positivity) hcc hdeg) (by positivity)

theorem weightedCoeffTendstoZero_of_taylor_of_isPBasis (τ : Fin n → K)
    (p : ℕ) [Fact p.Prime] [CharP k p] (hτ : IsPBasis τ)
    (T : K →ₐ[k] MvPowerSeries (Fin n) K) (hT0 : ∀ g, constantCoeff (T g) = g)
    (hT1 : ∀ i, T (τ i) = C (τ i) + X i)
    (φ χ : K →ₐ[k] PowerSeries P) (δ : Fin n → PowerSeries P)
    (hδ : ∀ i, PowerSeries.constantCoeff (δ i) = 0)
    (hχ0 : ∀ g, PowerSeries.constantCoeff (χ g) = PowerSeries.constantCoeff (φ g))
    (hχτ : ∀ i, χ (τ i) = φ (τ i) + δ i)
    (v : Valuation K ℝ≥0) {Λ : ℝ} (hΛ : 0 < Λ) (c c0 : ℝ≥0) (hcc : c ^ 2 * c0 < 1)
    (hTb : ∀ g (I : Fin n →₀ ℕ), v (coeff I (T g)) * ∏ i, v (τ i) ^ I i ≤ c ^ (2 * I.degree) * v g)
    (hφb : ∀ h, IsGaussBoundedBy Λ (φ h) (v h)) (hδb : ∀ i, IsGaussBoundedBy Λ (δ i) (c0 * v (τ i)))
    (hφn : ∀ h, WeightedCoeffTendstoZero Λ (φ h)) (hδn : ∀ i, WeightedCoeffTendstoZero Λ (δ i)) (g : K) : WeightedCoeffTendstoZero Λ (χ g) := by
  classical
  intro ε hε
  set q : ℝ := ((c ^ 2 * c0 : ℝ≥0) : ℝ) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by rw [hq]; exact_mod_cast hcc
  obtain ⟨D0, hD0⟩ := exists_pow_lt_of_lt_one (div_pos hε (by positivity : (0:ℝ) < v g + 1)) hq1
  have hterm : ∀ d : Fin n →₀ ℕ, WeightedCoeffTendstoZero Λ (φ (coeff d (T g)) * d.prod fun i e => δ i ^ e) := by
    intro d
    rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    exact weightedCoeffTendstoZero_mul hΛ (by positivity) (Finset.prod_nonneg fun i _ => by positivity)
      (hφb (coeff d (T g)))
      (isGaussBoundedBy_prod hΛ.le Finset.univ (fun i => δ i ^ d i) (fun i => ((c0 : ℝ) * v (τ i)) ^ d i)
        (fun i => by positivity) (fun i => isGaussBoundedBy_pow hΛ.le (by positivity) (hδb i) _))
      (hφn _)
      (weightedCoeffTendstoZero_prod hΛ Finset.univ (fun i => δ i ^ d i) (fun i => ((c0 : ℝ) * v (τ i)) ^ d i)
        (fun i => by positivity) (fun i => isGaussBoundedBy_pow hΛ.le (by positivity) (hδb i) _)
        (fun i => weightedCoeffTendstoZero_pow hΛ (by positivity) (hδb i) (hδn i) _))
  choose Nd hNd using fun d => hterm d ε hε
  set E : Finset (Fin n →₀ ℕ) :=
    (Finset.range D0).biUnion (fun j => Finset.finsuppAntidiag Finset.univ j)
  refine ⟨E.sup Nd, fun m hm => ?_⟩
  have hfin := finite_support_coeff_taylor_term (fun d => φ (coeff d (T g))) δ hδ m
  rw [coeff_eq_finsum_taylor_of_isPBasis τ p hτ T hT0 hT1 φ χ δ hδ hχ0 hχτ g m,
    finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) (by simp)]
  have hΛm : 0 < Λ ^ m := pow_pos hΛ m
  rw [← le_div_iff₀ hΛm]
  apply norm_sum_le_of_forall_norm_le _ _ (div_nonneg hε.le hΛm.le)
  intro d _
  rw [le_div_iff₀ hΛm]
  by_cases hdD : d.degree < D0
  · have hdE : d ∈ E := by
      simp only [E, Finset.mem_biUnion, Finset.mem_range, Finset.mem_finsuppAntidiag]
      exact ⟨d.degree, hdD, by rw [Finsupp.degree_eq_sum], by simp⟩
    exact hNd d m ((Finset.le_sup hdE).trans hm)
  · push Not at hdD
    refine (isGaussBoundedBy_taylor_term v hΛ.le τ T φ δ c0 hφb hδb g d m).trans ?_
    have h1 : c0 ^ d.degree * (v (coeff d (T g)) * ∏ i, v (τ i) ^ d i) ≤
        (c ^ 2 * c0) ^ d.degree * v g := by
      calc c0 ^ d.degree * (v (coeff d (T g)) * ∏ i, v (τ i) ^ d i)
          ≤ c0 ^ d.degree * (c ^ (2 * d.degree) * v g) :=
            mul_le_mul_of_nonneg_left (hTb g d) (by positivity)
        _ = (c ^ 2 * c0) ^ d.degree * v g := by rw [mul_pow, pow_mul]; ring
    have h2 : ((c0 ^ d.degree * (v (coeff d (T g)) * ∏ i, v (τ i) ^ d i) : ℝ≥0) : ℝ) ≤
        q ^ d.degree * v g := by rw [hq]; exact_mod_cast h1
    refine h2.trans ?_
    calc q ^ d.degree * v g ≤ q ^ D0 * (v g + 1) :=
          mul_le_mul (pow_le_pow_of_le_one hq0 hq1.le hdD) (by linarith) (by positivity)
            (by positivity)
      _ ≤ ε := by
          have := (lt_div_iff₀ (by positivity : (0:ℝ) < v g + 1)).1 hD0
          linarith

end
end Desingularization.LogResolution.AlgClosedValuedFields.ConvergentArcs
