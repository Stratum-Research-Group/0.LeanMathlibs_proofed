import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.LaurentExpansion
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ChartExpansion
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ChartExpansion.LaurentExpansion

theorem LaurentExpansion.C_mem {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    (A : Subalgebra (valuationRing k w) Ω) {c : k} (h : w (algebraMap k Ω c) ≤ 1) : algebraMap k Ω c ∈ A :=
  A.algebraMap_mem (⟨c, h⟩ : valuationRing k w)

theorem rootCount_le {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    {w : Valuation Ω ℝ≥0} {p : ℕ} (hC : RootCondition Ω w p) : ExpansionComparison k Ω w p := by
  classical
  intro R S₀ Rp r e j₀ x0' x' u ζ ϖ φ _hr hpe he _hϖ0 hϖ hζ hu hφ hj₀ hRp hD hv hexp
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    simp at hζ
  obtain ⟨D, hDdef⟩ : ∃ D, D = S₀ ⊔ ZeroTypeCondition (k := k) w x0' x' ζ := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B, B = S₀ ⊔ PositiveTypeCondition (k := k) w x0' x' := ⟨_, rfl⟩
  obtain ⟨μ, hμdef⟩ : ∃ μ, μ = algebraMap k Ω ϖ := ⟨_, rfl⟩
  obtain ⟨M, hMdef⟩ : ∃ M, M = φ.coeff j₀ * u ^ j₀ := ⟨_, rfl⟩
  rw [← hDdef] at hD hexp
  have hDR := hD
  have hM : M ≠ 0 := hMdef ▸ mul_ne_zero hj₀ (pow_ne_zero _ hu)
  have hSD : S₀ ≤ D := hDdef ▸ le_sup_left
  have hTz : ZeroTypeCondition (k := k) w x0' x' ζ ≤ D := hDdef ▸ le_sup_right
  have hTp : PositiveTypeCondition (k := k) w x0' x' ≤ D := by
    refine le_trans (Algebra.adjoin_mono ?_) hTz
    exact fun a ha => Or.inr (Or.inr ha)
  have hBD : B ≤ D := hBdef ▸ sup_le hSD hTp
  have hμB : μ ∈ B := hμdef ▸ C_mem B hϖ.le
  have hμD : μ ∈ D := hBD hμB
  have hzD : ∀ n : ℤ, ζ ^ n ∈ D := by
    intro n
    have h1 : ζ ∈ D := hTz (Algebra.subset_adjoin (Or.inl rfl))
    have h2 : ζ⁻¹ ∈ D := hTz (Algebra.subset_adjoin (Or.inr (Or.inl rfl)))
    obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
    · rw [zpow_natCast]
      exact pow_mem h1 _
    · rw [zpow_neg, zpow_natCast, ← inv_pow]
      exact pow_mem h2 _
  have hμ1 : w μ < 1 := hμdef ▸ hϖ
  have hwD : ∀ g ∈ D, w g ≤ 1 := fun g hg => hRp g (hDR hg)
  have hpos : 0 < w (φ.eval u / M) :=
    pos_iff_ne_zero.2 ((w.ne_zero_iff).2 (div_ne_zero hφ hM))
  obtain ⟨N₀, hN₀⟩ := NNReal.exists_pow_lt_of_lt_one hpos hμ1
  obtain ⟨N, hNdef⟩ : ∃ N, N = N₀ + 1 := ⟨_, rfl⟩
  have hN : w μ ^ N < w (φ.eval u / M) :=
    lt_of_le_of_lt (hNdef ▸ pow_le_pow_of_le_one zero_le hμ1.le (Nat.le_succ N₀)) hN₀
  have hterm : ∀ j, φ.coeff j ≠ 0 → ∃ f, f ∈ S₀ ∧ ∃ β : ℤ, ∃ P, P ∈ D ∧ ∃ s, s ∈ Rp ∧
      φ.coeff j * u ^ j / M = f * ζ ^ β + μ * P + μ ^ N * s ∧
        (f = 0 ∨ (j : ℤ) - j₀ = e * β) := by
    intro j hj
    obtain ⟨v, hvR, γ, α, β, -, -, hc, hcase⟩ := hv j hj
    rw [← hMdef] at hc
    have hcase' : (∃ g ∈ D, algebraMap k Ω γ * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x' α = μ * g) ∨
        (α = 0 ∧ algebraMap k Ω γ ∈ S₀ ∧ (j : ℤ) - j₀ = e * β) := by
      rcases hcase with ⟨g, hg, hgm⟩ | ⟨hα, hγ, hj'⟩
      · exact Or.inl ⟨g, hTp hg, hμdef ▸ hgm⟩
      · exact Or.inr ⟨hα, C_mem S₀ hγ.le, hj'⟩
    obtain ⟨f₀, hf₀, P, hP, s, hs, hvv⟩ := hexp v hvR N
    exact laurent_term_mem hSD hDR (hzD β) hμD hc hcase' ⟨f₀, hf₀, P, hP, s, hs, hμdef ▸ hvv⟩
  choose! f hf β P hP s hs hc hd using hterm
  have hsupp : ∀ j ∈ φ.support, φ.coeff j ≠ 0 := fun j hj => mem_support_iff.1 hj
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ, Φ = ∑ j ∈ φ.support, P j := ⟨_, rfl⟩
  obtain ⟨s₀, hs₀def⟩ : ∃ s₀, s₀ = ∑ j ∈ φ.support, s j := ⟨_, rfl⟩
  have hΦ : Φ ∈ D := hΦdef ▸ sum_mem fun j hj => hP j (hsupp j hj)
  have hs₀ : s₀ ∈ Rp := hs₀def ▸ sum_mem fun j hj => hs j (hsupp j hj)
  have hsum : φ.eval u / M = ∑ j ∈ φ.support, f j * ζ ^ β j + μ * Φ + μ ^ N * s₀ := by
    rw [eval_eq_sum, Polynomial.sum, Finset.sum_div, hΦdef, hs₀def, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j hj => hc j (hsupp j hj)
  obtain ⟨L₀, Q₀, hQ₀⟩ : Φ ∈ laurentExpansion B ζ := hBdef ▸ laurent_expansion S₀ x0' x' hζ0 (hDdef ▸ hΦ)
  obtain ⟨A, hAdef⟩ : ∃ A, A = ∑ j ∈ φ.support, (β j).natAbs := ⟨_, rfl⟩
  obtain ⟨L, hLdef⟩ : ∃ L, L = L₀ + A := ⟨_, rfl⟩
  have hn : ∀ j ∈ φ.support, (((L : ℤ) + β j).toNat : ℤ) = L + β j := by
    intro j hj
    have h1 : (β j).natAbs ≤ A :=
      hAdef ▸ Finset.single_le_sum (f := fun j => (β j).natAbs) (fun _ _ => Nat.zero_le _) hj
    omega
  have hzn : ∀ j ∈ φ.support, ζ ^ ((L : ℤ) + β j).toNat = ζ ^ β j * ζ ^ L := by
    intro j hj
    rw [← zpow_natCast ζ, hn j hj, zpow_add₀ hζ0, zpow_natCast, mul_comm]
  obtain ⟨Gc, hGcdef⟩ : ∃ Gc, Gc = (X ^ A * Q₀).map (algebraMap B Ω) := ⟨_, rfl⟩
  have hGc : ∀ i, Gc.coeff i ∈ B := fun i => by
    rw [hGcdef, coeff_map]
    exact Subtype.prop _
  obtain ⟨G, hGdef⟩ : ∃ G, G = C μ * Gc := ⟨_, rfl⟩
  have hG : SmoothLocus w G := fun i => by
    rw [hGdef, coeff_C_mul, map_mul]
    calc w μ * w (Gc.coeff i) ≤ w μ * 1 := by gcongr; exact hwD _ (hBD (hGc i))
      _ < 1 := by rwa [mul_one]
  obtain ⟨ψ, hψdef⟩ : ∃ ψ, ψ = ∑ j ∈ φ.support, C (f j) * X ^ ((L : ℤ) + β j).toNat + G := ⟨_, rfl⟩
  have hcoef : ∀ n, ψ.coeff n ∈ B := fun n => by
    rw [hψdef, coeff_add, finsetSum_coeff, hGdef, coeff_C_mul]
    refine add_mem (sum_mem fun j hj => ?_) (mul_mem hμB (hGc n))
    rw [coeff_C_mul_X_pow]
    split_ifs
    · rw [hBdef]
      exact (le_sup_left : S₀ ≤ S₀ ⊔ PositiveTypeCondition (k := k) w x0' x') (hf j (hsupp j hj))
    · exact B.zero_mem
  have hcl : ∀ j ∈ φ.support, w (φ.coeff j * u ^ j / M - f j * ζ ^ β j) < 1 := by
    intro j hj
    have h1 : φ.coeff j * u ^ j / M - f j * ζ ^ β j = μ * P j + μ ^ N * s j := by
      rw [hc j (hsupp j hj)]
      ring
    rw [h1]
    refine w.map_add_lt ?_ ?_
    · rw [map_mul]
      calc w μ * w (P j) ≤ w μ * 1 := by gcongr; exact hwD _ (hP j (hsupp j hj))
        _ < 1 := by rwa [mul_one]
    · have hN1 : w μ ^ N < 1 := hNdef ▸ pow_lt_one₀ zero_le hμ1 (Nat.succ_ne_zero N₀)
      rw [map_mul, map_pow]
      calc w μ ^ N * w (s j) ≤ w μ ^ N * 1 := by gcongr; exact hRp _ (hs j (hsupp j hj))
        _ < 1 := by rwa [mul_one]
  have hc1 : ∀ j, w (φ.coeff j * u ^ j / M) ≤ 1 := by
    intro j
    by_cases hj : φ.coeff j = 0
    · simp [hj]
    · have h1 : φ.coeff j * u ^ j / M = (φ.coeff j * u ^ j / M - f j * ζ ^ β j) + f j * ζ ^ β j := by
        ring
      rw [h1]
      refine (w.map_add _ _).trans (max_le (hcl j (mem_support_iff.2 hj)).le ?_)
      rw [map_mul]
      exact mul_le_one' (hwD _ (hSD (hf j hj))) (hwD _ (hzD _))
  have hD' := Desingularization.SemistableReduction.RegularModels.ChartExpansion.LaurentExpansion.derivative (w := w) (M := M) (u := u) (j₀ := j₀) (L := L) φ G f β
    (fun j => ((L : ℤ) + β j).toNat) he hζ hζ0 hG hn hcl
    (fun j hj => hd j (hsupp j hj))
  rw [← hψdef] at hD'
  obtain ⟨hψ0, hcnt⟩ := count_succ hC φ ψ hpe he hζ hu hM hc1
    (by rw [← hMdef, div_self hM, map_one]) (fun n => hwD _ (hBD (hcoef n))) hD'
  have hev : ψ.eval ζ = (∑ j ∈ φ.support, f j * ζ ^ β j) * ζ ^ L + μ * Φ * ζ ^ L := by
    have h1 : Gc.eval ζ = ζ ^ A * (Φ * ζ ^ L₀) := by
      rw [hGcdef, eval_map_algebraMap, map_mul, map_pow, aeval_X, hQ₀]
    have h2 : ∑ j ∈ φ.support, f j * ζ ^ ((L : ℤ) + β j).toNat =
        (∑ j ∈ φ.support, f j * ζ ^ β j) * ζ ^ L := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hzn j hj]
      ring
    rw [hψdef, eval_add, eval_finsetSum, hGdef, eval_mul, eval_C, h1, hLdef, pow_add]
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    rw [← hLdef, h2, hLdef, pow_add]
    ring
  have heq : φ.eval u * ζ ^ L / M = ψ.eval ζ + μ ^ N * (s₀ * ζ ^ L) := by
    rw [hev, mul_div_right_comm, hsum]
    ring
  have hwz : w (ζ ^ L) = 1 := by rw [map_pow, hζ, one_pow]
  have hsm : w (μ ^ N * (s₀ * ζ ^ L)) ≤ w μ ^ N := by
    rw [map_mul, map_mul, map_pow, hwz, mul_one]
    calc w μ ^ N * w s₀ ≤ w μ ^ N * 1 := by gcongr; exact hRp _ hs₀
      _ = _ := mul_one _
  have hy : w (φ.eval u * ζ ^ L / M) = w (φ.eval u / M) := by
    rw [mul_div_right_comm, map_mul, hwz, mul_one]
  have hlt : w μ ^ N < w (ψ.eval ζ) := by
    have h1 : ψ.eval ζ = φ.eval u * ζ ^ L / M - μ ^ N * (s₀ * ζ ^ L) := by
      rw [heq]
      ring
    rw [h1, Valuation.map_sub_eq_of_lt_left w (lt_of_le_of_lt hsm (hy ▸ hN)), hy]
    exact hN
  refine ⟨ψ, L, N, hψ0, fun n => hBdef ▸ hcoef n, hcnt, ?_, s₀ * ζ ^ L, ?_, ?_⟩
  · rw [← hμdef]
    exact hlt
  · exact mul_mem hs₀ (hDR (by simpa using hzD (L : ℤ)))
  · rw [← hμdef, ← hMdef]
    exact heq

end Desingularization.SemistableReduction.RegularModels.ChartExpansion
