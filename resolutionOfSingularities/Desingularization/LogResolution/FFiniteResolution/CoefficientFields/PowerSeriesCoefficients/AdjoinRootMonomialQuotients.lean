import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.AdicLimitsInMaximalIdealPowers
open scoped NNReal

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ValuationMonomialQuotient

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem prod_zpow_div_pow_eq_zpow_of_valuation_eq {r m : ℕ} (xn : Fin r → Ω) (ζ : Ω) (hVI : Desingularization.MultiplicativelyIndependentValues w xn) (hζ : w ζ = 1)
    (bd : Fin m → Ω) (hbd : ∀ i, ∃ (A : Fin r → ℕ) (B : ℤ), bd i = (∏ k, xn k ^ A k) * ζ ^ B)
    (U0 : Ω) (hU0 : ∃ (A : Fin r → ℕ) (B : ℤ), U0 = (∏ k, xn k ^ A k) * ζ ^ B)
    (α : Fin m → ℤ) (q : ℕ) (hw : w (∏ i, bd i ^ α i) = w (U0 ^ q)) :
    ∃ N : ℤ, (∏ i, bd i ^ α i) / U0 ^ q = ζ ^ N := by
  have hζ0 : ζ ≠ 0 := fun h => by rw [h, map_zero] at hζ; exact zero_ne_one hζ
  let f : Option (Fin r) → Ωˣ := fun o => o.elim (Units.mk0 ζ hζ0) (fun k => Units.mk0 (xn k) (hVI.1 k))
  have key : ∀ y : Ω, ∀ hy : y ≠ 0, (∃ (A : Fin r → ℕ) (B : ℤ), y = (∏ k, xn k ^ A k) * ζ ^ B) →
      Units.mk0 y hy ∈ Subgroup.closure (Set.range f) := by
    rintro y hy ⟨A, B, hyAB⟩
    have e : Units.mk0 y hy = (∏ k, f (some k) ^ A k) * f none ^ B := by
      ext; simp [f, hyAB]
    rw [e]
    exact Subgroup.mul_mem _ (Subgroup.prod_mem _ fun k _ => Subgroup.pow_mem _
        (Subgroup.subset_closure (Set.mem_range_self (f := f) (some k))) _)
      (Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_range_self (f := f) none)) _)
  have hne : ∀ y : Ω, (∃ (A : Fin r → ℕ) (B : ℤ), y = (∏ k, xn k ^ A k) * ζ ^ B) → y ≠ 0 := by
    rintro y ⟨A, B, rfl⟩
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (hVI.1 k)) (zpow_ne_zero _ hζ0)
  have hbd0 : ∀ i, bd i ≠ 0 := fun i => hne _ (hbd i)
  have hU00 : U0 ≠ 0 := hne _ hU0
  have hT0 : (∏ i, bd i ^ α i) / U0 ^ q ≠ 0 :=
    div_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hbd0 i)) (pow_ne_zero _ hU00)
  have eT : Units.mk0 _ hT0 = (∏ i, Units.mk0 (bd i) (hbd0 i) ^ α i) / Units.mk0 U0 hU00 ^ q := by
    ext; simp
  have hmem : Units.mk0 _ hT0 ∈ Subgroup.closure (Set.range f) := by
    rw [eT]
    exact Subgroup.div_mem _ (Subgroup.prod_mem _ fun i _ => Subgroup.zpow_mem _ (key _ _ (hbd i)) _)
      (Subgroup.pow_mem _ (key _ _ hU0) _)
  obtain ⟨n, hn⟩ := (Subgroup.mem_closure_range_iff_of_fintype).1 hmem
  have hv := congrArg (fun z : Ωˣ => (z : Ω)) hn
  simp only [Fintype.prod_option, Units.val_mul, Units.coe_prod, Units.val_zpow_eq_zpow_val, f, Option.elim,
    Units.val_mk0] at hv
  have hT1 : w ((∏ i, bd i ^ α i) / U0 ^ q) = 1 := by
    rw [map_div₀, hw]; exact div_self ((w.pos_iff).2 (pow_ne_zero _ hU00)).ne'
  have hz : (fun k => n (some k)) = 0 := by
    apply hVI.2
    have := hT1
    rw [hv, map_mul, map_zpow₀, hζ, one_zpow, one_mul, map_prod] at this
    simpa only [map_zpow₀] using this
  refine ⟨n none, ?_⟩
  rw [hv]
  have : ∀ k, n (some k) = 0 := fun k => congrFun hz k
  simp [this]

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ValuationMonomialQuotient

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MaxIdealPowLimits Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership in
theorem ramifiedBracketMemCompletion : RamifiedBracketMemCompletion.{u} p := by
  intro Ω _ _ _ w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hF σn σnn rcn h3
  have hSp : (rcn.Sp.ambientSubring : Set Ω) ⊆ adicCompletion w σnn.centerSubring := h3.2.2.1
  have h5 : w (σn.U ^ p ^ rcn.j - rcn.a) < infDist w σn.U σn.l ^ p ^ rcn.j := h3.2.2.2.2.1
  have hmono : IsMonomialInChart p w rcn.Sp (rcn.a - rcn.c ^ p ^ rcn.j) := h3.2.2.2.2.2.1
  have hdc : w (σn.U - rcn.c) = infDist w σn.U σn.l := h3.2.2.2.2.2.2.2.2.2.2.1
  have hne : ∀ g ∈ σn.l, w (σn.U - rcn.c) ≠ w g := h3.2.2.2.2.2.2.2.2.2.2.2.1
  have hζ1 : w rcn.ζ = 1 := h3.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hVI : Desingularization.MultiplicativelyIndependentValues w rcn.xn := h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hbd : ∀ i, ∃ (A : Fin (Desingularization.rationalRank (Desingularization.restrict w σn.l)) → ℕ) (B : ℤ),
      rcn.Sp.boundary p w i = (∏ k, rcn.xn k ^ A k) * rcn.ζ ^ B := h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hU0e : ∃ (A : Fin (Desingularization.rationalRank (Desingularization.restrict w σn.l)) → ℕ) (B : ℤ), (∀ k, 1 ≤ A k) ∧
      σn.U - rcn.c = (∏ k, rcn.xn k ^ A k) * rcn.ζ ^ B := h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hU1 : w σnn.U ≤ 1 := σnn.hU.le
  have hζA : rcn.ζ ∈ CenterLocalization.adjoinSubalgebra p w σnn.ch σnn.U := by
    obtain ⟨S1, hS1⟩ := h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hUA : σnn.U ∈ CenterLocalization.adjoinSubalgebra p w σnn.ch σnn.U :=
      (le_sup_right : Algebra.adjoin σnn.κ {σnn.U} ≤ CenterLocalization.adjoinSubalgebra p w σnn.ch σnn.U)
        (Algebra.subset_adjoin rfl)
    have hSA : ∀ x ∈ σnn.ch.ambientSubring, x ∈ CenterLocalization.adjoinSubalgebra p w σnn.ch σnn.U := fun x hx =>
      (le_sup_left : σnn.ch.S.map σnn.l.val ≤ CenterLocalization.adjoinSubalgebra p w σnn.ch σnn.U) hx
    cases hfo : rcn.fold
    · have hfo' := hS1.2.2.2.2.1 hfo
      have hc2 : rcn.c2 ∈ σnn.ch.ambientSubring := hfo'.2.1
      have hU' : σnn.U = rcn.ζ - rcn.c2 := hfo'.2.2.2.2.2.2.2.2.2.2
      have e : rcn.ζ = σnn.U + rcn.c2 := by rw [hU']; ring
      rw [e]; exact add_mem hUA (hSA _ hc2)
    · obtain ⟨S1p, hS1p⟩ := hS1.2.2.2.2.2 hfo
      exact hSA _ hS1p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hwR : ∀ x : σnn.centerSubring, w (x : Ω) ≤ 1 := fun x => CenterLocalization.valuation_le_one_of_mem_centerLocalization σnn.ch hU1 x
  have hζH : rcn.ζ ∈ completionSubring w σnn.centerSubring hwR :=
    mem_adicCompletion_of_mem w _ ((CenterLocalization.mem_centerLocalization_iff σnn.ch hU1 _).2
      ⟨_, hζA, 1, one_mem _, map_one w, (div_one _).symm⟩)
  have hζiH : rcn.ζ⁻¹ ∈ completionSubring w σnn.centerSubring hwR :=
    mem_adicCompletion_of_mem w _ ((CenterLocalization.mem_centerLocalization_iff σnn.ch hU1 _).2
      ⟨1, one_mem _, _, hζA, hζ1, (one_div _).symm⟩)
  have hzp : ∀ N : ℤ, rcn.ζ ^ N ∈ completionSubring w σnn.centerSubring hwR := by
    intro N
    cases N with
    | ofNat k => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact (completionSubring w σnn.centerSubring hwR).pow_mem hζH k
    | negSucc k => rw [zpow_negSucc, ← inv_pow]; exact (completionSubring w σnn.centerSubring hwR).pow_mem hζiH _
  obtain ⟨gl, hgl, e, α, he⟩ := hmono
  have ha0 : rcn.a - rcn.c ^ p ^ rcn.j = (((e : rcn.Sp.S) : σn.l) : Ω) * ∏ i, rcn.Sp.boundary p w i ^ α i := by
    rw [← hgl, he]; push_cast; rfl
  have heR : (((e : rcn.Sp.S) : σn.l) : Ω) ∈ rcn.Sp.ambientSubring :=
    Subalgebra.mem_map.2 ⟨_, (e : rcn.Sp.S).2, rfl⟩
  have heiR : ((((e⁻¹ : rcn.Sp.Sˣ) : rcn.Sp.S) : σn.l) : Ω) ∈ rcn.Sp.ambientSubring :=
    Subalgebra.mem_map.2 ⟨_, ((e⁻¹ : rcn.Sp.Sˣ) : rcn.Sp.S).2, rfl⟩
  have hee : (((e : rcn.Sp.S) : σn.l) : Ω) * ((((e⁻¹ : rcn.Sp.Sˣ) : rcn.Sp.S) : σn.l) : Ω) = 1 := by
    have := congrArg (fun z : rcn.Sp.S => ((z : σn.l) : Ω)) e.mul_inv
    push_cast at this; exact this
  have hwe : w (((e : rcn.Sp.S) : σn.l) : Ω) = 1 := by
    have h1 := valuation_le_one_of_mem_ambientSubring w rcn.Sp heR
    have h2 := valuation_le_one_of_mem_ambientSubring w rcn.Sp heiR
    have h3' : w (((e : rcn.Sp.S) : σn.l) : Ω) * w ((((e⁻¹ : rcn.Sp.Sˣ) : rcn.Sp.S) : σn.l) : Ω) = 1 := by
      rw [← map_mul, hee, map_one]
    refine le_antisymm h1 ?_
    calc (1 : ℝ≥0) = w (((e : rcn.Sp.S) : σn.l) : Ω) * w ((((e⁻¹ : rcn.Sp.Sˣ) : rcn.Sp.S) : σn.l) : Ω) :=
          h3'.symm
      _ ≤ w (((e : rcn.Sp.S) : σn.l) : Ω) * 1 := by gcongr
      _ = _ := mul_one _
  have hU0 : σn.U - rcn.c ≠ 0 := by
    intro h0; exact hne 0 σn.l.zero_mem (by rw [h0])
  have hq : (σn.U - rcn.c) ^ p ^ rcn.j = σn.U ^ p ^ rcn.j - rcn.c ^ p ^ rcn.j := sub_pow_char_pow _ _ _
  have hwa : w (rcn.a - rcn.c ^ p ^ rcn.j) = w ((σn.U - rcn.c) ^ p ^ rcn.j) := by
    apply Valuation.map_eq_of_sub_lt
    have e1 : rcn.a - rcn.c ^ p ^ rcn.j - (σn.U - rcn.c) ^ p ^ rcn.j = -(σn.U ^ p ^ rcn.j - rcn.a) := by
      rw [hq]; ring
    rw [e1, Valuation.map_neg, map_pow, hdc]; exact h5
  have hwprod : w (∏ i, rcn.Sp.boundary p w i ^ α i) = w ((σn.U - rcn.c) ^ p ^ rcn.j) := by
    rw [← hwa, ha0, map_mul, hwe, one_mul]
  obtain ⟨N, hN⟩ := ValuationMonomialQuotient.prod_zpow_div_pow_eq_zpow_of_valuation_eq w rcn.xn rcn.ζ hVI hζ1 (rcn.Sp.boundary p w) hbd (σn.U - rcn.c)
    (let ⟨A, B, _, h⟩ := hU0e; ⟨A, B, h⟩) α (p ^ rcn.j) hwprod
  have key : 1 - (rcn.a - rcn.c ^ p ^ rcn.j) / (σn.U - rcn.c) ^ p ^ rcn.j ∈ completionSubring w σnn.centerSubring hwR := by
    rw [ha0, mul_div_assoc, hN]
    exact (completionSubring w σnn.centerSubring hwR).sub_mem (completionSubring w σnn.centerSubring hwR).one_mem
      ((completionSubring w σnn.centerSubring hwR).mul_mem (hSp heR) (hzp N))
  exact key

theorem powSubDivMemOfAdjoinRamified : PowSubDivMemOfAdjoinRamified.{u} p :=
  powSubDivMemOfAdjoinRamified_of_bracket_of_maximalIdeal p (ramifiedBracketMemCompletion p) (maximalIdealCompletionLeBoundaryProd_of_generatedByCoords p (maximalIdealGeneratedByCoords p))

theorem powSubDivMemOfAdjoinExchange : PowSubDivMemOfAdjoinExchange.{u} p := powSubDivMemOfAdjoinExchange_unconditional p

theorem existsAdjoinRootRecordMonomial : ExistsAdjoinRootRecordMonomial.{u} p := existsAdjoinRootRecordMonomial_of_powSubDivMem p (powSubDivMemOfAdjoinRamified p) (powSubDivMemOfAdjoinExchange p)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
