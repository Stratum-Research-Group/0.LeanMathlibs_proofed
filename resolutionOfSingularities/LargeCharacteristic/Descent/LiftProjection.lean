import LargeCharacteristic.Foundations.Cohen
import LargeCharacteristic.Foundations.Substitution
import LargeCharacteristic.Foundations.Dimension
import LargeCharacteristic.ClassDD
import LargeCharacteristic.LocalInvariant.Completion
import LargeCharacteristic.LocalInvariant.Defs
import LargeCharacteristic.GenericRank
import LargeCharacteristic.Foundations.FiniteAlgebraRoots
import LargeCharacteristic.Foundations.ValuationExtension
import LargeCharacteristic.Invariant.Admissible

noncomputable section

namespace LargeCharacteristic

namespace Descent

open IsLocalRing

universe u

section Helpers

theorem liftProjection_one_le_of_eq {Ω : Type*} [Field Ω] (ν : RealValuation Ω) {μ : ℕ}
    (θ : Ω) (a : ℕ → Ω) (ha : ∀ l, 1 ≤ l → l ≤ μ → ((l : ℝ) : WithTop ℝ) ≤ ν (a l))
    (hθ : θ ^ μ + ∑ l ∈ Finset.Icc 1 μ, a l * θ ^ (μ - l) = 0) : (1 : WithTop ℝ) ≤ ν θ := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨γ, hγ⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
  have hγ1 : γ < 1 := by
    rw [← hγ] at hlt
    exact_mod_cast hlt
  have hsum : ∑ l ∈ Finset.Icc 1 μ, a l * θ ^ (μ - l) = -θ ^ μ := eq_neg_of_add_eq_zero_right hθ
  have hval : ν (θ ^ μ) = ((μ * γ : ℝ) : WithTop ℝ) := by
    rw [AddValuation.map_pow, ← hγ, ← WithTop.coe_nsmul, nsmul_eq_mul]
  have key : ((μ * γ : ℝ) : WithTop ℝ) < ν (∑ l ∈ Finset.Icc 1 μ, a l * θ ^ (μ - l)) := by
    refine AddValuation.map_lt_sum _ WithTop.coe_ne_top fun l hl => ?_
    obtain ⟨hl1, hlμ⟩ := Finset.mem_Icc.mp hl
    have h1 := ha l hl1 hlμ
    rw [AddValuation.map_mul, AddValuation.map_pow, ← hγ]
    cases hv : ν (a l) with
    | top => rw [WithTop.top_add]; exact WithTop.coe_lt_top _
    | coe r =>
      rw [hv] at h1
      have hr : (l : ℝ) ≤ r := by exact_mod_cast h1
      rw [← WithTop.coe_nsmul, ← WithTop.coe_add, WithTop.coe_lt_coe, nsmul_eq_mul,
        Nat.cast_sub hlμ]
      have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl1
      nlinarith
  rw [hsum, AddValuation.map_neg, hval] at key
  exact lt_irrefl _ key

theorem liftProjection_linearPart_eq_zero {σ k : Type*} [Fintype σ] [Field k]
    {g : MvPowerSeries σ k} (hg : g ∈ seriesMaximalIdeal σ k ^ 2) : linearPart g = 0 := by
  have ho := (le_seriesOrder_iff_mem_pow g 2).2 hg
  funext s
  exact MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (by simp) ho)

theorem liftProjection_linearPart_mul {σ k : Type*} [Fintype σ] [Field k]
    (h g : MvPowerSeries σ k) (hg : MvPowerSeries.constantCoeff g = 0) :
    linearPart (h * g) = MvPowerSeries.constantCoeff h • linearPart g := by
  have hh : h - MvPowerSeries.C (MvPowerSeries.constantCoeff h) ∈ seriesMaximalIdeal σ k :=
    mem_seriesMaximalIdeal.2 (by simp)
  have hsq : (h - MvPowerSeries.C (MvPowerSeries.constantCoeff h)) * g ∈
      seriesMaximalIdeal σ k ^ 2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul hh (mem_seriesMaximalIdeal.2 hg)
  have e : h * g = MvPowerSeries.C (MvPowerSeries.constantCoeff h) * g +
      (h - MvPowerSeries.C (MvPowerSeries.constantCoeff h)) * g := by ring
  have hz := liftProjection_linearPart_eq_zero hsq
  funext s
  have hzs := congrFun hz s
  simp only [linearPart, Pi.zero_apply] at hzs
  simp only [linearPart, Pi.smul_apply, smul_eq_mul]
  rw [e, map_add, hzs, add_zero, MvPowerSeries.coeff_C_mul]

end Helpers

section Projection

variable {D : Type*} [CommRing D] [IsLocalRing D]

theorem liftProjection_surjective_eval [IsNoetherianRing D] (ι : ResidueField D →+* D)
    (hι : ∀ c, residue D (ι c) = c) {n m : ℕ} (t : Fin n → D) (x : Fin m → D)
    (hspan : Ideal.span (Set.range x ∪ Set.range t) = maximalIdeal D)
    (hrad : maximalIdeal D ≤ (Ideal.span (Set.range t)).radical)
    (Φ : MvPowerSeries (Fin n) (ResidueField D) →+* D) (hΦC : Φ.comp MvPowerSeries.C = ι)
    (hΦX : ∀ s, Φ (MvPowerSeries.X s) = t s) (hfin : Φ.Finite) :
    Function.Surjective (MvPolynomial.eval₂Hom Φ x) := by
  classical
  let _ : Algebra (MvPowerSeries (Fin n) (ResidueField D)) D := Φ.toAlgebra
  have : Module.Finite (MvPowerSeries (Fin n) (ResidueField D)) D := hfin
  set A := Algebra.adjoin (MvPowerSeries (Fin n) (ResidueField D)) (Set.range x) with hA
  set M := maximalIdeal D with hM
  have hιA : ∀ c, ι c ∈ A := fun c => by
    rw [← hΦC]
    exact Subalgebra.algebraMap_mem A (MvPowerSeries.C c)
  have htA : ∀ s, t s ∈ A := fun s => by
    rw [← hΦX]
    exact Subalgebra.algebraMap_mem A (MvPowerSeries.X s)
  have hxA : ∀ i, x i ∈ A := fun i => Algebra.subset_adjoin ⟨i, rfl⟩
  have hres : ∀ r : D, r - ι (residue D r) ∈ M := fun r => by
    rw [hM, ← Ideal.Quotient.eq_zero_iff_mem, map_sub]
    exact sub_eq_zero.2 (hι (residue D r)).symm

  have G1 : ∀ a ∈ M, ∃ b ∈ A, b ∈ M ∧ a - b ∈ M ^ 2 := by
    intro a ha
    replace ha : a ∈ Ideal.span (Set.range x ∪ Set.range t) := by rw [hspan]; exact ha
    induction ha using Submodule.span_induction with
    | mem s hs =>
      refine ⟨s, ?_, ?_, by simp⟩
      · rcases hs with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · exact hxA i
        · exact htA i
      · rw [← hspan]
        exact Ideal.subset_span hs
    | zero => exact ⟨0, A.zero_mem, M.zero_mem, by simp⟩
    | add a₁ a₂ _ _ h₁ h₂ =>
      obtain ⟨b₁, hb₁A, hb₁M, hε₁⟩ := h₁
      obtain ⟨b₂, hb₂A, hb₂M, hε₂⟩ := h₂
      refine ⟨b₁ + b₂, A.add_mem hb₁A hb₂A, M.add_mem hb₁M hb₂M, ?_⟩
      have : a₁ + a₂ - (b₁ + b₂) = (a₁ - b₁) + (a₂ - b₂) := by ring
      rw [this]
      exact Ideal.add_mem _ hε₁ hε₂
    | smul r a ha h =>
      obtain ⟨b, hbA, hbM, hε⟩ := h
      have haM : a ∈ M := by
        rw [← hspan]
        exact ha
      refine ⟨ι (residue D r) * b, A.mul_mem (hιA _) hbA, M.mul_mem_left _ hbM, ?_⟩
      have e : r • a - ι (residue D r) * b =
          ι (residue D r) * (a - b) + (r - ι (residue D r)) * a := by
        rw [smul_eq_mul]
        ring
      rw [e, pow_two]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (by rwa [← pow_two]))
        (Ideal.mul_mem_mul (hres r) haM)

  have G : ∀ j : ℕ, ∀ z ∈ M ^ j, ∃ b ∈ A, b ∈ M ^ j ∧ z - b ∈ M ^ (j + 1) := by
    intro j
    induction j with
    | zero =>
      intro z _
      refine ⟨ι (residue D z), hιA _, by simp, ?_⟩
      rw [zero_add, pow_one]
      exact hres z
    | succ j ih =>
      intro z hz
      rw [pow_succ] at hz
      refine Submodule.mul_induction_on hz ?_ ?_
      · intro z₁ hz₁ a ha
        obtain ⟨b₁, hb₁A, hb₁M, hε₁⟩ := ih z₁ hz₁
        obtain ⟨b₂, hb₂A, hb₂M, hε₂⟩ := G1 a ha
        refine ⟨b₁ * b₂, A.mul_mem hb₁A hb₂A, ?_, ?_⟩
        · rw [pow_succ]
          exact Ideal.mul_mem_mul hb₁M hb₂M
        · have e : z₁ * a - b₁ * b₂ = b₁ * (a - b₂) + (z₁ - b₁) * a := by ring
          rw [e]
          refine Ideal.add_mem _ ?_ ?_
          · have h := Ideal.mul_mem_mul hb₁M hε₂
            rwa [← pow_add] at h
          · have h := Ideal.mul_mem_mul hε₁ ha
            rwa [← pow_succ] at h
      · intro z₁ z₂ h₁ h₂
        obtain ⟨b₁, hb₁A, hb₁M, hε₁⟩ := h₁
        obtain ⟨b₂, hb₂A, hb₂M, hε₂⟩ := h₂
        refine ⟨b₁ + b₂, A.add_mem hb₁A hb₂A, Ideal.add_mem _ hb₁M hb₂M, ?_⟩
        have : z₁ + z₂ - (b₁ + b₂) = (z₁ - b₁) + (z₂ - b₂) := by ring
        rw [this]
        exact Ideal.add_mem _ hε₁ hε₂
  have H : ∀ j : ℕ, ∀ d : D, ∃ b ∈ A, d - b ∈ M ^ j := by
    intro j
    induction j with
    | zero => exact fun d => ⟨0, A.zero_mem, by simp⟩
    | succ j ih =>
      intro d
      obtain ⟨b, hbA, hε⟩ := ih d
      obtain ⟨b', hb'A, -, hε'⟩ := G j _ hε
      refine ⟨b + b', A.add_mem hbA hb'A, ?_⟩
      have : d - (b + b') = d - b - b' := by ring
      rwa [this]
  obtain ⟨K, hK⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian M)
  have hVmap : (maximalIdeal (MvPowerSeries (Fin n) (ResidueField D))).map
      (algebraMap (MvPowerSeries (Fin n) (ResidueField D)) D) = Ideal.span (Set.range t) := by
    rw [mvPowerSeries_maximalIdeal_eq, Ideal.map_span, ← Set.range_comp]
    congr 2
    funext s
    exact hΦX s
  have htop : Subalgebra.toSubmodule A = ⊤ := by
    refine top_le_iff.1 (Submodule.le_of_le_smul_of_le_jacobson_bot (Module.Finite.fg_top)
      (maximalIdeal_le_jacobson ⊥) ?_)
    intro d _
    obtain ⟨b, hbA, hε⟩ := H K d
    rw [Ideal.smul_top_eq_map, hVmap]
    exact Submodule.mem_sup.2 ⟨b, hbA, d - b, hK hε, by ring⟩
  intro d
  have hd : d ∈ A := by
    have : d ∈ Subalgebra.toSubmodule A := htop ▸ Submodule.mem_top
    exact this
  rw [hA, Algebra.adjoin_range_eq_range_aeval] at hd
  obtain ⟨P, hP⟩ := hd
  exact ⟨P, hP⟩

theorem liftProjection_exists_projection [IsNoetherianRing D] [IsAdicComplete (maximalIdeal D) D]
    (ι : ResidueField D →+* D) (hι : ∀ c, residue D (ι c) = c) {n m : ℕ}
    (hn : ringKrullDim D = n) (t : Fin n → D) (x : Fin m → D)
    (hspan : Ideal.span (Set.range x ∪ Set.range t) = maximalIdeal D)
    (hnil : ∀ i, ∃ r : ℕ, x i ^ r ∈ Ideal.span (Set.range t)) :
    ∃ Φ : MvPowerSeries (Fin n) (ResidueField D) →+* D, Φ.comp MvPowerSeries.C = ι ∧
      (∀ s, Φ (MvPowerSeries.X s) = t s) ∧ IsProjection D Φ ∧
      Function.Surjective (MvPolynomial.eval₂Hom Φ x) := by
  have ht : ∀ s, t s ∈ maximalIdeal D := fun s => by
    rw [← hspan]
    exact Ideal.subset_span (Or.inr ⟨s, rfl⟩)
  have hrad' : maximalIdeal D ≤ (Ideal.span (Set.range t)).radical := by
    rw [← hspan, Ideal.span_le]
    rintro _ (⟨i, rfl⟩ | ⟨s, rfl⟩)
    · exact hnil i
    · exact Ideal.le_radical (Ideal.subset_span ⟨s, rfl⟩)
  have hrad : (Ideal.span (Set.range t)).radical = maximalIdeal D := by
    refine le_antisymm ?_ hrad'
    rw [← (maximalIdeal.isMaximal D).isPrime.radical]
    exact Ideal.radical_mono (Ideal.span_le.2 (by rintro _ ⟨s, rfl⟩; exact ht s))
  obtain ⟨Φ, ⟨hΦC, hΦX, hΦpow⟩, -⟩ := substitution_existsUnique ι (maximalIdeal D) t ht
  obtain ⟨hfin, hinj⟩ := cohen_finite_injective ι hι hn t ht hrad Φ hΦC hΦX
  refine ⟨Φ, hΦC, hΦX, ⟨hinj, ⟨fun a ha => ?_⟩, fun c => ?_, hfin⟩,
    liftProjection_surjective_eval ι hι t x hspan hrad' Φ hΦC hΦX hfin⟩
  · by_contra hna
    have haM : a ∈ seriesMaximalIdeal (Fin n) (ResidueField D) := by
      rw [seriesMaximalIdeal_eq]
      exact hna
    have h1 := hΦpow 1
    rw [pow_one, pow_one] at h1
    exact (mem_maximalIdeal _).1 (h1 (Ideal.mem_map_of_mem Φ haM)) ha
  · have h := congrArg (fun F => F c) hΦC
    simp only [RingHom.comp_apply] at h
    rw [h]
    exact hι c

theorem liftProjection_map_maximalIdeal_completion (O : Type*) [CommRing O] [IsLocalRing O]
    [IsNoetherianRing O] [IsNoetherianRing (AdicCompletion (maximalIdeal O) O)] :
    (maximalIdeal O).map (algebraMap O (AdicCompletion (maximalIdeal O) O)) =
      maximalIdeal (AdicCompletion (maximalIdeal O) O) := by
  have hc := LocalInvariant.isLocalCompletion_adicCompletion O
  have hcomap : (maximalIdeal (AdicCompletion (maximalIdeal O) O)).comap
      (algebraMap O (AdicCompletion (maximalIdeal O) O)) = maximalIdeal O := by
    simpa using hc.comap_pow 1
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 hcomap.ge) ?_
  refine Submodule.le_of_le_smul_of_le_jacobson_bot
    (IsNoetherian.noetherian (maximalIdeal (AdicCompletion (maximalIdeal O) O)))
    (maximalIdeal_le_jacobson ⊥) ?_
  intro d hd
  obtain ⟨o, ho⟩ := hc.surjective_mod_pow 2 (Ideal.Quotient.mk _ d)
  have hdiff : d - algebraMap O (AdicCompletion (maximalIdeal O) O) o ∈
      maximalIdeal (AdicCompletion (maximalIdeal O) O) ^ 2 := by
    rw [← Ideal.Quotient.eq]
    exact ho.symm
  have hoD : algebraMap O (AdicCompletion (maximalIdeal O) O) o ∈
      maximalIdeal (AdicCompletion (maximalIdeal O) O) := by
    have h2 : d - algebraMap O (AdicCompletion (maximalIdeal O) O) o ∈
        maximalIdeal (AdicCompletion (maximalIdeal O) O) :=
      Ideal.pow_le_self two_ne_zero hdiff
    have := Ideal.sub_mem _ hd h2
    rwa [sub_sub_cancel] at this
  have hoO : o ∈ maximalIdeal O := by
    rw [← hcomap]
    exact hoD
  refine Submodule.mem_sup.2 ⟨_, Ideal.mem_map_of_mem _ hoO, _, ?_, add_sub_cancel _ d⟩
  rw [smul_eq_mul, ← pow_two]
  exact hdiff

end Projection

section Valuation

open Polynomial

private def liftProjection_valIdeal {D Ω : Type*} [CommRing D] [Field Ω] (ν : RealValuation Ω)
    (G : D →+* Ω) (hG : ∀ d, 0 ≤ ν (G d)) (a : ℝ) : Ideal D where
  carrier := {z | (a : WithTop ℝ) ≤ ν (G z)}
  add_mem' {y z} hy hz := by
    simp only [Set.mem_ofPred_eq, map_add] at *
    exact le_trans (le_min hy hz) (AddValuation.map_add _ _ _)
  zero_mem' := by simp [AddValuation.map_zero]
  smul_mem' r z hz := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul, AddValuation.map_mul] at *
    calc (a : WithTop ℝ) = 0 + a := (zero_add _).symm
      _ ≤ ν (G r) + ν (G z) := add_le_add (hG r) hz

variable {D : Type*} [CommRing D] [IsLocalRing D] {n m : ℕ}
  {Φ : MvPowerSeries (Fin n) (ResidueField D) →+* D}

private theorem liftProjection_exists_val (C : Centre (Fin n) (ResidueField D)) :
    ∃ ν : RealValuation (AlgebraicClosure (FractionRing (MvPowerSeries (Fin n) (ResidueField D)))),
      ∀ (g : MvPowerSeries (Fin n) (ResidueField D)) (a : ℝ), 0 ≤ a →
        (g ∈ C.ideal a ↔ (a : WithTop ℝ) ≤ ν (algebraMap (MvPowerSeries (Fin n) (ResidueField D))
          (AlgebraicClosure (FractionRing (MvPowerSeries (Fin n) (ResidueField D)))) g)) := by
  obtain ⟨ν₀, hν₀⟩ := C.exists_realValuation_fractionRing
  obtain ⟨ν, hν⟩ := RealValuation.exists_extension
    (E := AlgebraicClosure (FractionRing (MvPowerSeries (Fin n) (ResidueField D)))) ν₀
  refine ⟨ν, fun g a _ => ?_⟩
  rw [IsScalarTower.algebraMap_apply (MvPowerSeries (Fin n) (ResidueField D))
    (FractionRing (MvPowerSeries (Fin n) (ResidueField D))), hν, hν₀]

private theorem liftProjection_map_eq_prod (hΦ : IsProjection D Φ) (x : Fin m → D)
    {fs : MonicSystem (MvPowerSeries (Fin n) (ResidueField D)) (Fin m)}
    (hfs : IsCharacteristicSystem D Φ x fs) :
    letI := Φ.toAlgebra
    ∃ (S : Finset (GeometricPoint (MvPowerSeries (Fin n) (ResidueField D)) D))
      (mult : GeometricPoint (MvPowerSeries (Fin n) (ResidueField D)) D → ℕ),
      (∀ G ∈ S, 1 ≤ mult G) ∧ ∑ G ∈ S, mult G = fs.deg ∧
      ∀ i, (fs.f i).map (algebraMap (MvPowerSeries (Fin n) (ResidueField D))
        (AlgebraicClosure (FractionRing (MvPowerSeries (Fin n) (ResidueField D))))) =
        ∏ G ∈ S, (X - C (G (x i))) ^ mult G := by
  let _ := Φ.toAlgebra
  have hfinM : Module.Finite (MvPowerSeries (Fin n) (ResidueField D)) D := hΦ.finite
  obtain ⟨S, mult, -, hm, hsum, hprod⟩ :=
    genericCharpoly_eq_prod_geometricPoint (R := MvPowerSeries (Fin n) (ResidueField D)) (E := D)
  refine ⟨S, mult, hm, ?_, fun i => ?_⟩
  · rw [hsum, hfs.deg_eq]
    rfl
  · rw [← hprod (x i), IsScalarTower.algebraMap_eq (MvPowerSeries (Fin n) (ResidueField D))
      (FractionRing (MvPowerSeries (Fin n) (ResidueField D))), ← Polynomial.map_map,
      hfs.map_eq i]
    congr 1
    simp only [projectionCharpoly]
    exact dif_pos hfinM

end Valuation

section Valuation2

open Polynomial

variable {D : Type*} [CommRing D] [IsLocalRing D] {n m : ℕ}
  {Φ : MvPowerSeries (Fin n) (ResidueField D) →+* D}

private theorem liftProjection_val_nonneg (hΦ : IsProjection D Φ)
    (ν : RealValuation (AlgebraicClosure (FractionRing (MvPowerSeries (Fin n) (ResidueField D)))))
    (hν0 : ∀ g, 0 ≤ ν (algebraMap (MvPowerSeries (Fin n) (ResidueField D))
      (AlgebraicClosure (FractionRing (MvPowerSeries (Fin n) (ResidueField D)))) g)) :
    letI := Φ.toAlgebra
    ∀ (G : GeometricPoint (MvPowerSeries (Fin n) (ResidueField D)) D) (d : D), 0 ≤ ν (G d) := by
  let _ := Φ.toAlgebra
  have hfinM : Module.Finite (MvPowerSeries (Fin n) (ResidueField D)) D := hΦ.finite
  have hint := Algebra.IsIntegral.of_finite (MvPowerSeries (Fin n) (ResidueField D)) D
  intro G d
  exact RealValuation.nonneg_of_isIntegral ν hν0 ((hint.isIntegral d).map G)

theorem liftProjection_admissible_of_monic (hΦ : IsProjection D Φ) (x : Fin m → D)
    {fs : MonicSystem (MvPowerSeries (Fin n) (ResidueField D)) (Fin m)}
    (hfs : IsCharacteristicSystem D Φ x fs) (C : Centre (Fin n) (ResidueField D))
    (hC1 : ∀ s, C.w s ≤ 1) (μ : ℕ)
    (hx : ∀ i, ∃ c : ℕ → D, (∀ l, 1 ≤ l → l ≤ μ → c l ∈ (C.ideal l).map Φ) ∧
      x i ^ μ + ∑ l ∈ Finset.Icc 1 μ, c l * x i ^ (μ - l) = 0) :
    fs.Admissible 0 C := by
  obtain ⟨ν, hν⟩ := liftProjection_exists_val C
  rw [fs.admissible_iff_roots 0 C hC1 ν hν]
  let _ := Φ.toAlgebra
  obtain ⟨S, mult, hm, -, hprod⟩ := liftProjection_map_eq_prod hΦ x hfs
  have hν0 : ∀ g, 0 ≤ ν (algebraMap (MvPowerSeries (Fin n) (ResidueField D))
      (AlgebraicClosure (FractionRing (MvPowerSeries (Fin n) (ResidueField D)))) g) := fun g => by
    have h0 := (hν g 0 le_rfl).1 (by rw [C.ideal_of_nonpos le_rfl]; exact Submodule.mem_top)
    exact_mod_cast h0
  have hG := liftProjection_val_nonneg hΦ ν hν0
  intro i θ hθ
  rw [Pi.zero_apply, map_zero, sub_zero]
  have hroot := Polynomial.isRoot_of_mem_roots hθ
  rw [hprod i, Polynomial.IsRoot, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hroot
  obtain ⟨G, hGS, hG0⟩ := hroot
  rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    pow_eq_zero_iff (by have := hm G hGS; omega), sub_eq_zero] at hG0
  subst hG0
  obtain ⟨c, hc, heq⟩ := hx i
  have heqG := congrArg G heq
  rw [map_add, map_pow, map_sum, map_zero] at heqG
  simp only [map_mul, map_pow] at heqG
  refine liftProjection_one_le_of_eq ν (G (x i)) (fun l => G (c l)) (fun l hl1 hlμ => ?_) heqG
  have hle : (C.ideal l).map Φ ≤ liftProjection_valIdeal ν G.toRingHom (hG G) l := by
    rw [Ideal.map_le_iff_le_comap]
    intro g hg
    show ((l : ℝ) : WithTop ℝ) ≤ ν (G (Φ g))
    rw [show G (Φ g) = algebraMap _ _ g from G.commutes g]
    exact (hν g l (Nat.cast_nonneg l)).1 hg
  exact hle (hc l hl1 hlμ)

theorem liftProjection_mem_ideal_of_mem (hΦ : IsProjection D Φ) (x : Fin m → D)
    {fs : MonicSystem (MvPowerSeries (Fin n) (ResidueField D)) (Fin m)}
    (hfs : IsCharacteristicSystem D Φ x fs) {c : Fin m → MvPowerSeries (Fin n) (ResidueField D)}
    {C : Centre (Fin n) (ResidueField D)} (hadm : fs.Admissible c C) {a : ℝ} (ha : 0 ≤ a)
    (ha1 : a ≤ 1) {h : MvPowerSeries (Fin n) (ResidueField D)}
    (hh : Φ h ∈ Ideal.span (Set.range fun i => x i - Φ (c i)) ⊔ (C.ideal a).map Φ) :
    h ∈ C.ideal a := by
  obtain ⟨ν, hν⟩ := liftProjection_exists_val C
  have hadm' := (fs.admissible_iff_roots c C hadm.1 ν hν).1 hadm
  let _ := Φ.toAlgebra
  obtain ⟨S, mult, hm, hsum, hprod⟩ := liftProjection_map_eq_prod hΦ x hfs
  have hν0 : ∀ g, 0 ≤ ν (algebraMap (MvPowerSeries (Fin n) (ResidueField D))
      (AlgebraicClosure (FractionRing (MvPowerSeries (Fin n) (ResidueField D)))) g) := fun g => by
    have h0 := (hν g 0 le_rfl).1 (by rw [C.ideal_of_nonpos le_rfl]; exact Submodule.mem_top)
    exact_mod_cast h0
  have hG := liftProjection_val_nonneg hΦ ν hν0
  obtain ⟨G, hGS⟩ : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    rw [Finset.sum_empty] at hsum
    exact fs.deg_pos.ne hsum
  have hle : Ideal.span (Set.range fun i => x i - Φ (c i)) ⊔ (C.ideal a).map Φ ≤
      liftProjection_valIdeal ν G.toRingHom (hG G) a := by
    refine sup_le (Ideal.span_le.2 ?_) ?_
    · rintro _ ⟨i, rfl⟩
      show (a : WithTop ℝ) ≤ ν (G (x i - Φ (c i)))
      have hroot : G (x i) ∈ ((fs.f i).map (algebraMap (MvPowerSeries (Fin n) (ResidueField D))
          (AlgebraicClosure (FractionRing (MvPowerSeries (Fin n) (ResidueField D)))))).roots := by
        rw [Polynomial.mem_roots ((fs.monic i).map _).ne_zero, hprod i, Polynomial.IsRoot,
          Polynomial.eval_prod]
        refine Finset.prod_eq_zero hGS ?_
        rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self,
          zero_pow (by have := hm G hGS; omega)]
      have h1 := hadm' i _ hroot
      rw [map_sub, show G (Φ (c i)) = algebraMap _ _ (c i) from G.commutes (c i)]
      exact le_trans (by exact_mod_cast ha1) h1
    · rw [Ideal.map_le_iff_le_comap]
      intro g hg
      show (a : WithTop ℝ) ≤ ν (G (Φ g))
      rw [show G (Φ g) = algebraMap _ _ g from G.commutes g]
      exact (hν g a ha).1 hg
  have h2 : (a : WithTop ℝ) ≤ ν (G (Φ h)) := hle hh
  rw [show G (Φ h) = algebraMap _ _ h from G.commutes h] at h2
  exact (hν h a ha).2 h2

end Valuation2

end Descent

end LargeCharacteristic

end
