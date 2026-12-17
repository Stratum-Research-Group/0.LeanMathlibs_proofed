import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ResidueCharP.LogChartBlowups.SemistableLogCharts
import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.RegularSemistableLocalRings.LogChartStandardModel
import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.RegularSemistableLocalRings.DiscreteValuationRingInteger
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.RingHom.Etale
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

private theorem isLocalizationAway_of_irreducible {k : Type u} [Field k] (vk : Valuation k ℝ≥0) [IsDiscreteValuationRing vk.integer]
    (ϖ : vk.integer) (hirr : Irreducible ϖ) : IsLocalization.Away ϖ k := by
  refine (isLocalization_iff _ _).2 ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    show IsUnit (((ϖ ^ n : vk.integer)) : k)
    refine isUnit_iff_ne_zero.2 fun h0 => pow_ne_zero n hirr.ne_zero ?_
    exact (Subtype.ext h0 : ϖ ^ n = 0)
  · intro z
    rcases le_total (vk z) 1 with h1 | h1
    · refine ⟨(⟨z, h1⟩, 1), ?_⟩
      show z * ((1 : vk.integer) : k) = z
      rw [OneMemClass.coe_one, mul_one]
    · have h0 : z ≠ 0 := by
        rintro rfl
        rw [map_zero] at h1
        exact absurd h1 (not_le.2 zero_lt_one)
      have h2 : vk z⁻¹ ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h1
      have hw : (⟨z⁻¹, h2⟩ : vk.integer) ≠ 0 := fun h => inv_ne_zero h0 (congrArg Subtype.val h)
      obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible hw hirr
      refine ⟨((u : vk.integer), ⟨ϖ ^ n, n, rfl⟩), ?_⟩
      show z * ((ϖ ^ n : vk.integer) : k) = ((u : vk.integer) : k)
      rw [← hu]
      show z * (z⁻¹ * ((u : vk.integer) : k)) = _
      rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul]
  · intro a b hab
    exact ⟨1, by rw [(Subtype.ext hab : a = b)]⟩

private theorem mvPolynomial_map_algebraMap_etale {k : Type u} [Field k] (vk : Valuation k ℝ≥0) [IsDiscreteValuationRing vk.integer]
    (ϖ : vk.integer) (hirr : Irreducible ϖ) (σ : Type) :
    (MvPolynomial.map (algebraMap vk.integer k) : MvPolynomial σ vk.integer →+* MvPolynomial σ k).Etale := by
  have := isLocalizationAway_of_irreducible vk ϖ hirr
  letI : Algebra (MvPolynomial σ vk.integer) (MvPolynomial σ k) := MvPolynomial.algebraMvPolynomial
  have hL : IsLocalization ((Submonoid.powers ϖ).map (MvPolynomial.C (σ := σ))) (MvPolynomial σ k) :=
    MvPolynomial.isLocalization _ _
  rw [Submonoid.map_powers] at hL
  have : Algebra.Etale (MvPolynomial σ vk.integer) (MvPolynomial σ k) :=
    Algebra.Etale.of_isLocalizationAway (MvPolynomial.C ϖ)
  exact this

private theorem bijective_algebraMap_standardSemistableRing_zero (O : Type u) [CommRing O] (π : O) :
    Function.Bijective (algebraMap O (Desingularization.SemistableReduction.PositiveCharUniformization.StandardSemistableRing O 0 π)) := by
  constructor
  · let ev : MvPolynomial (Fin (0 + 1)) O →+* O := MvPolynomial.eval (fun _ => π)
    have hI : ∀ a ∈ Ideal.span {((∏ i : Fin (0 + 1), (MvPolynomial.X i : MvPolynomial (Fin (0 + 1)) O)) -
        MvPolynomial.C π)}, ev a = 0 := by
      intro a ha
      have : Ideal.span {((∏ i : Fin (0 + 1), (MvPolynomial.X i : MvPolynomial (Fin (0 + 1)) O)) -
        MvPolynomial.C π)} ≤ RingHom.ker ev := by
        rw [Ideal.span_le, Set.singleton_subset_iff]
        simp [ev, RingHom.mem_ker]
      exact this ha
    have hl : Function.LeftInverse (Ideal.Quotient.lift _ ev hI) (algebraMap O (Desingularization.SemistableReduction.PositiveCharUniformization.StandardSemistableRing O 0 π)) := by
      intro a
      have : algebraMap O (Desingularization.SemistableReduction.PositiveCharUniformization.StandardSemistableRing O 0 π) a = Ideal.Quotient.mk _ (MvPolynomial.C a) := rfl
      rw [this, Ideal.Quotient.lift_mk]
      simp [ev]
    exact hl.injective
  · intro x
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction q using MvPolynomial.induction_on with
    | C a => exact ⟨a, rfl⟩
    | add p q hp hq =>
      obtain ⟨a, ha⟩ := hp
      obtain ⟨b, hb⟩ := hq
      exact ⟨a + b, by rw [map_add, map_add, ha, hb]⟩
    | mul_X p i hp =>
      obtain ⟨a, ha⟩ := hp
      refine ⟨a * π, ?_⟩
      rw [map_mul, map_mul, ha]
      congr 1
      have : algebraMap O (Desingularization.SemistableReduction.PositiveCharUniformization.StandardSemistableRing O 0 π) π = Ideal.Quotient.mk _ (MvPolynomial.C π) := rfl
      rw [this, eq_comm, Ideal.Quotient.eq]
      apply Ideal.subset_span
      have hi : i = 0 := Fin.ext (by omega)
      simp [hi]

private theorem mvPolynomial_aeval_injective_of_linearIndependent {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type} (x : σ → K)
    (h : LinearIndependent k (fun m : σ →₀ ℕ => m.prod fun i n => x i ^ n)) :
    Function.Injective (MvPolynomial.aeval x : MvPolynomial σ k →ₐ[k] K) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  have e1 : MvPolynomial.aeval x p
      = ∑ m ∈ p.support, MvPolynomial.coeff m p • (m.prod fun i n => x i ^ n) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Algebra.smul_def]; rfl
  rw [e1] at hp
  have h0 := linearIndependent_iff'.1 h p.support (fun m => MvPolynomial.coeff m p) hp
  ext m
  by_cases hm : m ∈ p.support
  · simpa using h0 m hm
  · simpa [MvPolynomial.mem_support_iff] using hm

private theorem exists_bijective_mvPolynomial_monoidTermAlgebra {k K : Type u} [Field k] (vk : Valuation k ℝ≥0) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]
    {c d : ℕ} (y : Fin c → K) (W : Fin d → K)
    (hind : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogMonomialsLinearIndependent (k := k) (r := 0) (fun i => i.elim0) Set.univ y W) :
    ∃ ψ : MvPolynomial (Fin c ⊕ Fin d) k →+* Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra (vk := vk) (r := 0) (fun i => i.elim0) Set.univ y W,
      Function.Bijective ψ ∧ ∀ a : k, (ψ (MvPolynomial.C a) : K) = algebraMap k K a := by
  let g : MvPolynomial (Fin c ⊕ Fin d) k →ₐ[k] K := MvPolynomial.aeval (Sum.elim y W)
  have hk : ∀ a : k, algebraMap k K a ∈
      Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra (vk := vk) (r := 0) (fun i => i.elim0) Set.univ y W := fun a =>
    Algebra.subset_adjoin (Or.inl (Or.inl ⟨(a, fun i => i.elim0), trivial, by simp [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm]⟩))
  have hx : ∀ i, Sum.elim y W i ∈
      Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra (vk := vk) (r := 0) (fun i => i.elim0) Set.univ y W := by
    rintro (j | l)
    · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, rfl⟩))
    · exact Algebra.subset_adjoin (Or.inr ⟨l, rfl⟩)
  have hmem : ∀ p, g p ∈ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra (vk := vk) (r := 0) (fun i => i.elim0) Set.univ y W := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => rw [show g (MvPolynomial.C a) = algebraMap k K a from MvPolynomial.aeval_C _ a]; exact hk a
    | add p q hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
    | mul_X p i hp =>
      rw [map_mul, show g (MvPolynomial.X i) = Sum.elim y W i from MvPolynomial.aeval_X _ i]
      exact Subalgebra.mul_mem _ hp (hx i)
  have hinj : Function.Injective g := by
    refine mvPolynomial_aeval_injective_of_linearIndependent _ ?_
    have h1 := hind.comp (fun m : (Fin c ⊕ Fin d) →₀ ℕ => ((fun i => i.elim0 : Fin 0 → ℤ), m))
      (fun a b h => (Prod.ext_iff.1 h).2)
    have e2 : (fun m : (Fin c ⊕ Fin d) →₀ ℕ => m.prod fun i n => Sum.elim y W i ^ n) =
        (fun t : (Fin 0 → ℤ) × ((Fin c ⊕ Fin d) →₀ ℕ) =>
          Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (fun i => i.elim0) t.1 * t.2.prod fun i n => Sum.elim y W i ^ n) ∘
          (fun m : (Fin c ⊕ Fin d) →₀ ℕ => ((fun i => i.elim0 : Fin 0 → ℤ), m)) := by
      funext m
      simp [Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial]
    rw [e2]; exact h1
  have hsurj : ∀ z ∈ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra (vk := vk) (r := 0) (fun i => i.elim0) Set.univ y W, ∃ p, g p = z := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with (⟨q, -, rfl⟩ | ⟨j, rfl⟩) | ⟨l, rfl⟩
      · exact ⟨MvPolynomial.C q.1, by
          rw [show g (MvPolynomial.C q.1) = algebraMap k K q.1 from MvPolynomial.aeval_C _ _]
          simp [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm]⟩
      · exact ⟨MvPolynomial.X (Sum.inl j), MvPolynomial.aeval_X _ _⟩
      · exact ⟨MvPolynomial.X (Sum.inr l), MvPolynomial.aeval_X _ _⟩
    | algebraMap a => exact ⟨MvPolynomial.C a.1, MvPolynomial.aeval_C _ _⟩
    | add x y _ _ hx hy =>
      obtain ⟨p, rfl⟩ := hx; obtain ⟨q, rfl⟩ := hy; exact ⟨p + q, map_add _ _ _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨p, rfl⟩ := hx; obtain ⟨q, rfl⟩ := hy; exact ⟨p * q, map_mul _ _ _⟩
  refine ⟨g.toRingHom.codRestrict _ hmem, ⟨fun a b h => hinj (congrArg Subtype.val h), fun z => ?_⟩,
    fun a => MvPolynomial.aeval_C _ a⟩
  obtain ⟨p, hp⟩ := hsurj z.1 z.2
  exact ⟨p, Subtype.ext hp⟩

theorem logChartEtaleOverStandardModel : LogChartEtaleOverStandardModel.{u} := by
  intro k _ vk _ htop h K _ _ A' hA
  rcases hA with ⟨π, r, c, d, e, y, W, hlog⟩ | ⟨π, c, d, y, W, hlog⟩
  · obtain ⟨-, -, ⟨hPA, het⟩, hind, -⟩ := hlog
    obtain ⟨f, -⟩ := logChartRingIsoStandardModel k vk htop h K r c d e y W hind
    let ε : Fin 0 ⊕ Fin (c + d) ≃ Fin c ⊕ Fin d :=
      (Equiv.emptySum (Fin 0) (Fin (c + d))).trans finSumFinEquiv.symm
    let ρ : Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing vk.integer r 0 (c + d) ⟨Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk, h⟩ ≃ₐ[vk.integer]
        Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing vk.integer r c d ⟨Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk, h⟩ :=
      (MvPolynomial.renameEquiv (Desingularization.SemistableReduction.PositiveCharUniformization.StandardSemistableRing vk.integer r ⟨Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk, h⟩) ε).restrictScalars vk.integer
    refine ⟨r, c + d, (Subalgebra.inclusion hPA).comp (ρ.trans f).toAlgHom, ?_⟩
    have hφ : ((Subalgebra.inclusion hPA).toRingHom.comp (ρ.trans f).toRingEquiv.toRingHom).Etale :=
      RingHom.Etale.stableUnderComposition _ _
        (RingHom.Etale.of_bijective (f := (ρ.trans f).toRingEquiv.toRingHom) (ρ.trans f).toRingEquiv.bijective) het
    exact hφ
  · obtain ⟨-, -, ⟨hPA, het⟩, hind, -⟩ := hlog
    obtain ⟨hdvr, hirr⟩ := isDiscreteValuationRingIntegerOfDiscrete k vk htop
    obtain ⟨ψ₃, hψ₃, hC⟩ := exists_bijective_mvPolynomial_monoidTermAlgebra vk y W hind
    let e₀ := RingEquiv.ofBijective (algebraMap vk.integer (Desingularization.SemistableReduction.PositiveCharUniformization.StandardSemistableRing vk.integer 0 ⟨Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk, h⟩))
      (bijective_algebraMap_standardSemistableRing_zero vk.integer ⟨Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk, h⟩)
    let ψ₀ : Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing vk.integer 0 0 (c + d) ⟨Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk, h⟩ →+* MvPolynomial (Fin 0 ⊕ Fin (c + d)) vk.integer :=
      (MvPolynomial.mapEquiv _ e₀.symm).toRingHom
    let ψ₁ : MvPolynomial (Fin 0 ⊕ Fin (c + d)) vk.integer →+* MvPolynomial (Fin 0 ⊕ Fin (c + d)) k :=
      MvPolynomial.map (algebraMap vk.integer k)
    let ε : Fin 0 ⊕ Fin (c + d) ≃ Fin c ⊕ Fin d :=
      (Equiv.emptySum (Fin 0) (Fin (c + d))).trans finSumFinEquiv.symm
    let ψ₂ : MvPolynomial (Fin 0 ⊕ Fin (c + d)) k →+* MvPolynomial (Fin c ⊕ Fin d) k :=
      (MvPolynomial.renameEquiv k ε).toRingEquiv.toRingHom
    let Φ := (Subalgebra.inclusion hPA).toRingHom.comp (ψ₃.comp (ψ₂.comp (ψ₁.comp ψ₀)))
    have hΦ : Φ.Etale :=
      RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.stableUnderComposition _ _
        (RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.stableUnderComposition _ _
          (RingHom.Etale.of_bijective (f := ψ₀) (MvPolynomial.mapEquiv _ e₀.symm).bijective)
          (mvPolynomial_map_algebraMap_etale vk _ (hirr h) _))
          (RingHom.Etale.of_bijective (f := ψ₂) (MvPolynomial.renameEquiv k ε).toRingEquiv.bijective))
        (RingHom.Etale.of_bijective hψ₃)) het
    have hcomm : ∀ a : vk.integer, Φ (algebraMap vk.integer _ a) = algebraMap vk.integer A' a := by
      intro a
      apply Subtype.ext
      have h0 : ψ₀ (MvPolynomial.C (algebraMap vk.integer (Desingularization.SemistableReduction.PositiveCharUniformization.StandardSemistableRing vk.integer 0 ⟨Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk, h⟩) a)) =
          MvPolynomial.C a := by
        show MvPolynomial.mapEquiv _ e₀.symm (MvPolynomial.C _) = _
        rw [MvPolynomial.mapEquiv_apply, MvPolynomial.map_C]
        exact congrArg MvPolynomial.C (e₀.symm_apply_apply a)
      have h1 : ψ₂ (ψ₁ (MvPolynomial.C a)) = MvPolynomial.C (a : k) := by
        show MvPolynomial.rename ε (MvPolynomial.map (algebraMap vk.integer k) (MvPolynomial.C a)) = _
        rw [MvPolynomial.map_C, MvPolynomial.rename_C]
        rfl
      show ((ψ₃ (ψ₂ (ψ₁ (ψ₀ (MvPolynomial.C (algebraMap vk.integer (Desingularization.SemistableReduction.PositiveCharUniformization.StandardSemistableRing vk.integer 0 ⟨Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk, h⟩) a)))))) : K) =
        algebraMap vk.integer K a
      rw [h0, h1, hC]
      rfl
    exact ⟨0, c + d, AlgHom.mk Φ hcomm, hΦ⟩

end Desingularization.SemistableReduction.LevelIdeals
