import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ReparametrizedCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartResidueDefs
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Unramified.Field
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.JacobianParameters
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem aeval_monomial_eq_laurentMonomial_mul {r c d : ℕ} (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K)
    (m : (Fin r ⊕ Fin c ⊕ Fin d) →₀ ℕ) (a : k) :
    MvPolynomial.aeval (Sum.elim (fun i => (e i : K)) (Sum.elim y W)) (MvPolynomial.monomial m a) =
      algebraMap k K a * (laurentMonomial e (fun i => (m (Sum.inl i) : ℤ)) *
        (Finsupp.sumFinsuppEquivProdFinsupp m).2.prod (fun i n => Sum.elim y W i ^ n)) := by
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type]
  simp [laurentMonomial, Units.coe_prod]

theorem algebraicIndependent_of_logMonomialsLinearIndependent {r c d : ℕ} (e : Fin r → Kˣ) (Q : Set (k × (Fin r → ℤ))) (y : Fin c → K)
    (W : Fin d → K) (hL : LogMonomialsLinearIndependent (k := k) e Q y W) :
    AlgebraicIndependent k (Sum.elim (fun i => (e i : K)) (Sum.elim y W)) := by
  classical
  rw [algebraicIndependent_iff]
  intro p hp
  let α : ((Fin r ⊕ Fin c ⊕ Fin d) →₀ ℕ) → Fin r → ℤ := fun m i => (m (Sum.inl i) : ℤ)
  let φ : p.support → (Fin r → ℤ) × ((Fin c ⊕ Fin d) →₀ ℕ) := fun m =>
    (α m, (Finsupp.sumFinsuppEquivProdFinsupp m.1).2)
  have hφ : Function.Injective φ := by
    rintro ⟨m, hm⟩ ⟨m', hm'⟩ h
    simp only [φ, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    apply Subtype.ext
    ext (i | j)
    · have := congrFun h1 i
      simpa [α] using this
    · have := DFunLike.congr_fun h2 j
      simpa using this
  have hli := LinearIndependent.comp hL φ hφ
  rw [linearIndependent_iff'] at hli
  have hsum : ∑ m ∈ (Finset.univ : Finset p.support), p.coeff m.1 •
      ((fun t : (Fin r → ℤ) × ((Fin c ⊕ Fin d) →₀ ℕ) =>
        laurentMonomial e t.1 * t.2.prod fun i n => Sum.elim y W i ^ n) ∘ φ) m = 0 := by
    rw [← hp]
    conv_rhs => rw [p.as_sum]
    rw [map_sum, ← Finset.sum_coe_sort p.support]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [aeval_monomial_eq_laurentMonomial_mul]
    simp only [Function.comp_apply, φ, α, Algebra.smul_def]
  ext m
  by_cases hm : m ∈ p.support
  · have := hli Finset.univ (fun m => p.coeff m.1) hsum ⟨m, hm⟩ (Finset.mem_univ _)
    simpa using this
  · simpa using hm

theorem essFiniteType_of_fg_of_eq_div (A : Subalgebra vk.integer K) (hA : A.FG)
    (hfrac : ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) : Algebra.EssFiniteType k K := by
  obtain ⟨t, ht⟩ := hA
  have hle : ∀ x ∈ A, x ∈ Algebra.adjoin k (t : Set K) := by
    rw [← ht]
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x h => exact Algebra.subset_adjoin h
    | algebraMap c => exact Subalgebra.algebraMap_mem _ (c : k)
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  rw [Algebra.essFiniteType_iff]
  refine ⟨t, fun x => ?_⟩
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac x
  refine ⟨b, hle b hb, isUnit_iff_ne_zero.2 hb0, ?_⟩
  rw [div_mul_cancel₀ a hb0]
  exact hle a ha

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem isSeparable_adjoin_of_isLogChart (π : IdealSheaf vk K) (A : Subalgebra vk.integer K) {r c d : ℕ} (e : Fin r → Kˣ)
    (Q : Set (k × (Fin r → ℤ))) (y : Fin c → K) (W : Fin d → K) (a₀ : k × (Fin r → ℤ))
    (hlc : IsLogChart π A e Q y W a₀) :
    Algebra.IsSeparable (IntermediateField.adjoin k (Set.range (Sum.elim (fun i => (e i : K)) (Sum.elim y W)))) K := by
  obtain ⟨hch, -, ⟨hPA, hE⟩, -⟩ := hlc
  set L0 := IntermediateField.adjoin k (Set.range (Sum.elim (fun i => (e i : K)) (Sum.elim y W)))
  have hx : ∀ j, Sum.elim (fun i => (e i : K)) (Sum.elim y W) j ∈ L0 := fun j =>
    IntermediateField.subset_adjoin k _ (Set.mem_range_self j)
  have hPL : monoidTermAlgebra (vk := vk) e Q y W ≤ L0.toSubalgebra.restrictScalars vk.integer := by
    unfold monoidTermAlgebra
    rw [Algebra.adjoin_le_iff]
    rintro f ((⟨a, -, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    · show algebraMap k K a.1 * laurentMonomial e a.2 ∈ L0
      refine mul_mem (L0.algebraMap_mem _) ?_
      unfold laurentMonomial
      rw [Units.coe_prod]
      refine prod_mem fun i _ => ?_
      rw [Units.val_zpow_eq_zpow_val]
      exact zpow_mem (hx (Sum.inl i)) _
    · exact hx (Sum.inr (Sum.inl j))
    · exact hx (Sum.inr (Sum.inr j))
  have hzero : ∀ w : Ω[K⁄L0], w = 0 := by
    intro w
    rw [← Module.forall_dual_apply_eq_zero_iff K w]
    intro φ
    let D : Derivation L0 K K := φ.compDer (KaehlerDifferential.D L0 K)
    have hD : D.restrictScalars k = 0 := derivation_eq_zero_of_isEtaleInclusion _ A hPA hE hch.2.1 _ (fun p hp => by
      have := D.map_algebraMap (⟨p, hPL hp⟩ : L0)
      exact this)
    have hD' : D = 0 := by
      ext x
      exact congrArg (fun E : Derivation k K K => E x) hD
    have hφ : φ = 0 := Derivation.liftKaehlerDifferential_unique _ _ (by
      rw [show φ.compDer (KaehlerDifferential.D L0 K) = D from rfl, hD']
      ext x; simp)
    rw [hφ]; rfl
  have : Algebra.FormallyUnramified L0 K := ⟨⟨fun a b => by rw [hzero a, hzero b]⟩⟩
  have : Algebra.EssFiniteType k K := essFiniteType_of_fg_of_eq_div A hch.1 hch.2.1
  have : Algebra.EssFiniteType L0 K := Algebra.EssFiniteType.of_comp k L0 K
  exact (Algebra.FormallyUnramified.iff_isSeparable L0 K).1 inferInstance

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem isAlgebraic_adjoin_of_isLogChart (π : IdealSheaf vk K) (A : Subalgebra vk.integer K) {r c d : ℕ} (e : Fin r → Kˣ)
    (Q : Set (k × (Fin r → ℤ))) (y : Fin c → K) (W : Fin d → K) (a₀ : k × (Fin r → ℤ))
    (hlc : IsLogChart π A e Q y W a₀) :
    Algebra.IsAlgebraic (Algebra.adjoin k (Set.range (Sum.elim (fun i => (e i : K)) (Sum.elim y W)))) K := by
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  have := isSeparable_adjoin_of_isLogChart π A e Q y W a₀ hlc
  exact Algebra.IsSeparable.isAlgebraic _ K

end

theorem logChartTrdegEq_of_specLocalizationProperties (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) : LogChartTrdegEq vk := by
  intro K _ _ π A r c d e Q y W a₀ hlc
  have hind := algebraicIndependent_of_logMonomialsLinearIndependent (k := k) e Q y W hlc.2.2.2.1
  have halg := isAlgebraic_adjoin_of_isLogChart π A e Q y W a₀ hlc
  have hIsTrBasis : IsTranscendenceBasis k (Sum.elim (fun i => (e i : K)) (Sum.elim y W)) :=
    hind.isTranscendenceBasis_iff_isAlgebraic.2 halg
  have h := hIsTrBasis.lift_cardinalMk_eq_trdeg
  simp only [Cardinal.mk_fintype, Cardinal.lift_natCast, Cardinal.lift_uzero] at h
  rw [← h, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
    add_assoc]

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.JacobianParameters
