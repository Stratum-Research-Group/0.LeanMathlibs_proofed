import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LogChartAlgebra.CoordinateChangeSeries
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartResidueField
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Unramified.Field
open scoped BigOperators

namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogCoordinates

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra

universe u

section

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem laurentMonomial_add_eq_mul {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) :
    laurentMonomial e (a + b) = laurentMonomial e a * laurentMonomial e b := by
  simp only [laurentMonomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

theorem exists_mem_sub_eq_of_closure_eq_top {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ))
    (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤) (a : Fin r → ℤ) :
    ∃ q ∈ Q, ∃ q' ∈ Q, a = q - q' := by
  have ha : a ∈ AddSubgroup.closure (Q : Set (Fin r → ℤ)) := by
    rw [hQ]; exact AddSubgroup.mem_top a
  induction ha using AddSubgroup.closure_induction with
  | mem x hx => exact ⟨x, hx, 0, Q.zero_mem, by simp⟩
  | zero => exact ⟨0, Q.zero_mem, 0, Q.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨q1, h1, q1', h1', rfl⟩ := hx
    obtain ⟨q2, h2, q2', h2', rfl⟩ := hy
    exact ⟨q1 + q2, Q.add_mem h1 h2, q1' + q2', Q.add_mem h1' h2', by abel⟩
  | neg x _ hx =>
    obtain ⟨q1, h1, q1', h1', rfl⟩ := hx
    exact ⟨q1', h1', q1, h1, by abel⟩

theorem aeval_monomial_eq_laurentMonomial_mul {r c d : ℕ} (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K)
    (m : (Fin r ⊕ Fin c ⊕ Fin d) →₀ ℕ) (a : k) :
    MvPolynomial.aeval (Sum.elim (fun i => (e i : K)) (Sum.elim y W)) (MvPolynomial.monomial m a) =
      algebraMap k K a * (laurentMonomial e (fun i => (m (Sum.inl i) : ℤ)) *
        (Finsupp.sumFinsuppEquivProdFinsupp m).2.prod (fun i n => Sum.elim y W i ^ n)) := by
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type]
  simp [laurentMonomial, Units.coe_prod]

theorem algebraicIndependent_of_monomialsLinearIndependent {r c d : ℕ} (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K)
    (W : Fin d → K) (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
    (hL : MonomialsLinearIndependent (k := k) e Q y W) :
    AlgebraicIndependent k (Sum.elim (fun i => (e i : K)) (Sum.elim y W)) := by
  classical
  rw [algebraicIndependent_iff]
  intro p hp
  let α : ((Fin r ⊕ Fin c ⊕ Fin d) →₀ ℕ) → Fin r → ℤ := fun m i => (m (Sum.inl i) : ℤ)
  have hsub : ∀ m, ∃ q ∈ Q, ∃ q' ∈ Q, α m = q - q' := fun m => exists_mem_sub_eq_of_closure_eq_top Q hQ (α m)
  choose q hq q' hq' hqq using hsub
  let s : Fin r → ℤ := ∑ m ∈ p.support, q' m
  have hmem : ∀ m ∈ p.support, α m + s ∈ Q := by
    intro m hm
    have h1 : α m + s = q m + ∑ m' ∈ p.support.erase m, q' m' := by
      simp only [s]
      rw [← Finset.add_sum_erase _ _ hm, hqq m]; abel
    rw [h1]; exact Q.add_mem (hq m) (AddSubmonoid.sum_mem _ fun m' _ => hq' m')
  let φ : p.support → Q × ((Fin c ⊕ Fin d) →₀ ℕ) := fun m =>
    (⟨α m + s, hmem m m.2⟩, (Finsupp.sumFinsuppEquivProdFinsupp m.1).2)
  have hφ : Function.Injective φ := by
    rintro ⟨m, hm⟩ ⟨m', hm'⟩ h
    simp only [φ, Prod.mk.injEq, Subtype.mk.injEq, add_left_inj] at h
    obtain ⟨h1, h2⟩ := h
    apply Subtype.ext
    ext (i | j)
    · have := congrFun h1 i
      simpa [α] using this
    · have := DFunLike.congr_fun h2 j
      simpa using this
  have hli := hL.comp φ hφ
  rw [linearIndependent_iff'] at hli
  have hsum : ∑ m ∈ (Finset.univ : Finset p.support), p.coeff m.1 •
      ((fun t : Q × ((Fin c ⊕ Fin d) →₀ ℕ) =>
        laurentMonomial e (t.1 : Fin r → ℤ) * t.2.prod fun i n => Sum.elim y W i ^ n) ∘ φ) m = 0 := by
    have h0 : laurentMonomial e s * MvPolynomial.aeval (Sum.elim (fun i => (e i : K)) (Sum.elim y W)) p = 0 := by
      rw [hp, mul_zero]
    rw [← h0]
    conv_rhs => rw [p.as_sum]
    rw [map_sum, Finset.mul_sum, ← Finset.sum_coe_sort p.support]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [aeval_monomial_eq_laurentMonomial_mul]
    simp only [Function.comp_apply, φ, α, laurentMonomial_add_eq_mul, Algebra.smul_def]
    ring
  ext m
  by_cases hm : m ∈ p.support
  · have := hli Finset.univ (fun m => p.coeff m.1) hsum ⟨m, hm⟩ (Finset.mem_univ _)
    simpa using this
  · simpa using hm

theorem essFiniteType_of_fg_of_forall_eq_div (A : Subalgebra k K) (hA : A.FG)
    (hfrac : ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) : Algebra.EssFiniteType k K := by
  obtain ⟨t, ht⟩ := hA
  rw [Algebra.essFiniteType_iff]
  refine ⟨t, fun x => ?_⟩
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac x
  refine ⟨b, ht ▸ hb, isUnit_iff_ne_zero.2 hb0, ?_⟩
  rw [div_mul_cancel₀ a hb0]
  exact ht ▸ ha

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem isAlgebraic_adjoin_coordinates_of_isEtaleLogChart (π : Desingularization.LogRegularModels.IdealSheaf k K) (A : Subalgebra k K) {r c d : ℕ} (e : Fin r → Kˣ)
    (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K) (a₀ : Fin r → ℤ)
    (hlc : IsEtaleLogChart π A e Q y W a₀) :
    Algebra.IsAlgebraic (Algebra.adjoin k (Set.range (Sum.elim (fun i => (e i : K)) (Sum.elim y W)))) K := by
  obtain ⟨hch, -, -, -, ⟨hPA, hE⟩, -⟩ := hlc
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  set L0 := IntermediateField.adjoin k (Set.range (Sum.elim (fun i => (e i : K)) (Sum.elim y W)))
  have hx : ∀ j, Sum.elim (fun i => (e i : K)) (Sum.elim y W) j ∈ L0 := fun j =>
    IntermediateField.subset_adjoin k _ (Set.mem_range_self j)
  have hPL : monomialSubalgebra e Q y W ≤ L0.toSubalgebra := by
    unfold monomialSubalgebra
    rw [Algebra.adjoin_le_iff]
    rintro f ((⟨a, -, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    · show laurentMonomial e a ∈ L0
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
  have : Algebra.EssFiniteType k K := essFiniteType_of_fg_of_forall_eq_div A hch.1 hch.2.1
  have : Algebra.EssFiniteType L0 K := Algebra.EssFiniteType.of_comp k L0 K
  have : Algebra.IsSeparable L0 K := (Algebra.FormallyUnramified.iff_isSeparable L0 K).1 inferInstance
  exact Algebra.IsSeparable.isAlgebraic L0 K

end

theorem logChartTrdegEq_of_subalgebraSpectrumProperties (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) : LogChartTrdegEq k := by
  intro K _ _ π A r c d e Q y W a₀ hlc
  have hind := algebraicIndependent_of_monomialsLinearIndependent (k := k) e Q y W hlc.2.2.2.1 hlc.2.2.2.2.2.1
  have halg := isAlgebraic_adjoin_coordinates_of_isEtaleLogChart π A e Q y W a₀ hlc
  have hIsTrBasis : IsTranscendenceBasis k (Sum.elim (fun i => (e i : K)) (Sum.elim y W)) :=
    hind.isTranscendenceBasis_iff_isAlgebraic.2 halg
  have h := hIsTrBasis.lift_cardinalMk_eq_trdeg
  simp only [Cardinal.mk_fintype, Cardinal.lift_natCast, Cardinal.lift_uzero] at h
  rw [← h, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
    add_assoc]

end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogCoordinates
