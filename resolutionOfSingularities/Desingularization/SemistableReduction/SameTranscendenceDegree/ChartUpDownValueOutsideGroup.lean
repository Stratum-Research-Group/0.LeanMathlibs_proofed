import Desingularization.SemistableReduction.SameTranscendenceDegree.ValueOutsideGroupPrinciples
import Desingularization.SemistableReduction.SameTranscendenceDegree.MonomialDenominators
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.GoodCharts
namespace MonomialDenominators
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.GoodCharts.MonomialDenominatorDescent

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem hasMonomialDenominator_zpow {K : IntermediateField k Ω} {C : MonomialChart w K} {A : Subalgebra k Ω} {z : Ω} (hz : z ∈ A)
    (hm : C.IsMonomial z) (n : ℤ) : C.HasMonomialDenominator A (z ^ n) := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast]; exact MonomialChart.HasMonomialDenominator.of_mem (pow_mem hz m)
  · rw [zpow_neg, zpow_natCast, inv_eq_one_div]
    exact MonomialChart.HasMonomialDenominator.div (MonomialChart.HasMonomialDenominator.of_mem A.one_mem) (MonomialChart.HasMonomialDenominator.of_mem (pow_mem hz m)) (hm.pow m)

theorem hasMonomialDenominator_laurentMonomial {K : IntermediateField k Ω} {C : MonomialChart w K} {A : Subalgebra k Ω} {ι : Type} [Fintype ι]
    {x : ι → Ω} (hx : ∀ i, x i ∈ A) (hm : ∀ i, C.IsMonomial (x i)) (a : ι → ℤ) : C.HasMonomialDenominator A (laurentMonomial x a) := by
  obtain ⟨D, -, hD⟩ := MonomialChart.exists_subalgebra_hasMonomialDenominator_iff C A
  exact (hD _).1 (prod_mem fun i _ => (hD _).2 (hasMonomialDenominator_zpow (hx i) (hm i) (a i)))

theorem isMonomial_laurentMonomial {K : IntermediateField k Ω} {C : MonomialChart w K} {ι : Type} [Fintype ι] {x : ι → Ω}
    (hm : ∀ i, C.IsMonomial (x i)) (a : ι → ℤ) : C.IsMonomial (laurentMonomial x a) :=
  MonomialChart.IsMonomial.prod _ fun i _ => (hm i).zpow _

theorem laurentMonomial_mem_of_pos {R : Subalgebra k Ω} {ι : Type} [Fintype ι] {x : ι → Ω} (hx : ∀ i, x i ∈ R)
    {a : ι → ℤ} (ha : ∀ i, 0 < a i) : laurentMonomial x a ∈ R := by
  refine prod_mem fun i _ => ?_
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (ha i).le
  rw [hm, zpow_natCast]
  exact pow_mem (hx i) m

theorem eval_mem_of_coeff_mem {R : Subalgebra k Ω} {P : Polynomial Ω} (hP : ∀ n, P.coeff n ∈ R) {z : Ω}
    (hz : z ∈ R) : P.eval z ∈ R := by
  rw [eval_eq_sum_range]
  exact sum_mem fun n _ => mul_mem (hP n) (pow_mem hz n)

theorem coeff_hasseDeriv_mem {R : Subalgebra k Ω} {P : Polynomial Ω} (hP : ∀ n, P.coeff n ∈ R)
    (m n : ℕ) : (hasseDeriv m P).coeff n ∈ R := by
  rw [hasseDeriv_coeff]
  exact mul_mem (natCast_mem R _) (hP _)

theorem coeff_derivative_mem {R : Subalgebra k Ω} {P : Polynomial Ω} (hP : ∀ n, P.coeff n ∈ R)
    (n : ℕ) : (derivative P).coeff n ∈ R := by
  rw [coeff_derivative]
  exact mul_mem (hP _) (add_mem (natCast_mem R _) (one_mem R))

theorem isMultipleOfFullMonomial_pow_succ_mul_div {K : IntermediateField k Ω} {C : MonomialChart w K} {X E D r μ : Ω} (hX : X ∈ C.R) (hE : E ∈ C.R)
    (hD : D ∈ C.R) (hD1 : w D = 1) (hr : r ∈ C.R) (hμ : C.IsMultipleOfFullMonomial μ) (hXe : X = μ * r) (hX1 : w X < 1)
    (j : ℕ) : C.IsMultipleOfFullMonomial (X ^ (j + 1) * E / D) ∧ w (X ^ (j + 1) * E / D) < 1 := by
  constructor
  · have e : X ^ (j + 1) * E / D = (X ^ j * E * D⁻¹ * r) * μ := by
      have e' : X ^ (j + 1) * E / D = X ^ j * E * D⁻¹ * X := by
        rw [pow_succ, div_eq_mul_inv]; ring
      rw [e']; nth_rw 2 [hXe]; ring
    rw [e]
    exact MonomialChart.IsMultipleOfFullMonomial.mul_left (mul_mem (mul_mem (mul_mem (pow_mem hX j) hE) (C.inv_mem hD hD1)) hr) hμ
  · rw [map_div₀, hD1, div_one, map_mul, map_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (C.valuation_le_one hE)) (pow_lt_one₀ zero_le hX1 (by omega))

end MonomialDenominators

open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.GoodCharts.MonomialDenominatorDescent Desingularization.SemistableReduction.GoodCharts.MonomialDenominators

theorem chartUpDownValueOutsideGroup_of_descendChart_toricRefinement {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) (hUp : Charts.ExistsChartOfAdjoinHenselRoot k Ω w) (hD : DescendChart k Ω w) (hR : ToricRefinement k Ω w) :
    ChartUpDownValueOutsideGroup k Ω w := by
  classical
  intro l l' K S θ θ₁ u ζ y g G x' ψ' h N Rp a n m hK hu hr hStd hl' hRp hf0 hθ hf1 hθμ hζ hx' hζm hxm
    hum hy hye hN hsm hg hge hOut A hA Ψ hΨ
  obtain ⟨hGm, -, hGθ, hGd, hSR⟩ := hStd
  have hu0 : u ≠ 0 := by rintro rfl; exact hu isAlgebraic_zero
  have hθS : θ ∈ S.R := by rw [hSR]; exact le_localizationAtCenterSubalgebra _ (Algebra.subset_adjoin (Set.mem_insert _ _))
  have hθ1 : w θ ≤ 1 := S.valuation_le_one hθS
  have hθ₁1 : w θ₁ ≤ 1 := by
    have e : θ₁ = θ - (θ - θ₁) := by ring
    rw [e]; exact (w.map_sub _ _).trans (max_le hθ1 hθ.le)
  have hx'0 : ∀ i, x' i ≠ 0 := fun i => by
    obtain ⟨-, b, c, e⟩ := hx' i
    rw [e]; exact mul_ne_zero (laurentMonomial_ne_zero S.monomialCoordinates_ne_zero b) (zpow_ne_zero _ hu0)
  have hs1 : ∀ z ∈ insert θ₁ (Set.range (coordsWithX S x')), w z ≤ 1 := by
    rintro z (rfl | ⟨i, rfl⟩)
    · exact hθ₁1
    · rcases i with i | i | i
      · exact (hx' i).1.le
      · exact (S.y_mem i).2.le
      · exact S.valuation_le_one (S.W_mem i)
  have hAff : IsAffineModel w l' (Algebra.adjoin k (insert θ₁ (Set.range (coordsWithX S x')))) := by
    rw [hl']; exact isAffineModel_adjoin hw ((Set.finite_range _).insert _) hs1
  have hPsi : ∀ b ∈ Finset.univ.image x', b ∈ l' ∧ b ≠ 0 := by
    intro b hb
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hb
    refine ⟨?_, hx'0 i⟩
    rw [hl']
    exact IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ ⟨Sum.inl i, rfl⟩)
  obtain ⟨C2, ⟨hC2D, hC2S, hC2ψ, -⟩, hC2h⟩ := hOut h hsm _ rfl _ hAff _ hPsi
  have hA'R : ∀ f ∈ Algebra.adjoin k (insert θ₁ (Set.range (coordsWithX S x'))), f ∈ C2.R :=
    fun f hf => hC2D.1 ((le_sup_left : _ ≤ _ ⊔ Algebra.adjoin k {ζ}) hf)
  have hθ₁R : θ₁ ∈ C2.R := hA'R _ (Algebra.subset_adjoin (Set.mem_insert _ _))
  have htxR : ∀ i, coordsWithX S x' i ∈ C2.R :=
    fun i => hA'R _ (Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
  have hζR : ζ ∈ C2.R := hC2D.1 ((le_sup_right : _ ≤ Algebra.adjoin k _ ⊔ _)
    (Algebra.self_mem_adjoin_singleton k ζ))
  have hζiR : ζ⁻¹ ∈ C2.R := C2.inv_mem hζR hζ
  have hζM : C2.IsMonomial ζ := C2.isMonomial_of_valuation_eq_one hζR hζ
  have hxS : ∀ i, C2.IsAdaptedMonomial (x' i) := fun i => hC2S _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hx'R : ∀ i, x' i ∈ C2.R := fun i => (hxS i).2.1 (hx' i).1.le
  have hμF : C2.IsMultipleOfFullMonomial (∏ i, x' i) := by
    rw [← Finset.mul_prod_erase Finset.univ x' (Finset.mem_univ (⟨0, hr⟩ : Fin S.r)), mul_comm]
    exact MonomialChart.IsMultipleOfFullMonomial.mul_left (prod_mem fun i _ => hx'R i) ((hxS _).2.2 (hx' _).1)
  have hmz : ∀ z : Ω, (∃ (α : Fin S.r → ℤ) (β : ℤ), (∀ j, 0 < α j) ∧ z = laurentMonomial x' α * ζ ^ β) →
      z ∈ C2.R ∧ C2.IsMonomial z := by
    rintro z ⟨α, β, hα, rfl⟩
    have hz : C2.IsMonomial (ζ ^ β) := hζM.zpow β
    refine ⟨mul_mem (laurentMonomial_mem_of_pos hx'R hα) (hz.mem_localRing_of_valuation_eq_one (by rw [map_zpow₀, hζ, one_zpow])), ?_⟩
    exact (isMonomial_laurentMonomial (fun i => (hxS i).1) α).mul hz
  have hxC2 : ∀ i, S.x i ∈ C2.R ∧ C2.IsMonomial (S.x i) := fun i => hmz _ (hxm i)
  have huC2 := hmz u hum
  have htC2 : ∀ j, S.coordinates j ∈ C2.R := by
    rintro (j | j | j)
    · exact (hxC2 j).1
    · exact htxR (Sum.inr (Sum.inl j))
    · exact htxR (Sum.inr (Sum.inr j))
  have hH : IsHenselianRoot w C2.R (specializeCoeffs G S.coordinates) θ₁ θ :=
    ⟨hGm.map _, coeff_specializeCoeffs_mem G S.coordinates C2.R htC2, hθ₁R, hGθ, hGd, hθ⟩
  obtain ⟨C3, hC3R, -, -, -, hC3M, hC3F, hC3D⟩ := hUp _ _ C2 (specializeCoeffs G S.coordinates) θ₁ θ rfl hH
  have h23 : C2.R ≤ C3.R := by rw [hC3R]; exact le_sup_left.trans (le_localizationAtCenterSubalgebra _)
  have hθ3 : θ ∈ C3.R := by
    rw [hC3R]
    exact le_localizationAtCenterSubalgebra _ ((le_sup_right : _ ≤ C2.R ⊔ Algebra.adjoin k {θ}) (Algebra.self_mem_adjoin_singleton k θ))
  have hS3 : S.R ≤ C3.R := by
    rw [hSR]
    refine centerSubalgebra_le_localRing C3 (Algebra.adjoin_le ?_)
    rintro z (rfl | ⟨j, rfl⟩)
    · exact hθ3
    · exact h23 (htC2 j)
  have hRp3 : Rp ≤ C3.R := by
    rw [hRp]
    refine centerSubalgebra_le_localRing C3 (sup_le (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_))
    · rintro z (rfl | rfl | ⟨j, rfl⟩)
      · exact h23 hζR
      · exact h23 hζiR
      · exact h23 (hx'R j)
    · rintro z (rfl | rfl | ⟨j, rfl⟩)
      · exact hθ3
      · exact h23 hθ₁R
      · exact h23 (htC2 j)
  have hu3 : u ∈ C3.R := h23 huC2.1
  have huM3 : C3.IsMonomial u := hC3M _ huC2.2
  have hxM3 : ∀ i, C3.IsMonomial (S.x i) := fun i => hC3M _ (hxC2 i).2
  have hθ₁3 : θ₁ ∈ C3.R := h23 hθ₁R
  have hμF3 : C3.IsMultipleOfFullMonomial (∏ i, x' i) := hC3F _ hμF
  have hψ3 : C3.IsMonomial (ψ'.eval ζ) := hC3M _ hC2ψ
  have hKK : K ≤ (l' ⊔ k⟮ζ⟯) ⊔ k⟮θ⟯ := by
    rw [hK]
    refine sup_le ?_ (IntermediateField.adjoin_simple_le_iff.2 (C3.mem_field_of_mem_localRing hu3))
    intro f hf
    obtain ⟨b, hb, c, hc, -, rfl⟩ := S.exists_eq_div hf
    exact div_mem (C3.mem_field_of_mem_localRing (hS3 hb)) (C3.mem_field_of_mem_localRing (hS3 hc))
  have hlK : l ≤ K := by rw [hK]; exact le_sup_left
  have huK : u ∈ K := by
    rw [hK]; exact (le_sup_right : k⟮u⟯ ≤ l ⊔ k⟮u⟯) (IntermediateField.mem_adjoin_simple_self k u)
  have hA2 : C3.HasMonomialDenominatorsOver ((S.R ⊔ Algebra.adjoin k {u}) ⊔ Algebra.adjoin k {θ₁}) := by
    have hSA : ∀ f ∈ S.R, f ∈ (S.R ⊔ Algebra.adjoin k {u}) ⊔ Algebra.adjoin k {θ₁} :=
      fun f hf => (le_sup_left : _ ≤ _ ⊔ Algebra.adjoin k {θ₁})
        ((le_sup_left : _ ≤ _ ⊔ Algebra.adjoin k {u}) hf)
    have huA : u ∈ (S.R ⊔ Algebra.adjoin k {u}) ⊔ Algebra.adjoin k {θ₁} :=
      (le_sup_left : _ ≤ _ ⊔ Algebra.adjoin k {θ₁})
        ((le_sup_right : _ ≤ S.R ⊔ _) (Algebra.self_mem_adjoin_singleton k u))
    have hθ₁A : θ₁ ∈ (S.R ⊔ Algebra.adjoin k {u}) ⊔ Algebra.adjoin k {θ₁} :=
      (le_sup_right : _ ≤ (S.R ⊔ Algebra.adjoin k {u}) ⊔ _) (Algebra.self_mem_adjoin_singleton k θ₁)
    have hmon : ∀ (b : Fin S.r → ℤ) (c : ℤ),
        C3.HasMonomialDenominator ((S.R ⊔ Algebra.adjoin k {u}) ⊔ Algebra.adjoin k {θ₁}) (laurentMonomial S.x b * u ^ c) := fun b c =>
      MonomialChart.HasMonomialDenominator.mul (hasMonomialDenominator_laurentMonomial (fun i => hSA _ (S.x_mem i).1) hxM3 b) (hasMonomialDenominator_zpow huA huM3 c)
    refine (hC3D _ hC2D).of_hasMonomialDenominator ?_ ?_
    · refine sup_le (sup_le hS3 (Algebra.adjoin_le ?_)) (Algebra.adjoin_le ?_)
      · rintro z rfl; exact hu3
      · rintro z rfl; exact hθ₁3
    · refine hasMonomialDenominator_of_mem_sup C3 _ _ _ (hasMonomialDenominator_of_mem_sup C3 _ _ _ (hasMonomialDenominator_of_mem_adjoin C3 _ ?_) (hasMonomialDenominator_of_mem_adjoin C3 _ ?_))
        (hasMonomialDenominator_of_mem_adjoin C3 _ ?_)
      · rintro z (rfl | ⟨j | j | j, rfl⟩)
        · exact MonomialChart.HasMonomialDenominator.of_mem hθ₁A
        · obtain ⟨-, b, c, e⟩ := hx' j
          show C3.HasMonomialDenominator _ (x' j)
          rw [e]; exact hmon b c
        · exact MonomialChart.HasMonomialDenominator.of_mem (hSA _ (S.y_mem j).1)
        · exact MonomialChart.HasMonomialDenominator.of_mem (hSA _ (S.W_mem j))
      · intro z hz
        rw [Set.mem_singleton_iff.1 hz]
        obtain ⟨b, c, e⟩ := hζm
        have t := hmon b c
        rwa [← e] at t
      · rintro z rfl; exact MonomialChart.HasMonomialDenominator.of_mem (hSA _ hθS)
  have hμM3 : C3.IsMonomial (∏ i, x' i) := MonomialChart.IsMonomial.prod _ fun i _ => hC3M _ (hxS i).1
  obtain ⟨C4, h34, hQS, hM4, hFullContained, -, hD4⟩ := hR _ C3 {(∏ i, x' i) ^ N / ψ'.eval ζ} (by
    intro q hq; rw [Finset.mem_singleton.1 hq]; exact (hμM3.pow N).div hψ3)
  have hψ0 : ψ'.eval ζ ≠ 0 := hC2ψ.ne_zero
  have hQ1 : w ((∏ i, x' i) ^ N / ψ'.eval ζ) < 1 := by
    rw [map_div₀, map_pow]
    exact (div_lt_one (zero_lt_iff.2 ((w.ne_zero_iff).2 hψ0))).2 hN
  have hQR := (hQS _ (Finset.mem_singleton_self _)).2.1 hQ1.le
  have hS4 : S.R ≤ C4.R := hS3.trans h34
  have hx4 : ∀ i, C4.IsMonomial (S.x i) := fun i => hM4 _ (hxM3 i)
  have hu4 : u ∈ C4.R := h34 hu3
  have huM4 : C4.IsMonomial u := hM4 _ huM3
  have hθ₁4 : θ₁ ∈ C4.R := h34 hθ₁3
  have hθ4 : θ ∈ C4.R := h34 hθ3
  have htx0 : ∀ R : Subalgebra k Ω, S.R ≤ R → ∀ j, coordsWithX S 0 j ∈ R := by
    rintro R hSRR (j | j | j)
    · exact zero_mem R
    · exact hSRR (S.y_mem j).1
    · exact hSRR (S.W_mem j)
  have hfc : ∀ i, (specializeCoeffs G (coordsWithX S 0)).coeff i ∈ C4.R := coeff_specializeCoeffs_mem G _ _ (htx0 _ hS4)
  have hDm : (derivative (specializeCoeffs G (coordsWithX S 0))).eval θ₁ ∈ C4.R :=
    Desingularization.SemistableReduction.GoodCharts.MonomialDenominators.eval_mem_of_coeff_mem (coeff_derivative_mem hfc) hθ₁4
  have hHasse : ∀ i, 2 ≤ i →
      C4.IsMultipleOfFullMonomial ((θ - θ₁) ^ (i - 1) * (hasseDeriv i (specializeCoeffs G (coordsWithX S 0))).eval θ₁ /
        (derivative (specializeCoeffs G (coordsWithX S 0))).eval θ₁) ∧
      w ((θ - θ₁) ^ (i - 1) * (hasseDeriv i (specializeCoeffs G (coordsWithX S 0))).eval θ₁ /
        (derivative (specializeCoeffs G (coordsWithX S 0))).eval θ₁) < 1 := by
    intro i hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
    obtain ⟨r, hr3, hre⟩ := hθμ
    exact isMultipleOfFullMonomial_pow_succ_mul_div (sub_mem hθ4 hθ₁4) (Desingularization.SemistableReduction.GoodCharts.MonomialDenominators.eval_mem_of_coeff_mem (coeff_hasseDeriv_mem hfc _) hθ₁4) hDm hf1
      (h34 (hRp3 hr3)) (hFullContained _ hμF3) hre hθ j
  have hDen : ∀ f ∈ S.R ⊔ Algebra.adjoin k {u}, C4.HasMonomialDenominator (A ⊔ Algebra.adjoin k {u}) f := by
    refine hasMonomialDenominator_of_mem_sup C4 _ _ _ (fun f hf => MonomialChart.HasMonomialDenominator.of_localRing_le hS4 hx4 le_sup_left (hA.2 f hf))
      (hasMonomialDenominator_of_mem_adjoin C4 _ ?_)
    intro z hz
    rw [Set.mem_singleton_iff.1 hz]
    exact MonomialChart.HasMonomialDenominator.of_mem ((le_sup_right : _ ≤ A ⊔ _) (Algebra.self_mem_adjoin_singleton k u))
  obtain ⟨C, hCD, hCS, hCK, -⟩ := hD l K _ S u (A ⊔ Algebra.adjoin k {u}) (specializeCoeffs G (coordsWithX S 0)) θ θ₁ C4 Ψ hK hu
    hKK
    (sup_le (fun f hf => hlK (S.mem_field_of_mem_localRing (hA.1 hf)))
      (Algebra.adjoin_le (by intro z hz; rw [Set.mem_singleton_iff.1 hz]; exact huK)))
    (sup_le ((hA.1).trans hS4)
      (Algebra.adjoin_le (by intro z hz; rw [Set.mem_singleton_iff.1 hz]; exact hu4)))
    hDen (coeff_specializeCoeffs_mem G _ _ (htx0 _ le_sup_left))
    ((le_sup_left : _ ≤ _ ⊔ Algebra.adjoin k {u}) hθS) hf0 (hD4 _ hA2)
    (C4.isMonomial_of_valuation_eq_one hDm hf1) hHasse
    (fun b hb => ⟨hlK (hΨ b hb).1, MonomialChart.IsMonomial.of_localRing_le hS4 hx4 (hΨ b hb).2⟩)
  refine ⟨C, hCD, hCS, (hCK y hy).2.1 ?_, (hCK u huK).2.1 huM4, (hCK g hg).2.2 ?_⟩
  · obtain ⟨e, he, s, hs, he1, hye⟩ := hye
    have hs4 : s ∈ C4.R := h34 (hRp3 hs)
    have hψ4 : C4.IsMonomial (ψ'.eval ζ) := hM4 _ hψ3
    have hq : (ψ'.eval ζ + (∏ i, x' i) ^ N * s - ψ'.eval ζ) / ψ'.eval ζ =
        s * ((∏ i, x' i) ^ N / ψ'.eval ζ) := by
      rw [add_sub_cancel_left]; ring
    have hcl : C4.IsMonomial (ψ'.eval ζ + (∏ i, x' i) ^ N * s) := by
      refine hψ4.of_valuation_sub_div_lt_one ?_ ?_
      · rw [hq]; exact mul_mem hs4 hQR
      · rw [hq, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (C4.valuation_le_one hs4)) hQ1
    have hζ4 : C4.IsMonomial ζ := hM4 _ (hC3M _ hζM)
    rw [hye]
    exact ((C4.isMonomial_of_valuation_eq_one (hS4 he) he1).mul (((isMonomial_laurentMonomial hx4 a).mul (huM4.zpow n)).mul
      (hζ4.zpow m))).mul hcl
  · obtain ⟨s, hs, s', hs', hge⟩ := hge
    rw [hge, mul_comm (∏ i, x' i)]
    exact MonomialChart.IsMultipleOfFullMonomial.add (MonomialChart.IsMultipleOfFullMonomial.mul_left (h34 (hRp3 hs)) (hFullContained _ (hC3F _ hC2h)))
      (MonomialChart.IsMultipleOfFullMonomial.mul_left (h34 (hRp3 hs')) (hFullContained _ hμF3))

end Desingularization.SemistableReduction.GoodCharts
