import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.ExpansionDescent
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.AdjoinOrderAndDenominators
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HasseDerivatives.HasseDerivative
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ChartExpansion

open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ChartExpansion.Denominators Desingularization.SemistableReduction.RegularModels.ChartExpansion.HasseDerivativeSubring

theorem localUniformization_of_dvr {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    (_hw : ValuedFieldExtensions.trivialValuation k Ω w) (hUp : ValuationCharts.ChartAscent k Ω w) (hD : Descends k Ω w) (hR : IsRefinement k Ω w) :
    ExpansionDescentCondition k Ω w := by
  classical
  intro l l' K S θ θ₁ u ζ g G π' ϖ x0' x' ψ' Y h Rp hK hu _hr hStd Gt _hGtm _hGt hπ0 _hπ1 hprod hx0' hϖ0 hϖ1
    hl' hRp hf0 hθ hf1 hθμ hζ hx' hζm hzz hY hsm hg hge hOut A hA Ψ hΨ
  obtain ⟨hGm, hGB, -, hGθ, hGd, hSR⟩ := hStd
  have hu0 : u ≠ 0 := by rintro rfl; exact hu isAlgebraic_zero
  have hθS : θ ∈ S.R := by
    rw [hSR]; exact le_center _ ((le_sup_right : _ ≤ S.base ⊔ _) (Algebra.self_mem_adjoin_singleton _ θ))
  have hθ1 : w θ ≤ 1 := S.le_one hθS
  have hθ₁1 : w θ₁ ≤ 1 := by
    have e : θ₁ = θ - (θ - θ₁) := by ring
    rw [e]; exact (w.map_sub _ _).trans (max_le hθ1 hθ.le)
  have hx'0 : ∀ i, x' i ≠ 0 := fun i => by
    obtain ⟨-, γ, b, c, hγ, e⟩ := hx' i
    rw [e]; exact mul_ne_zero (mul_ne_zero ((_root_.map_ne_zero _).2 hγ) (monomial_ne_zero S.x_ne_zero b)) (zpow_ne_zero _ hu0)
  have hx00 : x0' ≠ 0 := by
    rintro rfl; rw [zero_mul] at hprod; exact hπ0 ((map_eq_zero _).1 hprod.symm)
  have hs1 : ∀ z ∈ insert θ₁ (Set.range (translatedParameter S x0' x')), w z ≤ 1 := by
    rintro z (rfl | ⟨o, rfl⟩)
    · exact hθ₁1
    · rcases o with _ | i | i | i
      · exact hx0'.le
      · exact (hx' i).1.le
      · exact (S.y_mem i).2.le
      · exact S.le_one (S.W_mem i)
  have hAff : IsAffine w l' (Algebra.adjoin (valuationRing k w) (insert θ₁ (Set.range (translatedParameter S x0' x')))) := by
    rw [hl']; exact isAffine_adjoin ((Set.finite_range _).insert _) hs1
  have hl'm : ∀ o, translatedParameter S x0' x' o ∈ l' := fun o => by
    rw [hl']; exact IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ ⟨o, rfl⟩)
  have hPsi : ∀ b ∈ insert x0' (Finset.univ.image x'), b ∈ l' ∧ b ≠ 0 := by
    intro b hb
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact ⟨hl'm none, hx00⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hb
      exact ⟨hl'm (some (Sum.inl i)), hx'0 i⟩
  obtain ⟨C2, ⟨hC2D, hC2S, hC2ψ, -⟩, hC2h⟩ := hOut h hsm _ rfl _ hAff _ hPsi
  have hA'R : ∀ f ∈ Algebra.adjoin (valuationRing k w) (insert θ₁ (Set.range (translatedParameter S x0' x'))), f ∈ C2.R :=
    fun f hf => hC2D.1 ((le_sup_left : _ ≤ _ ⊔ Algebra.adjoin (valuationRing k w) {ζ}) hf)
  have hθ₁R : θ₁ ∈ C2.R := hA'R _ (Algebra.subset_adjoin (Set.mem_insert _ _))
  have htxpR : ∀ o, translatedParameter S x0' x' o ∈ C2.R :=
    fun o => hA'R _ (Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨o, rfl⟩))
  have hζR : ζ ∈ C2.R := hC2D.1 ((le_sup_right : _ ≤ Algebra.adjoin (valuationRing k w) _ ⊔ _)
    (Algebra.self_mem_adjoin_singleton (valuationRing k w) ζ))
  have hζiR : ζ⁻¹ ∈ C2.R := C2.inv_mem hζR hζ
  have hζM : C2.monomial ζ := C2.isMonomial_unit hζR hζ
  have hxS : ∀ i, C2.HasCenterOn (x' i) := fun i =>
    hC2S _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hx0R : x0' ∈ C2.R := htxpR none
  have hx'R : ∀ i, x' i ∈ C2.R := fun i => htxpR (some (Sum.inl i))
  have hTp : PositiveTypeCondition (k := k) w x0' x' ≤ C2.R := by
    unfold PositiveTypeCondition
    exact Algebra.adjoin_le (by rintro z (rfl | ⟨i, rfl⟩); exacts [hx0R, hx'R i])
  have hmz : ∀ z ∈ insert S.x0 (insert u (Set.range S.x)), z ∈ C2.R ∧ C2.monomial z := by
    intro z hz
    obtain ⟨γ, α, β, hγ, rfl, g', hg', he⟩ := hzz z hz
    have hzb : C2.monomial (ζ ^ β) := hζM.zpow β
    refine ⟨?_, ((C2.isMonomial_const hγ).mul (monotone_monomial (fun i => (hxS i).1) α)).mul hzb⟩
    rw [he]
    exact mul_mem (mul_mem (ValuationSubringAdjoin.algebraMap_mem_of_le C2.R hϖ1.le) (hTp hg'))
      (hzb.mem_of_eq_one (by rw [map_zpow₀, hζ, one_zpow]))
  have hxC2 : ∀ i, S.x i ∈ C2.R ∧ C2.monomial (S.x i) := fun i =>
    hmz _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
  have huC2 := hmz u (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hx0C2 := hmz S.x0 (Set.mem_insert _ _)
  have htC2 : ∀ j, S.parameter j ∈ C2.R := by
    rintro (j | j | j)
    · exact (hxC2 j).1
    · exact htxpR (some (Sum.inr (Sum.inl j)))
    · exact htxpR (some (Sum.inr (Sum.inr j)))
  have hB0 : S.base ≤ C2.R := by
    show Algebra.adjoin (valuationRing k w) (insert S.x0 (Set.range S.parameter)) ≤ C2.R
    exact Algebra.adjoin_le (by rintro z (rfl | ⟨j, rfl⟩); exacts [hx0C2.1, htC2 j])
  have hH : henselRoot w C2.R G θ₁ θ := ⟨hGm, fun i => hB0 (hGB i), hθ₁R, hGθ, hGd, hθ⟩
  obtain ⟨C3, hC3R, -, -, -, -, hC3M, hC3F, hC3D⟩ := hUp _ _ C2 G θ₁ θ rfl hH
  have h23 : C2.R ≤ C3.R := by rw [hC3R]; exact le_sup_left.trans (le_center _)
  have hθ3 : θ ∈ C3.R := by
    rw [hC3R]
    exact le_center _ ((le_sup_right : _ ≤ C2.R ⊔ Algebra.adjoin (valuationRing k w) {θ})
      (Algebra.self_mem_adjoin_singleton (valuationRing k w) θ))
  have hS3 : S.R ≤ C3.R := by
    rw [hSR]
    exact center_le_ring C3 (sup_le (hB0.trans h23) (Algebra.adjoin_le (by rintro z rfl; exact hθ3)))
  have hRp3 : Rp ≤ C3.R := by
    rw [hRp]
    refine center_le_ring C3 (sup_le ?_ (Algebra.adjoin_le ?_))
    · unfold ZeroTypeCondition
      refine Algebra.adjoin_le ?_
      rintro z (rfl | rfl | rfl | ⟨j, rfl⟩)
      · exact h23 hζR
      · exact h23 hζiR
      · exact h23 hx0R
      · exact h23 (hx'R j)
    · rintro z (rfl | rfl | ⟨o, rfl⟩)
      · exact hθ3
      · exact h23 hθ₁R
      · rcases o with _ | j
        · exact h23 hx0C2.1
        · exact h23 (htC2 j)
  have hu3 : u ∈ C3.R := h23 huC2.1
  have huM3 : C3.monomial u := hC3M _ huC2.2
  have hxM3 : ∀ i, C3.monomial (S.x i) := fun i => hC3M _ (hxC2 i).2
  have hθ₁3 : θ₁ ∈ C3.R := h23 hθ₁R
  have hψ3 : ∀ P ∈ ψ', C3.monomial (P.eval ζ) := fun P hP => hC3M _ (hC2ψ P hP)
  have hKK : K ≤ (l' ⊔ k⟮ζ⟯) ⊔ k⟮θ⟯ := by
    rw [hK]
    refine sup_le ?_ (IntermediateField.adjoin_simple_le_iff.2 (C3.mem_field hu3))
    intro f hf
    obtain ⟨b, hb, c, hc, -, rfl⟩ := S.exists_div hf
    exact div_mem (C3.mem_field (hS3 hb)) (C3.mem_field (hS3 hc))
  have hlK : l ≤ K := by rw [hK]; exact le_sup_left
  have huK : u ∈ K := by
    rw [hK]; exact (le_sup_right : k⟮u⟯ ≤ l ⊔ k⟮u⟯) (IntermediateField.mem_adjoin_simple_self k u)
  have hA2 : C3.HasDenominatorsOver ((S.R ⊔ Algebra.adjoin (valuationRing k w) {u}) ⊔ Algebra.adjoin (valuationRing k w) {θ₁}) := by
    have hSA : ∀ f ∈ S.R, f ∈ (S.R ⊔ Algebra.adjoin (valuationRing k w) {u}) ⊔ Algebra.adjoin (valuationRing k w) {θ₁} :=
      fun f hf => (le_sup_left : _ ≤ _ ⊔ Algebra.adjoin (valuationRing k w) {θ₁})
        ((le_sup_left : _ ≤ _ ⊔ Algebra.adjoin (valuationRing k w) {u}) hf)
    have huA : u ∈ (S.R ⊔ Algebra.adjoin (valuationRing k w) {u}) ⊔ Algebra.adjoin (valuationRing k w) {θ₁} :=
      (le_sup_left : _ ≤ _ ⊔ Algebra.adjoin (valuationRing k w) {θ₁})
        ((le_sup_right : _ ≤ S.R ⊔ _) (Algebra.self_mem_adjoin_singleton (valuationRing k w) u))
    have hθ₁A : θ₁ ∈ (S.R ⊔ Algebra.adjoin (valuationRing k w) {u}) ⊔ Algebra.adjoin (valuationRing k w) {θ₁} :=
      (le_sup_right : _ ≤ (S.R ⊔ Algebra.adjoin (valuationRing k w) {u}) ⊔ _) (Algebra.self_mem_adjoin_singleton (valuationRing k w) θ₁)
    have hmon : ∀ (γ : k) (b : Fin S.r → ℤ) (c : ℤ),
        C3.HasDenominatorsIn ((S.R ⊔ Algebra.adjoin (valuationRing k w) {u}) ⊔ Algebra.adjoin (valuationRing k w) {θ₁})
          (algebraMap k Ω γ * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial S.x b * u ^ c) := fun γ b c =>
      MonomialChart.HasDenominatorsIn.mul (MonomialChart.HasDenominatorsIn.mul (const_mem _ γ) (Desingularization.SemistableReduction.RegularModels.ChartExpansion.HasseDerivativeSubring.monomial_mem (fun i => hSA _ (S.x_mem i).1) hxM3 b))
        (Desingularization.SemistableReduction.RegularModels.ChartExpansion.HasseDerivativeSubring.zpow_mem huA huM3 c)
    have hx'D : ∀ j, C3.HasDenominatorsIn ((S.R ⊔ Algebra.adjoin (valuationRing k w) {u}) ⊔ Algebra.adjoin (valuationRing k w) {θ₁}) (x' j) := by
      intro j
      obtain ⟨-, γ, b, c, -, e⟩ := hx' j
      rw [e]; exact hmon γ b c
    have hx0D : C3.HasDenominatorsIn ((S.R ⊔ Algebra.adjoin (valuationRing k w) {u}) ⊔ Algebra.adjoin (valuationRing k w) {θ₁}) x0' := by
      have hp0 : ∏ i, x' i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hx'0 i
      have e : x0' = algebraMap k Ω π' / ∏ i, x' i := eq_div_of_mul_eq hp0 hprod
      obtain ⟨D, -, hD⟩ := MonomialChart.exists_denominatorAlgebra C3 ((S.R ⊔ Algebra.adjoin (valuationRing k w) {u}) ⊔ Algebra.adjoin (valuationRing k w) {θ₁})
      rw [e]
      exact MonomialChart.HasDenominatorsIn.div (const_mem _ π') ((hD _).1 (prod_mem fun i _ => (hD _).2 (hx'D i)))
        (MonomialChart.monomial.prod _ fun i _ => hC3M _ (hxS i).1)
    refine (hC3D _ hC2D).of_hasDenominatorIn ?_ ?_
    · refine sup_le (sup_le hS3 (Algebra.adjoin_le ?_)) (Algebra.adjoin_le ?_)
      · rintro z rfl; exact hu3
      · rintro z rfl; exact hθ₁3
    · refine hasDenominatorIn_sup C3 _ _ _ (hasDenominatorIn_sup C3 _ _ _ (hasDenominatorIn_adjoin C3 _ ?_) (hasDenominatorIn_adjoin C3 _ ?_))
        (hasDenominatorIn_adjoin C3 _ ?_)
      · rintro z (rfl | ⟨o, rfl⟩)
        · exact MonomialChart.HasDenominatorsIn.of_mem hθ₁A
        · rcases o with _ | j | j | j
          · exact hx0D
          · exact hx'D j
          · exact MonomialChart.HasDenominatorsIn.of_mem (hSA _ (S.y_mem j).1)
          · exact MonomialChart.HasDenominatorsIn.of_mem (hSA _ (S.W_mem j))
      · intro z hz
        rw [Set.mem_singleton_iff.1 hz]
        obtain ⟨γ, b, c, -, e⟩ := hζm
        have t := hmon γ b c
        rwa [← e] at t
      · rintro z rfl; exact MonomialChart.HasDenominatorsIn.of_mem (hSA _ hθS)
  choose hyK Py hPy Ny ey hey sy hsy γy ay ny my hγy hey1 hyeq hNy using hY
  let Q : Finset Ω := Y.attach.image fun y => algebraMap k Ω ϖ ^ Ny y.1 y.2 / (Py y.1 y.2).eval ζ
  have hQm : ∀ q ∈ Q, C3.monomial q := by
    intro q hq
    obtain ⟨⟨y, hy⟩, -, rfl⟩ := Finset.mem_image.1 hq
    exact ((C3.isMonomial_const hϖ0).pow _).div (hψ3 _ (hPy y hy))
  obtain ⟨C4, h34, hQS, hM4, hFullContained, -, hD4, -⟩ := hR _ C3 Q hQm 0 zero_lt_one
  have hS4 : S.R ≤ C4.R := hS3.trans h34
  have hx4 : ∀ i, C4.monomial (S.x i) := fun i => hM4 _ (hxM3 i)
  have hu4 : u ∈ C4.R := h34 hu3
  have huM4 : C4.monomial u := hM4 _ huM3
  have hθ₁4 : θ₁ ∈ C4.R := h34 hθ₁3
  have hθ4 : θ ∈ C4.R := h34 hθ3
  have htx0 : ∀ R : Subalgebra (valuationRing k w) Ω, S.R ≤ R → ∀ o, translatedParameter S 0 0 o ∈ R := by
    rintro R hSRR (_ | j | j | j)
    · exact zero_mem R
    · exact zero_mem R
    · exact hSRR (S.y_mem j).1
    · exact hSRR (S.W_mem j)
  have hfc : ∀ i, (specialization Gt (translatedParameter S 0 0)).coeff i ∈ C4.R := coeff_mem_of_spec Gt _ _ (htx0 _ hS4)
  have hDm : (derivative (specialization Gt (translatedParameter S 0 0))).eval θ₁ ∈ C4.R :=
    eval_mem_sub (coeff_derivative_mem_sub hfc) hθ₁4
  have hμF : C4.IsContainedInFull (algebraMap k Ω ϖ) := ⟨ϖ, hϖ1, 1, C4.R.one_mem, (mul_one _).symm⟩
  have hHasse : ∀ i, 2 ≤ i →
      C4.IsContainedInFull ((θ - θ₁) ^ (i - 1) * (hasseDeriv i (specialization Gt (translatedParameter S 0 0))).eval θ₁ /
        (derivative (specialization Gt (translatedParameter S 0 0))).eval θ₁) ∧
      w ((θ - θ₁) ^ (i - 1) * (hasseDeriv i (specialization Gt (translatedParameter S 0 0))).eval θ₁ /
        (derivative (specialization Gt (translatedParameter S 0 0))).eval θ₁) < 1 := by
    intro i hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
    obtain ⟨r, hr3, hre⟩ := hθμ
    exact hasseDeriv_mem_sub (sub_mem hθ4 hθ₁4) (eval_mem_sub (coeff_hasseDeriv_mem_sub hfc _) hθ₁4) hDm hf1
      (h34 (hRp3 hr3)) hμF hre hθ j
  have hDen : ∀ f ∈ S.R ⊔ Algebra.adjoin (valuationRing k w) {u}, C4.HasDenominatorsIn (A ⊔ Algebra.adjoin (valuationRing k w) {u}) f := by
    refine hasDenominatorIn_sup C4 _ _ _ (fun f hf => MonomialChart.HasDenominatorsIn.of_le hS4 hx4 le_sup_left (hA.2 f hf))
      (hasDenominatorIn_adjoin C4 _ ?_)
    intro z hz
    rw [Set.mem_singleton_iff.1 hz]
    exact MonomialChart.HasDenominatorsIn.of_mem ((le_sup_right : _ ≤ A ⊔ _) (Algebra.self_mem_adjoin_singleton (valuationRing k w) u))
  have hAK : A ⊔ Algebra.adjoin (valuationRing k w) {u} ≤ K.toSubalgebra.restrictScalars (valuationRing k w) :=
    sup_le (fun f hf => hlK (S.mem_field (hA.1 hf)))
      (Algebra.adjoin_le (by intro z hz; rw [Set.mem_singleton_iff.1 hz]; exact huK))
  obtain ⟨C, hCD, hCS, hCK, -⟩ := hD l K _ S u (A ⊔ Algebra.adjoin (valuationRing k w) {u}) (specialization Gt (translatedParameter S 0 0)) θ θ₁ C4 Ψ
    hK hu hKK (fun f hf => hAK hf)
    (sup_le ((hA.1).trans hS4)
      (Algebra.adjoin_le (by intro z hz; rw [Set.mem_singleton_iff.1 hz]; exact hu4)))
    hDen (coeff_mem_of_spec Gt _ _ (htx0 _ le_sup_left))
    ((le_sup_left : _ ≤ _ ⊔ Algebra.adjoin (valuationRing k w) {u}) hθS) hf0 (hD4 _ hA2)
    (C4.isMonomial_unit hDm hf1) hHasse
    (fun b hb => ⟨hlK (hΨ b hb).1, MonomialChart.monomial.of_le hS4 hx4 (hΨ b hb).2⟩)
  have hζ4 : C4.monomial ζ := hM4 _ (hC3M _ hζM)
  have hY4 : ∀ y (hy : y ∈ Y), C4.monomial y := by
    intro y hy
    have hs4 : sy y hy ∈ C4.R := h34 (hRp3 (hsy y hy))
    have hψ4 : C4.monomial ((Py y hy).eval ζ) := hM4 _ (hψ3 _ (hPy y hy))
    have hψ0 : (Py y hy).eval ζ ≠ 0 := hψ4.ne_zero
    have hQ1 : w (algebraMap k Ω ϖ ^ Ny y hy / (Py y hy).eval ζ) < 1 := by
      rw [map_div₀, map_pow]
      exact (div_lt_one (zero_lt_iff.2 ((w.ne_zero_iff).2 hψ0))).2 (hNy y hy)
    have hQR := (hQS _ (Finset.mem_image.2 ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩)).2.1 hQ1.le
    have hq : ((Py y hy).eval ζ + algebraMap k Ω ϖ ^ Ny y hy * sy y hy - (Py y hy).eval ζ) / (Py y hy).eval ζ =
        sy y hy * (algebraMap k Ω ϖ ^ Ny y hy / (Py y hy).eval ζ) := by
      rw [add_sub_cancel_left]; ring
    have hcl : C4.monomial ((Py y hy).eval ζ + algebraMap k Ω ϖ ^ Ny y hy * sy y hy) := by
      refine hψ4.of_close ?_ ?_
      · rw [hq]; exact mul_mem hs4 hQR
      · rw [hq, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (C4.le_one hs4)) hQ1
    rw [hyeq y hy]
    exact ((C4.isMonomial_unit (hS4 (hey y hy)) (hey1 y hy)).mul ((((C4.isMonomial_const (hγy y hy)).mul
      (monotone_monomial hx4 _)).mul (huM4.zpow _)).mul (hζ4.zpow _))).mul hcl
  refine ⟨C, hCD, hCS, fun y hy => (hCK y (hyK y hy)).2.1 (hY4 y hy), (hCK u huK).2.1 huM4, (hCK g hg).2.2 ?_⟩
  obtain ⟨s, hs, s', hs', hge⟩ := hge
  rw [hge]
  exact MonomialChart.IsContainedInFull.add (MonomialChart.IsContainedInFull.mul_left (h34 (hRp3 hs)) (hFullContained _ (hC3F _ hC2h)))
    ⟨ϖ, hϖ1, s', h34 (hRp3 hs'), rfl⟩

end Desingularization.SemistableReduction.RegularModels.ChartExpansion
