import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.Charts.AdjoinChart
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.CountableValuedDensity.AlgClosedCountableValued
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuationCharts
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

namespace AdjoinChart
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem monomial_mem_field {ι : Type} [Fintype ι] {u : ι → Ω} (F : IntermediateField k Ω) (hu : ∀ i, u i ∈ F)
    (a : ι → ℤ) : Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial u a ∈ F :=
  prod_mem fun i _ => zpow_mem (hu i) _

theorem zpow_mem_sub {R : Subalgebra (valuationRing k w) Ω} {e : Ω} (he : e ∈ R) (hi : e⁻¹ ∈ R) (n : ℤ) : e ^ n ∈ R := by
  rcases n with n | n
  · rw [Int.ofNat_eq_natCast, zpow_natCast]; exact pow_mem he _
  · rw [zpow_negSucc, ← inv_pow]; exact pow_mem hi _

theorem monomial_cast {r r' : ℕ} (h : r = r') (x : Fin r' → Ω) (a : Fin r' → ℤ) :
    Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial (fun i : Fin r => x (Fin.cast h i)) (fun i => a (Fin.cast h i)) = Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x a := by
  subst h; rfl

theorem denominator_const {K : IntermediateField k Ω} {C : MonomialChart w K} {A : Subalgebra (valuationRing k w) Ω} {c : k} (hc : c ≠ 0) :
    C.HasDenominatorsIn A (algebraMap k Ω c) := by
  by_cases h1 : w (algebraMap k Ω c) ≤ 1
  · exact MonomialChart.HasDenominatorsIn.of_mem (Desingularization.SemistableReduction.RegularModels.LocalUniformization.ValuationSubringAdjoin.algebraMap_mem_of_le A h1)
  · refine ⟨algebraMap k Ω c⁻¹, Desingularization.SemistableReduction.RegularModels.LocalUniformization.ValuationSubringAdjoin.algebraMap_mem_of_le A ?_, C.isMonomial_const (inv_ne_zero hc), ?_⟩
    · rw [map_inv₀, map_inv₀]; exact inv_le_one_of_one_le₀ (not_le.1 h1).le
    · rw [← map_mul, mul_inv_cancel₀ hc, map_one]; exact one_mem _

end AdjoinChart
open Desingularization.SemistableReduction.RegularModels.ValuationCharts.AdjoinChart

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem exists_toric_adjoin_chart [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] [IsAlgClosed Ω] (hw : ValuedFieldExtensions.trivialValuation k Ω w)
    (hA : IsAbhyankar k Ω w) (hR : ResidueFieldDichotomy k Ω w) (hE : IsAlgebraicValuationExtension k Ω w) (hP : PerronMultiplicative k Ω w) :
    ToricAdjacentChart k Ω w := by
  classical
  intro l C U hU htr hS Λ hΛ
  have hG := isAlgClosedNontrivialCountableValued_of_chart hw C
  set u : Option (Fin C.r) → Ω := fun o => Option.elim o U C.x with hu
  have hU0 : U ≠ 0 := fun h => htr (h ▸ isAlgebraic_zero)
  have hmonu : ∀ a : Option (Fin C.r) → ℤ, Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial u a = Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial C.x (fun i => a (some i)) * U ^ a none :=
    fun a => Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.CountableValuedDensity.mono U C.x a
  have hK := essFiniteType_sup C hU.le
  set F : IntermediateField k Ω := l ⊔ k⟮U⟯ with hF
  have hxF : ∀ i, C.x i ∈ F := fun i => (le_sup_left : l ≤ l ⊔ k⟮U⟯) (C.mem_field (C.x_mem i).1)
  have hUF : U ∈ F := (le_sup_right : k⟮U⟯ ≤ l ⊔ k⟮U⟯) (mem_adjoin_simple_self k U)
  have hrk : ∀ (m : ℕ) (z : Fin m → Ω), (∀ j, z j ∈ F) → IsValueIndependent k w z → m ≤ C.r := fun m z hz hz' => by
    have := le_rationalRank hw hA hK hz hz'
    rw [← hS.1, ← C.r_eq] at this; exact this
  have hx0eq : C.x0 = algebraMap k Ω C.π * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial C.x (fun _ => -1) * U ^ (0 : ℤ) := by
    have hp : ∏ i, C.x i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => C.x_ne_zero i
    rw [zpow_zero, mul_one, ← C.prod_eq, Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial]
    simp only [zpow_neg, zpow_one]
    rw [Finset.prod_inv_distrib, mul_assoc, mul_inv_cancel₀ hp, mul_one]
  have hxeq : ∀ i, C.x i = algebraMap k Ω 1 * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial C.x (Pi.single i 1) * U ^ (0 : ℤ) := fun i => by
    rw [map_one, one_mul, zpow_zero, mul_one, monomial_single]
  have hueq : U = algebraMap k Ω 1 * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial C.x 0 * U ^ (1 : ℤ) := by
    rw [map_one, one_mul, monomial_zero, one_mul, zpow_one]
  set Λc : Finset (k × (Fin C.r → ℤ) × ℤ) := Λ.image (fun m => (m.1, fun i => m.2 (some i), m.2 none)) ∪
    (({(C.π, fun _ => -1, 0)} ∪ Finset.univ.image (fun i => ((1 : k), Pi.single i 1, (0 : ℤ)))) ∪
      {((1 : k), 0, 1)}) with hΛcdef
  have memΛ : ∀ m ∈ Λ, (m.1, (fun i => m.2 (some i)), m.2 none) ∈ Λc := fun m hm =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ hm)
  have memx0 : (C.π, (fun _ => -1 : Fin C.r → ℤ), (0 : ℤ)) ∈ Λc := Finset.mem_union_right _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _)))
  have memx : ∀ i, ((1 : k), (Pi.single i 1 : Fin C.r → ℤ), (0 : ℤ)) ∈ Λc := fun i => Finset.mem_union_right _
    (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  have memU : ((1 : k), (0 : Fin C.r → ℤ), (1 : ℤ)) ∈ Λc :=
    Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  have hΛc : ∀ m ∈ Λc, m.1 ≠ 0 ∧ w (algebraMap k Ω m.1 * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial C.x m.2.1 * U ^ m.2.2) < 1 := by
    intro m hm
    rcases Finset.mem_union.1 hm with hm | hm
    · obtain ⟨m0, hm0, rfl⟩ := Finset.mem_image.1 hm
      refine ⟨(hΛ m0 hm0).1, ?_⟩
      show w (algebraMap k Ω m0.1 * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial C.x (fun i => m0.2 (some i)) * U ^ m0.2 none) < 1
      rw [mul_assoc, ← hmonu m0.2]; exact (hΛ m0 hm0).2
    · rcases Finset.mem_union.1 hm with hm | hm
      · rcases Finset.mem_union.1 hm with hm | hm
        · rw [Finset.mem_singleton] at hm; subst hm
          refine ⟨C.pi_ne, ?_⟩
          show w (algebraMap k Ω C.π * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial C.x (fun _ => -1) * U ^ (0 : ℤ)) < 1
          rw [← hx0eq]; exact C.x0_mem.2
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hm
          refine ⟨one_ne_zero, ?_⟩
          show w (algebraMap k Ω 1 * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial C.x (Pi.single i 1) * U ^ (0 : ℤ)) < 1
          rw [← hxeq]; exact (C.x_mem i).2
      · rw [Finset.mem_singleton] at hm; subst hm
        refine ⟨one_ne_zero, ?_⟩
        show w (algebraMap k Ω 1 * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial C.x 0 * U ^ (1 : ℤ)) < 1
        rw [← hueq]; exact hU
  obtain ⟨e, ν, γ, π', ϖ, x0', x', ζ, he, hγ, hζe, hζw, hπ', hπ1, hprod, hx0', hϖ, hϖ1, hx', hVI, hdec, hΛcl⟩ :=
    Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.CountableValuedDensity.of_isAlgClosedNontrivialCountableValued hG hP C.valIndep hU0 F hxF hUF hrk Λc hΛc
  have hprodne : ∏ j, x' j ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hprod; exact hπ' ((_root_.map_eq_zero (algebraMap k Ω)).1 hprod.symm)
  have hx'F : ∀ j, x' j ∈ F := fun j => by
    obtain ⟨-, γ', a, n, -, hj⟩ := hx' j
    rw [hj]
    exact mul_mem (mul_mem (IntermediateField.algebraMap_mem _ _) (monomial_mem_field _ hxF a)) (zpow_mem hUF _)
  have hmonne : Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial C.x ν ≠ 0 := monomial_ne_zero (fun i => C.x_ne_zero i) ν
  have hγ' : algebraMap k Ω γ ≠ 0 := (_root_.map_ne_zero _).2 hγ
  have hζF : ζ ∈ F := by
    rw [hζe]
    exact div_mem (pow_mem hUF _) (mul_mem (IntermediateField.algebraMap_mem _ _) (monomial_mem_field _ hxF ν))
  set nζ : Option (Fin C.r) → ℤ := fun o => Option.elim o (e : ℤ) (fun i => -ν i) with hnζ
  have hζmon : ζ = algebraMap k Ω γ⁻¹ * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial u nζ := by
    have h1 : Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial C.x (fun i => nζ (some i)) = (Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial C.x ν)⁻¹ := by rw [← Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial_neg] <;> rfl
    have h2 : nζ none = (e : ℤ) := rfl
    rw [hmonu, h1, h2, zpow_natCast, hζe, map_inv₀]
    first | (field_simp; done) | (field_simp; ring)
  obtain ⟨h, hh⟩ := exists_minimal_residue hw hA hR C hK hS.2 le_sup_left hζF hζw.le
  set s : Finset Ω := insert x0' (Finset.univ.image x') with hs
  have hs_coe : (s : Set Ω) = insert x0' (Set.range x') := by simp [s]
  set R' := center w (C.R ⊔ Algebra.adjoin (valuationRing k w) (insert ζ (s : Set Ω))) with hR'
  have hCR : C.R ≤ R' := le_sup_left.trans (le_center _)
  have hadjR : ∀ z ∈ insert ζ (s : Set Ω), z ∈ R' := fun z hz =>
    le_center _ ((le_sup_right : Algebra.adjoin (valuationRing k w) _ ≤ _) (Algebra.subset_adjoin hz))
  have hζR : ζ ∈ R' := hadjR _ (Set.mem_insert _ _)
  have hx0R : x0' ∈ R' := hadjR _ (Set.mem_insert_of_mem _ (by rw [hs_coe]; exact Set.mem_insert _ _))
  have hx'R : ∀ j, x' j ∈ R' := fun j =>
    hadjR _ (Set.mem_insert_of_mem _ (by rw [hs_coe]; exact Set.mem_insert_of_mem _ ⟨j, rfl⟩))
  have hζpow : ∀ n : ℤ, ζ ^ n ∈ R' := zpow_mem_sub hζR (inv_mem_center hζR hζw)
  have hTpR : Desingularization.SemistableReduction.RegularModels.ChartExpansion.PositiveTypeCondition (k := k) w x0' x' ≤ R' := Algebra.adjoin_le fun z hz => by
    rcases hz with rfl | ⟨j, rfl⟩
    · exact hx0R
    · exact hx'R j
  have hfullz : ∀ m ∈ Λc, ∃ g ∈ R', algebraMap k Ω m.1 * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial C.x m.2.1 * U ^ m.2.2 = algebraMap k Ω ϖ * g := by
    intro m hm
    obtain ⟨γ', α, β, -, h2, g, hg, hg'⟩ := hΛcl m hm
    exact ⟨g * ζ ^ β, mul_mem (hTpR hg) (hζpow β), by rw [h2, hg', mul_assoc]⟩
  have inIdC_of : ∀ {ι : Type} [Fintype ι] (z : ι → Ω) {f : Ω}, (∃ g ∈ R', f = algebraMap k Ω ϖ * g) →
      initialIdealCenter R' z f := by
    intro ι _ z f hf
    obtain ⟨g, hg, hfg⟩ := hf
    exact ⟨ϖ, g, 0, hϖ1, hg, fun _ => zero_mem _, by rw [hfg]; simp⟩
  have hfx0 : ∃ g ∈ R', C.x0 = algebraMap k Ω ϖ * g := by
    obtain ⟨g, hg, hgeq⟩ := hfullz _ memx0; exact ⟨g, hg, hx0eq.trans hgeq⟩
  have hfx : ∀ i, ∃ g ∈ R', C.x i = algebraMap k Ω ϖ * g := fun i => by
    obtain ⟨g, hg, hgeq⟩ := hfullz _ (memx i); exact ⟨g, hg, (hxeq i).trans hgeq⟩
  have hfU : ∃ g ∈ R', U = algebraMap k Ω ϖ * g := by
    obtain ⟨g, hg, hgeq⟩ := hfullz _ memU; exact ⟨g, hg, hueq.trans hgeq⟩
  have hK'eq : (l ⊔ k⟮U⟯ : IntermediateField k Ω) = l ⊔ IntermediateField.adjoin k (insert ζ (s : Set Ω)) := by
    apply le_antisymm
    · refine sup_le le_sup_left (IntermediateField.adjoin_simple_le_iff.2 ?_)
      obtain ⟨γ', α, β, -, h2, -⟩ := hΛcl _ memU
      have hin : ∀ z ∈ insert ζ (s : Set Ω), z ∈ (l ⊔ IntermediateField.adjoin k (insert ζ (s : Set Ω)) :
          IntermediateField k Ω) := fun z hz =>
        (le_sup_right : IntermediateField.adjoin k _ ≤ _) (IntermediateField.subset_adjoin k _ hz)
      rw [hueq.trans h2]
      refine mul_mem (mul_mem (IntermediateField.algebraMap_mem _ _) (monomial_mem_field _ (fun j => hin _ ?_) _))
        (zpow_mem (hin _ (Set.mem_insert _ _)) _)
      exact Set.mem_insert_of_mem _ (by rw [hs_coe]; exact Set.mem_insert_of_mem _ ⟨j, rfl⟩)
    · refine sup_le le_sup_left (IntermediateField.adjoin_le_iff.2 ?_)
      intro z hz
      rw [hs_coe] at hz
      rcases hz with rfl | rfl | ⟨j, rfl⟩
      · exact hζF
      · rw [eq_div_of_mul_eq hprodne hprod]
        exact div_mem (IntermediateField.algebraMap_mem _ _) (prod_mem fun j _ => hx'F j)
      · exact hx'F j
  set y' := Fin.snoc (α := fun _ => Ω) C.y (h.eval ζ) with hy'
  have hhR : h.eval ζ ∈ R' := eval_mem (fun i => hCR (hh.2.1 i)) hζR
  obtain ⟨C', hC'R, hC'xy, hC'pi⟩ := hE l (l ⊔ k⟮U⟯) C s ζ h C.r (C.c + 1) π' x0' x' y' R' hK'eq rfl hζw.le
    (fun a ha => by
      rw [← Finset.mem_coe, hs_coe] at ha
      rcases ha with rfl | ⟨j, rfl⟩
      · exact hx0'.le
      · exact (hx' j).1.le)
    hπ' hπ1 hprod ⟨hx0R, hx0'⟩ (fun i => ⟨hx'R i, (hx' i).1⟩)
    (fun j => by
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa [y'] using ⟨hhR, hh.2.2.1⟩
      · simpa [y'] using ⟨hCR (C.y_mem j).1, (C.y_mem j).2⟩)
    (fun a ha => by
      rw [← Finset.mem_coe, hs_coe] at ha
      rcases ha with ha | ⟨j, rfl⟩
      · rw [ha]; exact initialIdealCenter.generator (R := R') (z := initialGenerators x0' x' y') (Sum.inl ())
      · exact initialIdealCenter.generator (R := R') (z := initialGenerators x0' x' y') (Sum.inr (Sum.inl j)))
    (fun i => by
      rcases i with i | i | j
      · exact inIdC_of _ hfx0
      · exact inIdC_of _ (hfx i)
      · have := initialIdealCenter.generator (R := R') (z := initialGenerators x0' x' y') (Sum.inr (Sum.inr j.castSucc))
        simpa [y', initialGenerators, MonomialChart.baseCoordinatesXY, MonomialChart.coordinatesXY] using this)
    hh
    (by have := initialIdealCenter.generator (R := R') (z := initialGenerators x0' x' y') (Sum.inr (Sum.inr (Fin.last _)))
        simpa [y', initialGenerators] using this)
    hVI (C.r_eq.trans hS.1) (C.s_eq.trans hS.2)
    (by rw [trdeg_sup_of_transcendental htr, ← C.dim_eq]; push_cast; ring)
  have hC'x : C'.x = fun i => x' (Fin.cast hC'xy.1 i) := funext fun i => hC'xy.2.2.1 i
  have hdecC' : ∀ a, ∃ (γ' : k) (α : Fin C'.r → ℤ) (β : ℤ), γ' ≠ 0 ∧
      Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial u a = algebraMap k Ω γ' * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial C'.x α * ζ ^ β := fun a => by
    obtain ⟨γ', α, β, h1, h2, -⟩ := hdec (fun i => a (some i)) (a none)
    exact ⟨γ', fun i => α (Fin.cast hC'xy.1 i), β, h1, by rw [hmonu, h2, hC'x, monomial_cast hC'xy.1 x' α]⟩
  have hmono : ∀ a, C'.monomial (Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial u a) := fun a => by
    obtain ⟨γ', α, β, h1, h2⟩ := hdecC' a
    exact ⟨γ', h1, ζ ^ β, by rw [hC'R]; exact hζpow β, by rw [map_zpow₀, hζw, one_zpow], α,
      by rw [h2, Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial]; ring⟩
  have hmonox' : ∀ j, C'.monomial (x' j) := fun j => by
    obtain ⟨-, γ', a, n, hγ'', hj⟩ := hx' j
    have := (C'.isMonomial_const hγ'').mul (hmono (fun o => Option.elim o n a))
    rw [hmonu] at this
    rw [hj, mul_assoc]; exact this
  have hinF : ∀ {f : Ω}, (∃ g ∈ R', f = algebraMap k Ω ϖ * g) → C'.IsContainedInFull f := by
    intro f hf
    obtain ⟨g, hg, hfg⟩ := hf
    exact ⟨ϖ, hϖ1, g, by rw [hC'R]; exact hg, hfg⟩
  refine ⟨C', ζ, γ⁻¹, h, nζ, inv_ne_zero hγ, hζmon, hζw, hh, fun i => ?_,
    ⟨rfl, hC'xy.2.1, fun i => rfl, hC'xy.2.2.2⟩, ?_, hdecC', fun m hm => ?_, hinF hfU, hinF hfx0,
    fun i => hinF (hfx i), fun A hA' => ?_⟩
  · obtain ⟨-, γ', a, n, hγ'', hj⟩ := hx' (Fin.cast hC'xy.1 i)
    refine ⟨γ', fun o => Option.elim o n a, hγ'', ?_⟩
    rw [hC'xy.2.2.1 i, hj, mul_assoc, hmonu] <;> rfl
  · rw [hC'R, hC'xy.range_x.1, hC'pi.2, ← hs_coe]
  · obtain ⟨g, hg, hgeq⟩ := hfullz _ (memΛ m hm)
    refine hinF ⟨g, hg, ?_⟩
    rw [hmonu, ← mul_assoc]; exact hgeq
  · refine C'.hasDenominatorOver_of_mem_center (B := C.R ⊔ Algebra.adjoin (valuationRing k w) (insert ζ (s : Set Ω))) hC'R ?_ ?_
    · obtain ⟨g, hg, hgeq⟩ := hfU
      have hUR : U ∈ R' := by rw [hgeq]; exact mul_mem (Desingularization.SemistableReduction.RegularModels.LocalUniformization.ValuationSubringAdjoin.algebraMap_mem_of_le _ hϖ1.le) hg
      rw [hC'R]; exact sup_le (hA'.1.trans hCR) (Algebra.adjoin_le (Set.singleton_subset_iff.2 hUR))
    · obtain ⟨D, hAD, hD⟩ := C'.exists_denominatorAlgebra (A ⊔ Algebra.adjoin (valuationRing k w) {U})
      have humono : ∀ o, C'.monomial (u o) := fun o => by
        have := hmono (Pi.single o 1); rwa [monomial_single] at this
      have hCD : ∀ f ∈ C.R, f ∈ D := fun f hf => (hD f).2
        (MonomialChart.HasDenominatorsIn.of_le (C := C) (hC'R ▸ hCR) (fun i => humono (some i)) le_sup_left (hA'.2 f hf))
      have huD : ∀ o, u o ∈ D := fun o => by
        cases o
        · exact hAD ((le_sup_right : Algebra.adjoin (valuationRing k w) {U} ≤ _) (Algebra.subset_adjoin rfl))
        · exact hCD _ (C.x_mem _).1
      have hzp : ∀ o (n : ℤ), u o ^ n ∈ D := by
        intro o n
        rcases n with n | n
        · rw [Int.ofNat_eq_natCast, zpow_natCast]; exact pow_mem (huD o) _
        · rw [zpow_negSucc, inv_eq_one_div]
          exact (hD _).2 (MonomialChart.HasDenominatorsIn.div (MonomialChart.HasDenominatorsIn.of_mem (one_mem _))
            ((hD _).1 (pow_mem (huD o) _)) ((humono o).pow _))
      have hmonD : ∀ a, Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial u a ∈ D := fun a => prod_mem fun o _ => hzp o (a o)
      have hconstD : ∀ c : k, c ≠ 0 → ∀ f ∈ D, algebraMap k Ω c * f ∈ D := fun c hc f hf =>
        (hD _).2 (MonomialChart.HasDenominatorsIn.mul (denominator_const hc) ((hD f).1 hf))
      have hx'D : ∀ j, x' j ∈ D := fun j => by
        obtain ⟨-, γ', a, n, hγ'', hj⟩ := hx' j
        have := hmonD (fun o => Option.elim o n a)
        rw [hmonu] at this
        rw [hj, mul_assoc]; exact hconstD γ' hγ'' _ this
      have hζD : ζ ∈ D := by rw [hζmon]; exact hconstD _ (inv_ne_zero hγ) _ (hmonD _)
      have hx0D : x0' ∈ D := by
        rw [eq_div_of_mul_eq hprodne hprod]
        exact (hD _).2 (MonomialChart.HasDenominatorsIn.div (MonomialChart.HasDenominatorsIn.of_mem (Desingularization.SemistableReduction.RegularModels.LocalUniformization.ValuationSubringAdjoin.algebraMap_mem_of_le _ hπ1.le))
          ((hD _).1 (prod_mem fun j _ => hx'D j)) (MonomialChart.monomial.prod (C := C') Finset.univ fun j _ => hmonox' j))
      have hle : C.R ⊔ Algebra.adjoin (valuationRing k w) (insert ζ (s : Set Ω)) ≤ D := by
        refine sup_le hCD (Algebra.adjoin_le ?_)
        intro z hz
        rw [Set.mem_insert_iff, hs_coe] at hz
        rcases hz with rfl | rfl | ⟨j, rfl⟩
        · exact hζD
        · exact hx0D
        · exact hx'D j
      exact fun g hg => (hD g).1 (hle hg)

end Desingularization.SemistableReduction.RegularModels.ValuationCharts
