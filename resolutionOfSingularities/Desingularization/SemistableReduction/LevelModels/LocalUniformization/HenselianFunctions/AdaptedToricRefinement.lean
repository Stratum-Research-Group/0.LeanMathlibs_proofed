import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StableUnderToricRefinement
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.MonomialPropertiesOfAdmissibleBase
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ToricChartAdjoin
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ToricRefinement
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ResidueIndependence.MemIdealSpan
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationLeOneSubalgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
namespace HenselizationSubalgebra
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω}

theorem exists_isToricRefinement_of_hasParameters (hE : ChartExtendsSameResidue k Ω w) (C : ValuationChart w K) {L : IntermediateField k Ω}
    (Ĉ Ĉ' : ValuationChart w L) (hxy : Ĉ.HasParameters C.x C.y) (hπ : Ĉ.HasPiAndComplementaryParameter C.π C.x0) (hT : IsToricRefinement Ĉ Ĉ') :
    ∃ C' : ValuationChart w K, IsToricRefinement C C' ∧ (∀ j, Ĉ'.x j ∈ C'.R) ∧ Ĉ'.x0 ∈ C'.R := by
  classical
  obtain ⟨hr, hc, hx, hy⟩ := hxy
  have hx0 := C.boundaryCoord_ne_zero
  have hxi : ∀ i : Fin C.r, Ĉ.x (Fin.cast hr.symm i) = C.x i := fun i => by rw [hx]; simp
  choose γ b hb using hT.2.1
  set cx : Fin Ĉ'.r → Fin C.r → ℤ := fun j i => b j (Fin.cast hr.symm i) with hcdef
  have hxc : ∀ j, Ĉ'.x j = algebraMap k Ω (γ j) * laurentMonomial C.x (cx j) := by
    intro j
    rw [(hb j).2, ← Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.MonomialDenominators.laurentMonomial_cast hr C.x (cx j)]
    congr 1
    congr 1
    funext i; exact hx i
  set x' : Fin Ĉ'.r → Ω := Ĉ'.x with hx'def
  set x0' : Ω := Ĉ'.x0 with hx0'def
  have hx'0 : ∀ j, x' j ≠ 0 := Ĉ'.boundaryCoord_ne_zero
  have hp : ∏ j, x' j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hx'0 j
  have hx'K : ∀ j, x' j ∈ K := fun j => by
    rw [hxc j]
    exact mul_mem (K.algebraMap_mem _)
      (Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.MonomialDenominators.laurentMonomial_mem K (fun i => C.mem_field_of_mem_ring (C.x_mem i).1) _)
  have hx0'eq : x0' = algebraMap k Ω Ĉ'.π / ∏ j, x' j := by
    rw [eq_div_iff hp]; exact Ĉ'.prod_eq
  have hx0'K : x0' ∈ K := by
    rw [hx0'eq]; exact div_mem (K.algebraMap_mem _) (prod_mem fun j _ => hx'K j)
  let s : Finset Ω := insert x0' (Finset.univ.image x')
  have hs_coe : (s : Set Ω) = insert x0' (Set.range x') := by simp [s]
  have hKs : K = K ⊔ IntermediateField.adjoin k (s : Set Ω) := by
    refine le_antisymm le_sup_left (sup_le le_rfl ?_)
    rw [IntermediateField.adjoin_le_iff, hs_coe]
    rintro _ (rfl | ⟨j, rfl⟩)
    · exact hx0'K
    · exact hx'K j
  set R' := localizationAtCenterSubalgebra w (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (s : Set Ω)) with hR'def
  have hsR' : ∀ z ∈ (s : Set Ω), z ∈ R' := fun z hz => le_centerSubalgebra _
    ((le_sup_right : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (s : Set Ω) ≤ _) (Algebra.subset_adjoin hz))
  have hx'R' : ∀ j, x' j ∈ R' := fun j => hsR' _ (by rw [hs_coe]; exact Set.mem_insert_of_mem _ ⟨j, rfl⟩)
  have hx0'R' : x0' ∈ R' := hsR' _ (by rw [hs_coe]; exact Set.mem_insert _ _)
  have hCR' : C.R ≤ R' := le_sup_left.trans (le_centerSubalgebra _)
  have hrr : Ĉ'.r = C.r := by rw [Ĉ'.r_eq, ← Ĉ.r_eq, hr]
  have key : ∀ (f : Ω) (c : k) (a₀ : ℕ) (a : Fin Ĉ'.r → ℕ), w (algebraMap k Ω c) ≤ 1 →
      f = algebraMap k Ω c * x0' ^ a₀ * ∏ j, x' j ^ a j → w f < 1 → MemIdealSpanSupMaximalIdealOfBase R' (maxIdealGenerators x0' x' C.y) f := by
    intro f c a₀ a hc hf hlt
    subst hf
    have hcR : algebraMap k Ω c ∈ R' := algebraMap_mem_of_valuation_le_one R' hc
    by_cases h0 : a₀ = 0
    · by_cases ha : ∃ j0, a j0 ≠ 0
      · obtain ⟨j0, hj0⟩ := ha
        have hj : x' j0 ^ a j0 = x' j0 ^ (a j0 - 1) * x' j0 := by
          rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hj0)]
        have he : algebraMap k Ω c * x0' ^ a₀ * ∏ j, x' j ^ a j = (algebraMap k Ω c * x0' ^ a₀ *
            (x' j0 ^ (a j0 - 1) * ∏ j ∈ Finset.univ.erase j0, x' j ^ a j)) * x' j0 := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j0), hj]; ring
        rw [he]
        exact (MemIdealSpanSupMaximalIdealOfBase.generator (R := R') (z := maxIdealGenerators x0' x' C.y) (Sum.inr (Sum.inl j0))).mul_left
          (mul_mem (mul_mem hcR (pow_mem hx0'R' _)) (mul_mem (pow_mem (hx'R' j0) _)
            (prod_mem fun j _ => pow_mem (hx'R' j) _)))
      · push Not at ha
        have h1 : ∏ j, x' j ^ a j = 1 := Finset.prod_eq_one fun j _ => by rw [ha j, pow_zero]
        rw [h0, h1, pow_zero, mul_one, mul_one] at hlt ⊢
        exact MemIdealSpanSupMaximalIdealOfBase.algebraMap_of_valuation_lt_one hlt
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
      have he : algebraMap k Ω c * x0' ^ (n + 1) * ∏ j, x' j ^ a j =
          (algebraMap k Ω c * x0' ^ n * ∏ j, x' j ^ a j) * x0' := by rw [pow_succ]; ring
      rw [he]
      exact (MemIdealSpanSupMaximalIdealOfBase.generator (R := R') (z := maxIdealGenerators x0' x' C.y) (Sum.inl ())).mul_left
        (mul_mem (mul_mem hcR (pow_mem hx0'R' _)) (prod_mem fun j _ => pow_mem (hx'R' j) _))
  have hold : ∀ i, MemIdealSpanSupMaximalIdealOfBase R' (maxIdealGenerators x0' x' C.y) (C.maxIdealGenerators i) := by
    rintro (u | i | j)
    · show MemIdealSpanSupMaximalIdealOfBase R' _ C.x0
      obtain ⟨c, a₀, a, hc, he⟩ := hT.2.2.2.2.2.2
      rw [hπ.2] at he
      exact key _ c a₀ a hc he C.x0_mem.2
    · show MemIdealSpanSupMaximalIdealOfBase R' _ (C.x i)
      obtain ⟨c, a₀, a, hc, he⟩ := hT.2.2.2.2.2.1 (Fin.cast hr.symm i)
      rw [hxi i] at he
      exact key _ c a₀ a hc he (C.x_mem i).2
    · exact MemIdealSpanSupMaximalIdealOfBase.generator (R := R') (z := maxIdealGenerators x0' x' C.y) (Sum.inr (Sum.inr j))
  obtain ⟨C', hC'R, hC'xy, hC'W, hC'π⟩ := hE K K C s Ĉ'.r C.c Ĉ'.π x0' x' C.y R' hKs rfl
    (by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact Ĉ'.x0_mem.2.le
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hz; exact (Ĉ'.x_mem j).2.le)
    Ĉ'.pi_ne Ĉ'.pi_lt Ĉ'.prod_eq ⟨hx0'R', Ĉ'.x0_mem.2⟩ (fun j => ⟨hx'R' j, (Ĉ'.x_mem j).2⟩)
    (fun j => ⟨hCR' (C.y_mem j).1, (C.y_mem j).2⟩)
    (by
      intro z hz
      refine ⟨0, zero_mem _, ?_⟩
      rw [sub_zero]
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact MemIdealSpanSupMaximalIdealOfBase.generator (R := R') (z := maxIdealGenerators x0' x' C.y) (Sum.inl ())
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hz
        exact MemIdealSpanSupMaximalIdealOfBase.generator (R := R') (z := maxIdealGenerators x0' x' C.y) (Sum.inr (Sum.inl j)))
    hold Ĉ'.valIndep (hrr.trans C.r_eq) C.s_eq (by rw [hrr]; exact C.dim_eq)
  have hCRC' : C.R ≤ C'.R := hC'R ▸ hCR'
  have hx'R : ∀ j, x' j ∈ C'.R := fun j => hC'R ▸ hx'R' j
  obtain ⟨hr', hc', hxe, hye⟩ := hC'xy
  have hprod : ∀ a : Fin Ĉ'.r → ℕ, ∏ j : Fin C'.r, C'.x j ^ a (Fin.cast hr' j) = ∏ j, x' j ^ a j :=
    fun a => by simp_rw [hxe]; exact Fin.prod_congr' (fun j => x' j ^ a j) hr'
  have hcl : ∀ i, ∃ (c : k) (a₀ : ℕ) (a : Fin C'.r → ℕ), w (algebraMap k Ω c) ≤ 1 ∧
      C.x i = algebraMap k Ω c * C'.x0 ^ a₀ * ∏ j, C'.x j ^ a j := fun i => by
    obtain ⟨c, a₀, a, hc, he⟩ := hT.2.2.2.2.2.1 (Fin.cast hr.symm i)
    refine ⟨c, a₀, fun j => a (Fin.cast hr' j), hc, ?_⟩
    beta_reduce
    rw [hprod, hC'π.2, ← hxi i, he]
  have hcl0 : ∃ (c : k) (a₀ : ℕ) (a : Fin C'.r → ℕ), w (algebraMap k Ω c) ≤ 1 ∧
      C.x0 = algebraMap k Ω c * C'.x0 ^ a₀ * ∏ j, C'.x j ^ a j := by
    obtain ⟨c, a₀, a, hc, he⟩ := hT.2.2.2.2.2.2
    refine ⟨c, a₀, fun j => a (Fin.cast hr' j), hc, ?_⟩
    beta_reduce
    rw [hprod, hC'π.2, ← hπ.2, he]
  have hmx : ∀ i, C'.IsMonomial (C.x i) := fun i => by
    obtain ⟨c, a₀, a, -, he⟩ := hcl i
    have hc0 : c ≠ 0 := by
      rintro rfl; apply C.boundaryCoord_ne_zero i; rw [he]; simp
    rw [he]
    exact ((C'.isMonomial_algebraMap hc0).mul (C'.isMonomial_complementCoord.pow _)).mul
      (ValuationChart.IsMonomial.prod (C := C') Finset.univ fun j _ => (C'.isMonomial_boundaryCoord j).pow _)
  have hmonC' : ∀ a', C'.IsMonomial (laurentMonomial C.x a') := fun a' =>
    ValuationChart.IsMonomial.prod (C := C') Finset.univ fun i _ => (hmx i).zpow _
  obtain ⟨D, hAD, hD⟩ := C'.exists_subalgebra_mem_iff_hasMonomialDenominator C.R
  have dmon : ∀ a : Fin C.r → ℤ, laurentMonomial C.x a ∈ D := fun a => (hD _).2 ⟨laurentMonomial C.x (fun i => max (-(a i)) 0),
    laurentMonomial_mem (fun i => (C.x_mem i).1) (fun i => le_max_right _ _), hmonC' _, by
      rw [← laurentMonomial_add hx0]
      exact laurentMonomial_mem (fun i => (C.x_mem i).1) (fun i => by simp only [Pi.add_apply]; omega)⟩
  have dconst : ∀ g : k, g ≠ 0 → algebraMap k Ω g ∈ D := fun g hg => by
    by_cases h : w (algebraMap k Ω g) ≤ 1
    · exact hAD (algebraMap_mem_of_valuation_le_one C.R h)
    · refine (hD _).2 ⟨algebraMap k Ω g⁻¹, algebraMap_mem_of_valuation_le_one C.R ?_, C'.isMonomial_algebraMap (inv_ne_zero hg), ?_⟩
      · rw [map_inv₀, map_inv₀]; exact inv_le_one_of_one_le₀ (not_le.1 h).le
      · rw [← map_mul, mul_inv_cancel₀ hg, map_one]; exact one_mem _
  have dx' : ∀ j, x' j ∈ D := fun j => by rw [hxc j]; exact mul_mem (dconst _ (hb j).1) (dmon _)
  have dx0' : x0' ∈ D := by
    have hinv : ∀ j, algebraMap k Ω (γ j)⁻¹ * laurentMonomial C.x (-cx j) = (x' j)⁻¹ := fun j => by
      rw [hxc j, mul_inv, map_inv₀, laurentMonomial_neg]
    have he : x0' = algebraMap k Ω Ĉ'.π * ∏ j, (algebraMap k Ω (γ j)⁻¹ * laurentMonomial C.x (-cx j)) := by
      simp_rw [hinv]; rw [Finset.prod_inv_distrib, ← div_eq_mul_inv]; exact hx0'eq
    rw [he]
    exact mul_mem (dconst _ Ĉ'.pi_ne) (prod_mem fun j _ => mul_mem (dconst _ (inv_ne_zero (hb j).1)) (dmon _))
  have hDen : C'.HasMonomialDenominatorsOver C.R := by
    refine C'.hasMonomialDenominatorsOver_of_eq_centerSubalgebra hC'R hCRC' (fun g hg => (hD g).1 ?_)
    refine (sup_le hAD ?_ : C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (s : Set Ω) ≤ D) hg
    rw [Algebra.adjoin_le_iff, hs_coe]
    rintro _ (rfl | ⟨j, rfl⟩)
    · exact dx0'
    · exact dx' j
  have hset : Set.range C'.x = Set.range x' := by
    ext z; constructor
    · rintro ⟨i, rfl⟩; exact ⟨Fin.cast hr' i, (hxe i).symm⟩
    · rintro ⟨j, rfl⟩; exact ⟨Fin.cast hr'.symm j, by rw [hxe]; simp⟩
  refine ⟨C', ⟨⟨hDen, hmx⟩, fun i => ⟨γ (Fin.cast hr' i), cx (Fin.cast hr' i), (hb _).1, by rw [hxe, hxc]⟩,
    ⟨rfl, hc', fun i => rfl, hye⟩, hC'W, ?_, hcl, hcl0⟩, hx'R, hC'R ▸ hx0'R'⟩
  rw [hC'R, hR'def, hs_coe, hC'π.2, hset]

theorem exists_isToricRefinement_isAdaptedMonomial (hT : ExistsToricRefinement k Ω w) (C : ValuationChart w K) (Ψ : Finset Ω) (hΨ : ∀ ψ ∈ Ψ, C.IsMonomial ψ) :
    ∃ C' : ValuationChart w K, IsToricRefinement C C' ∧ (∀ ψ ∈ Ψ, C'.IsAdaptedMonomial ψ) ∧ ∀ ψ ∈ Ψ, ∀ φ ∈ Ψ, C'.IsAdaptedMonomial (ψ / φ) := by
  classical
  obtain ⟨C', hLE, hS, hSd, ⟨e, γ, γ₀, hγ, -, hγ₀, hx0⟩, -, -, hxy, hW, hR⟩ := hT K C Ψ hΨ 0 zero_lt_one
  refine ⟨C', ⟨hLE, fun j => ?_, hxy, hW, hR, fun i => ⟨γ i, 0, Pi.single (e i) 1, (hγ i).2.1, ?_⟩,
    γ₀, 1, 0, hγ₀, by simpa using hx0⟩, hS, hSd⟩
  swap
  · rw [pow_zero, mul_one, Finset.prod_eq_single (e i) (fun j _ hj => by rw [Pi.single_eq_of_ne hj, pow_zero])
      (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, pow_one]
    exact (hγ i).2.2
  obtain ⟨i, rfl⟩ := e.surjective j
  have hm : laurentMonomial C.x (Pi.single i 1) = C.x i := by
    unfold laurentMonomial
    rw [Finset.prod_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zpow_zero])
      (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, zpow_one]
  refine ⟨(γ i)⁻¹, Pi.single i 1, inv_ne_zero (hγ i).1, ?_⟩
  rw [hm, (hγ i).2.2, map_inv₀, inv_mul_cancel_left₀ ((_root_.map_ne_zero _).2 (hγ i).1)]

end HenselizationSubalgebra
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
