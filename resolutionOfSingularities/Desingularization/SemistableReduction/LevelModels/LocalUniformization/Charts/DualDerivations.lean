import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ChartStandardPresentationProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.DerivationExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.LocalUniformizationReductions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.DualDerivations.ValuationChartPresentation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.SeparabilityOfCoordinates.SeparableCoordinates
open IntermediateField Polynomial
open scoped NNReal
open IntermediateField.algebraAdjoinAdjoin

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

namespace PartialDerivations
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

section
variable {ι : Type} [DecidableEq ι] {t : ι → Ω} (hind : AlgebraicIndependent k t)

noncomputable def partialDerivation (i : ι) (c : Ω) : Derivation k (Algebra.adjoin k (Set.range t)) Ω :=
  Derivation.mk'
    { toFun := fun a => MvPolynomial.aeval t (MvPolynomial.pderiv i (hind.repr a)) * c
      map_add' := fun a b => by simp [add_mul]
      map_smul' := fun r a => by simp }
    (fun a b => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, MvPolynomial.pderiv_mul, map_add,
        hind.aeval_repr, Subalgebra.smul_def, smul_eq_mul]
      ring)

theorem repr_generator_eq_X (j : ι) (h : t j ∈ Algebra.adjoin k (Set.range t)) : hind.repr ⟨t j, h⟩ = MvPolynomial.X j := by
  show hind.aevalEquiv.symm _ = _
  rw [AlgEquiv.symm_apply_eq]
  exact Subtype.ext (by simp)

theorem partialDerivation_apply_generator (i : ι) (c : Ω) (j : ι) (h : t j ∈ Algebra.adjoin k (Set.range t)) :
    partialDerivation hind i c ⟨t j, h⟩ = if j = i then c else 0 := by
  show MvPolynomial.aeval t (MvPolynomial.pderiv i (hind.repr ⟨t j, h⟩)) * c = _
  rw [repr_generator_eq_X, MvPolynomial.pderiv_X]
  by_cases hji : j = i
  · subst hji; simp
  · rw [Pi.single_eq_of_ne hji, if_neg hji]; simp

include hind in
theorem exists_derivation_adjoin_apply_eq_ite (i : ι) (c : Ω) : ∃ D : Derivation k (IntermediateField.adjoin k (Set.range t)) Ω,
    ∀ j (h : t j ∈ IntermediateField.adjoin k (Set.range t)), D ⟨t j, h⟩ = if j = i then c else 0 := by
  have : Algebra.FormallyEtale (Algebra.adjoin k (Set.range t)) (IntermediateField.adjoin k (Set.range t)) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors _)
  obtain ⟨D, hD⟩ := Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.DerivationValuationBound.exists_derivation_extension_of_formallyEtale (R := k) (S := Algebra.adjoin k (Set.range t))
    (T := IntermediateField.adjoin k (Set.range t)) (M := Ω) (partialDerivation hind i c)
  refine ⟨D, fun j h => ?_⟩
  have := hD ⟨t j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  rw [partialDerivation_apply_generator] at this
  exact this

end

section
variable {K : IntermediateField k Ω}

theorem derivation_div (D : Derivation k K Ω) (g h : K) (h0 : (h : Ω) ≠ 0) :
    D (g / h) = (D g - ((g / h : K) : Ω) * D h) / h := by
  have hK0 : h ≠ 0 := fun e => h0 (by rw [e]; rfl)
  rw [eq_div_iff h0]
  have e := D.leibniz (g / h) h
  rw [div_mul_cancel₀ g hK0] at e
  simp only [Algebra.smul_def, IntermediateField.algebraMap_apply] at e
  rw [e]; ring

theorem derivation_mem_of_forall_generator_mem (D : Derivation k K Ω) (P : Subalgebra k Ω) {S : Set Ω}
    (hSK : Algebra.adjoin k S ≤ K.toSubalgebra) (hSP : Algebra.adjoin k S ≤ P)
    (hgen : ∀ s (hs : s ∈ S), D ⟨s, hSK (Algebra.subset_adjoin hs)⟩ ∈ P) :
    ∀ x (hx : x ∈ Algebra.adjoin k S), D ⟨x, hSK hx⟩ ∈ P := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hgen x hx
  | algebraMap r =>
    have : (⟨algebraMap k Ω r, hSK (Subalgebra.algebraMap_mem _ r)⟩ : K) = algebraMap k K r := rfl
    rw [this, D.map_algebraMap]; exact zero_mem _
  | add x y hx hy ihx ihy =>
    have : (⟨x + y, hSK (add_mem hx hy)⟩ : K) = ⟨x, hSK hx⟩ + ⟨y, hSK hy⟩ := rfl
    rw [this, map_add]; exact add_mem ihx ihy
  | mul x y hx hy ihx ihy =>
    have : (⟨x * y, hSK (mul_mem hx hy)⟩ : K) = ⟨x, hSK hx⟩ * ⟨y, hSK hy⟩ := rfl
    rw [this, D.leibniz]
    simp only [Algebra.smul_def, IntermediateField.algebraMap_apply]
    exact add_mem (mul_mem (hSP hx) ihy) (mul_mem (hSP hy) ihx)

theorem derivation_apply_eq_zero_of_mem_adjoin (D : Derivation k K Ω) {S : Set Ω} (hSK : Algebra.adjoin k S ≤ K.toSubalgebra)
    (hgen : ∀ s (hs : s ∈ S), D ⟨s, hSK (Algebra.subset_adjoin hs)⟩ = 0) :
    ∀ x (hx : x ∈ Algebra.adjoin k S), D ⟨x, hSK hx⟩ = 0 := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hgen x hx
  | algebraMap r =>
    have : (⟨algebraMap k Ω r, hSK (Subalgebra.algebraMap_mem _ r)⟩ : K) = algebraMap k K r := rfl
    rw [this, D.map_algebraMap]
  | add x y hx hy ihx ihy =>
    have : (⟨x + y, hSK (add_mem hx hy)⟩ : K) = ⟨x, hSK hx⟩ + ⟨y, hSK hy⟩ := rfl
    rw [this, map_add, ihx, ihy, add_zero]
  | mul x y hx hy ihx ihy =>
    have : (⟨x * y, hSK (mul_mem hx hy)⟩ : K) = ⟨x, hSK hx⟩ * ⟨y, hSK hy⟩ := rfl
    rw [this, D.leibniz, ihx, ihy, smul_zero, smul_zero, add_zero]

variable {ι : Type} {t : ι → Ω}

theorem derivation_mem_of_mem_algebraAdjoin (D : Derivation k K Ω) (hK1 : IntermediateField.adjoin k (Set.range t) ≤ K)
    (P : IntermediateField k Ω) (hKP : K ≤ P)
    (hA : ∀ x (hx : x ∈ Algebra.adjoin k (Set.range t)),
      D ⟨x, hK1 (IntermediateField.algebra_adjoin_le_adjoin k _ hx)⟩ ∈ P)
    (a : IntermediateField.adjoin k (Set.range t)) : D ⟨a, hK1 a.2⟩ ∈ P := by
  obtain ⟨g, hg, h, hh, e⟩ := IntermediateField.mem_adjoin_iff_div.1 a.2
  by_cases h0 : h = 0
  · have : (⟨a, hK1 a.2⟩ : K) = 0 := Subtype.ext (by rw [e, h0, div_zero]; rfl)
    rw [this, map_zero]; exact zero_mem _
  have hgK := hK1 (IntermediateField.algebra_adjoin_le_adjoin k _ hg)
  have hhK := hK1 (IntermediateField.algebra_adjoin_le_adjoin k _ hh)
  have : (⟨a, hK1 a.2⟩ : K) = ⟨g, hgK⟩ / ⟨h, hhK⟩ := Subtype.ext (by rw [e]; rfl)
  rw [this, derivation_div D _ _ h0]
  refine div_mem (sub_mem (hA g hg) (mul_mem ?_ (hA h hh))) (hKP hhK)
  exact hKP (div_mem hgK hhK)

theorem derivation_eq_zero_of_apply_eq_zero_of_isSeparable (hK1 : IntermediateField.adjoin k (Set.range t) ≤ K)
    (hs : ∀ a ∈ K, IsSeparable (IntermediateField.adjoin k (Set.range t)) a) (D : Derivation k K Ω)
    (hD : ∀ j (h : t j ∈ K), D ⟨t j, h⟩ = 0) : D = 0 := by
  have hAK : Algebra.adjoin k (Set.range t) ≤ K.toSubalgebra :=
    (IntermediateField.algebra_adjoin_le_adjoin k _).trans hK1
  have hA := derivation_apply_eq_zero_of_mem_adjoin D hAK (by rintro _ ⟨j, rfl⟩; exact hD j _)
  refine (Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.DerivationValuationBound.exists_extension_and_unique_derivation_of_isSeparable hK1 hs).2 D 0 fun a => ?_
  rw [Derivation.zero_apply]
  obtain ⟨g, hg, h, hh, e⟩ := IntermediateField.mem_adjoin_iff_div.1 a.2
  by_cases h0 : h = 0
  · have : (⟨a, hK1 a.2⟩ : K) = 0 := Subtype.ext (by rw [e, h0, div_zero]; rfl)
    rw [this, map_zero]
  have : (⟨a, hK1 a.2⟩ : K) = ⟨g, hAK hg⟩ / ⟨h, hAK hh⟩ := Subtype.ext (by rw [e]; rfl)
  rw [this, derivation_div D _ _ h0, hA g hg, hA h hh, mul_zero, sub_zero, zero_div]

end

end PartialDerivations

open Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.PartialDerivations

theorem dualDerivationsExist_of_chartHasStandardPresentation {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω] (_hw : HenselianValuations.IsAdmissibleBase k Ω w)
    (hS : ChartHasStandardPresentation k Ω w) : DualDerivationsExist k Ω w := by
  classical
  intro K C
  obtain ⟨hind, θ, G, hStd⟩ := hS K C
  obtain ⟨-, hcoef, h0, h1, hRc⟩ := Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.DualDerivationBasis.isStandardEtalePresentation_of_valuationChart C hStd
  set t := C.coord with ht
  set K₁ := IntermediateField.adjoin k (Set.range t) with hK₁
  have hRK : ∀ f ∈ C.R, f ∈ K := fun f hf => Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.DualDerivationBasis.DerivationIntegrality.mem_of_mem_ring C hf
  have htK : ∀ j, t j ∈ K := fun j => hRK _ (coord_mem_ring C j)
  have hK1 : K₁ ≤ K := IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨j, rfl⟩; exact htK j)
  have htK1 : ∀ j, t j ∈ K₁ := fun j => IntermediateField.subset_adjoin k _ ⟨j, rfl⟩
  have hAK : Algebra.adjoin k (Set.range t) ≤ K.toSubalgebra :=
    (IntermediateField.algebra_adjoin_le_adjoin k _).trans hK1
  have hnu0 : ∀ i, C.logScale i ≠ 0 := by
    rintro (i | i)
    · exact boundaryCoord_ne_zero C i
    · exact one_ne_zero
  have hnuK : ∀ i, C.logScale i ∈ K := by
    rintro (i | i)
    · exact hRK _ (C.x_mem i).1
    · exact K.one_mem
  have hx0 : C.x0 ∈ K₁ := by
    have hprod : ∏ i, C.x i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => boundaryCoord_ne_zero C i
    have e : C.x0 = algebraMap k Ω C.π / ∏ i, C.x i := by
      rw [← C.prod_eq, mul_div_assoc, div_self hprod, mul_one]
    rw [e]
    exact div_mem (K₁.algebraMap_mem _) (prod_mem fun i _ => htK1 (Sum.inl i))
  have hsub0 : insert C.x0 (Set.range C.coord) ⊆ (K₁ : Set Ω) := by
    rintro _ (rfl | ⟨j, rfl⟩)
    · exact hx0
    · exact htK1 j
  have hcK1 : ∀ n, G.coeff n ∈ K₁ := fun n => mem_intermediateField_of_mem_adjoin K₁ hsub0 _ (hcoef n)
  obtain ⟨q, hq⟩ : G ∈ Polynomial.lifts (algebraMap K₁ Ω) :=
    (Polynomial.lifts_iff_coeff_lifts G).2 fun n => ⟨⟨G.coeff n, hcK1 n⟩, rfl⟩
  replace hq : q.map (algebraMap K₁ Ω) = G := hq
  have hθsep : IsSeparable K₁ θ := by
    refine isSeparable_of_aeval_eq_zero_of_aeval_derivative_ne_zero q θ ?_ ?_
    · rw [aeval_def, eval₂_eq_eval_map, hq]; exact h0
    · rw [aeval_def, eval₂_eq_eval_map, ← derivative_map, hq]
      intro e; rw [e, map_zero] at h1; exact zero_ne_one h1
  set L : IntermediateField k Ω := (IntermediateField.adjoin K₁ {θ}).restrictScalars k with hL
  have hsubL : insert θ (insert C.x0 (Set.range C.coord)) ⊆ (L : Set Ω) := by
    rintro _ (rfl | rfl | ⟨j, rfl⟩)
    · exact IntermediateField.mem_adjoin_simple_self K₁ _
    · exact (IntermediateField.adjoin K₁ {θ}).algebraMap_mem ⟨C.x0, hx0⟩
    · exact (IntermediateField.adjoin K₁ {θ}).algebraMap_mem ⟨C.coord j, htK1 j⟩
  have hRL : ∀ f ∈ C.R, f ∈ L := by
    intro f hf
    rw [← SetLike.mem_coe, hRc] at hf
    obtain ⟨g, hg, h, hh, -, rfl⟩ := hf
    exact div_mem (mem_intermediateField_of_mem_adjoin L hsubL _ hg) (mem_intermediateField_of_mem_adjoin L hsubL _ hh)
  have hKL : ∀ a ∈ K, a ∈ L := by
    intro a ha
    obtain ⟨B, ⟨-, -, hBK⟩, hRB⟩ := C.aff
    have hBR : ∀ g ∈ B, g ∈ C.R := fun g hg => by
      rw [← SetLike.mem_coe, hRB]; exact ⟨g, hg, 1, B.one_mem, map_one w, (div_one g).symm⟩
    obtain ⟨g, hg, h, hh, rfl⟩ := (hBK a).1 ha
    exact div_mem (hRL _ (hBR g hg)) (hRL _ (hBR h hh))
  have hsep : ∀ a ∈ K, IsSeparable K₁ a := by
    intro a ha
    have hle : K₁⟮θ⟯ ≤ separableClosure K₁ Ω :=
      IntermediateField.adjoin_simple_le_iff.2 (mem_separableClosure_iff.2 hθsep)
    exact mem_separableClosure_iff.1 (hle (hKL a ha))
  have hdt : ∀ d : C.CoordinateIndex → Derivation k K Ω, C.IsDualDerivationBasis d → ∀ i j,
      d i ⟨t j, htK j⟩ = if i = j then C.logScale j else 0 := fun d hd i j => hd i j _ rfl
  refine ⟨?_, fun d hd => ⟨(Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.DualDerivationBasis.isDualDerivationBasis_mem_ring_and_apply_complementCoord C hStd hd).1, (Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.DualDerivationBasis.isDualDerivationBasis_mem_ring_and_apply_complementCoord C hStd hd).2, ?_, ?_, ?_⟩⟩
  · choose D hD using fun i => exists_derivation_adjoin_apply_eq_ite hind i (C.logScale i)
    choose d' hd' using fun i => (Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.DerivationValuationBound.exists_extension_and_unique_derivation_of_isSeparable hK1 hsep).1 (D i)
    refine ⟨d', fun i j f hf => ?_⟩
    have e : f = ⟨t j, hK1 (IntermediateField.subset_adjoin k _ ⟨j, rfl⟩)⟩ := Subtype.ext hf
    subst e
    rw [hd' i ⟨t j, IntermediateField.subset_adjoin k _ ⟨j, rfl⟩⟩, hD]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  · intro i f
    refine Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.DerivationValuationBound.derivation_mem_of_isSeparable hK1 (d i) f (hsep f f.2) K le_rfl
      (derivation_mem_of_mem_algebraAdjoin (d i) hK1 K le_rfl fun x hx => ?_)
    refine derivation_mem_of_forall_generator_mem (d i) K.toSubalgebra hAK hAK ?_ x hx
    rintro _ ⟨j, rfl⟩
    rw [hdt d hd i j]
    split_ifs
    · exact hnuK j
    · exact K.zero_mem
  · intro d' hd'
    funext i
    exact sub_eq_zero.1 (derivation_eq_zero_of_apply_eq_zero_of_isSeparable hK1 hsep (d' i - d i) fun j h => by
      rw [Derivation.sub_apply, hd' i j _ rfl, hd i j _ rfl, sub_self])
  · intro D τ hτ f
    have hsum : ∀ x, (∑ i, (D (τ i) / C.logScale i) • d i) x = ∑ i, D (τ i) / C.logScale i * d i x := by
      intro x
      show (Derivation.coeFnAddMonoidHom (∑ i, (D (τ i) / C.logScale i) • d i)) x = _
      rw [map_sum, Finset.sum_apply]
      rfl
    have hz := derivation_eq_zero_of_apply_eq_zero_of_isSeparable hK1 hsep (D - ∑ i, (D (τ i) / C.logScale i) • d i) (fun j h => by
      rw [Derivation.sub_apply, hsum, Finset.sum_eq_single j
        (fun i _ hij => by rw [hd i j _ rfl, if_neg hij, mul_zero]) (by simp), hd j j _ rfl, if_pos rfl,
        div_mul_cancel₀ _ (hnu0 j)]
      have : τ j = ⟨t j, h⟩ := Subtype.ext (hτ j)
      rw [this, sub_self])
    have := congrArg (fun E : Derivation k K Ω => E f) hz
    simp only [Derivation.sub_apply, Derivation.zero_apply, hsum] at this
    exact sub_eq_zero.1 this

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
