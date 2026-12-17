import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ChartsOfValuations.ChartExistenceProperties
import Desingularization.SemistableReduction.ChartsOfValuations.MonomialDomination
import Desingularization.SemistableReduction.ChartsOfValuations.ValuationIndependence
import Desingularization.SemistableReduction.ChartsOfValuations.NewtonIteration
import Desingularization.SemistableReduction.AbhyankarInequality.DerivationExtension
open IntermediateField Polynomial
open scoped NNReal
open IntermediateField.algebraAdjoinAdjoin

universe u
namespace Desingularization.SemistableReduction.Charts
open Desingularization.SemistableReduction.LocalMonomialization

namespace DualDerivations
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

section
variable {ι : Type} [DecidableEq ι] {t : ι → Ω} (hind : AlgebraicIndependent k t)

noncomputable def pderivDerivation (i : ι) (c : Ω) : Derivation k (Algebra.adjoin k (Set.range t)) Ω :=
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

theorem pderivDerivation_apply_generator (i : ι) (c : Ω) (j : ι) (h : t j ∈ Algebra.adjoin k (Set.range t)) :
    pderivDerivation hind i c ⟨t j, h⟩ = if j = i then c else 0 := by
  show MvPolynomial.aeval t (MvPolynomial.pderiv i (hind.repr ⟨t j, h⟩)) * c = _
  rw [repr_generator_eq_X, MvPolynomial.pderiv_X]
  by_cases hji : j = i
  · subst hji; simp
  · rw [Pi.single_eq_of_ne hji, if_neg hji]; simp

include hind in
theorem exists_derivation_adjoin_apply_generator (i : ι) (c : Ω) : ∃ D : Derivation k (IntermediateField.adjoin k (Set.range t)) Ω,
    ∀ j (h : t j ∈ IntermediateField.adjoin k (Set.range t)), D ⟨t j, h⟩ = if j = i then c else 0 := by
  have : Algebra.FormallyEtale (Algebra.adjoin k (Set.range t)) (IntermediateField.adjoin k (Set.range t)) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors _)
  obtain ⟨D, hD⟩ := Desingularization.SemistableReduction.ImmediateExtensions.DerivationBound.exists_comp_algebraMap_eq_of_formallyEtale (R := k) (S := Algebra.adjoin k (Set.range t))
    (T := IntermediateField.adjoin k (Set.range t)) (M := Ω) (pderivDerivation hind i c)
  refine ⟨D, fun j h => ?_⟩
  have := hD ⟨t j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  rw [pderivDerivation_apply_generator] at this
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

theorem derivation_mem_of_generators_mem (D : Derivation k K Ω) (P : Subalgebra k Ω) {S : Set Ω}
    (hSK : Algebra.adjoin k S ≤ K.toSubalgebra) (hAdjoinLeP : Algebra.adjoin k S ≤ P)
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
    exact add_mem (mul_mem (hAdjoinLeP hx) ihy) (mul_mem (hAdjoinLeP hy) ihx)

theorem derivation_eq_zero_of_generators_eq_zero (D : Derivation k K Ω) {S : Set Ω} (hSK : Algebra.adjoin k S ≤ K.toSubalgebra)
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

theorem derivation_adjoin_mem_of_algebraAdjoin_mem (D : Derivation k K Ω) (hK1 : IntermediateField.adjoin k (Set.range t) ≤ K)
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

theorem derivation_eq_zero_of_isSeparable_of_generators (hK1 : IntermediateField.adjoin k (Set.range t) ≤ K)
    (hs : ∀ a ∈ K, IsSeparable (IntermediateField.adjoin k (Set.range t)) a) (D : Derivation k K Ω)
    (hD : ∀ j (h : t j ∈ K), D ⟨t j, h⟩ = 0) : D = 0 := by
  have hAK : Algebra.adjoin k (Set.range t) ≤ K.toSubalgebra :=
    (IntermediateField.algebra_adjoin_le_adjoin k _).trans hK1
  have hA := derivation_eq_zero_of_generators_eq_zero D hAK (by rintro _ ⟨j, rfl⟩; exact hD j _)
  refine (Desingularization.SemistableReduction.ImmediateExtensions.DerivationBound.exists_extend_and_ext_of_isSeparable hK1 hs).2 D 0 fun a => ?_
  rw [Derivation.zero_apply]
  obtain ⟨g, hg, h, hh, e⟩ := IntermediateField.mem_adjoin_iff_div.1 a.2
  by_cases h0 : h = 0
  · have : (⟨a, hK1 a.2⟩ : K) = 0 := Subtype.ext (by rw [e, h0, div_zero]; rfl)
    rw [this, map_zero]
  have : (⟨a, hK1 a.2⟩ : K) = ⟨g, hAK hg⟩ / ⟨h, hAK hh⟩ := Subtype.ext (by rw [e]; rfl)
  rw [this, derivation_div D _ _ h0, hA g hg, hA h hh, mul_zero, sub_zero, zero_div]

end

section
variable {ι : Type} {t : ι → Ω}

theorem algebraMap_comp_mvPolynomialAeval (F : IntermediateField k Ω) (τ : ι → F) (hτ : ∀ j, (τ j : Ω) = t j) :
    (algebraMap F Ω).comp (MvPolynomial.aeval (R := k) τ).toRingHom = (MvPolynomial.aeval (R := k) t).toRingHom :=
  MvPolynomial.ringHom_ext (fun r => by simp) (fun j => by simp [hτ])

theorem aeval_map_mvPolynomialAeval_eq_eval (F : IntermediateField k Ω) (τ : ι → F) (hτ : ∀ j, (τ j : Ω) = t j)
    (Q : (MvPolynomial ι k)[X]) (x : Ω) :
    aeval x (Q.map (MvPolynomial.aeval (R := k) τ).toRingHom) = (Q.map (MvPolynomial.aeval (R := k) t).toRingHom).eval x := by
  rw [aeval_def, eval₂_eq_eval_map, Polynomial.map_map, algebraMap_comp_mvPolynomialAeval F τ hτ]

theorem coe_eval_map_mvPolynomialAeval (F : IntermediateField k Ω) (τ : ι → F) (hτ : ∀ j, (τ j : Ω) = t j)
    (Q : (MvPolynomial ι k)[X]) (x : F) :
    (((Q.map (MvPolynomial.aeval (R := k) τ).toRingHom).eval x : F) : Ω) =
      (Q.map (MvPolynomial.aeval (R := k) t).toRingHom).eval (x : Ω) := by
  have := Desingularization.SemistableReduction.LocalMonomialization.ResidueAndValueIndependence.map_eval_map Q (MvPolynomial.aeval (R := k) τ).toRingHom (algebraMap F Ω) x
  rw [algebraMap_comp_mvPolynomialAeval F τ hτ] at this
  exact this

theorem derivCoeffPoly_eval_mem {K : IntermediateField k Ω} (D : Derivation k K Ω) (p : Polynomial K) (x : Ω)
    (P : Subalgebra k Ω) (hx : x ∈ P) (hc : ∀ n, D (p.coeff n) ∈ P) :
    eval x (Desingularization.SemistableReduction.ImmediateExtensions.DerivationBound.derivCoeffPoly D p) ∈ P := by
  unfold Desingularization.SemistableReduction.ImmediateExtensions.DerivationBound.derivCoeffPoly
  rw [Polynomial.sum_def, eval_finsetSum]
  exact sum_mem fun n _ => by rw [eval_monomial]; exact mul_mem (hc n) (pow_mem hx n)

end

end DualDerivations
open Desingularization.SemistableReduction.Charts.DualDerivations

theorem dualDerivationsExistUnique_of_monicStandardPresentation {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (_hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1)
    (hS : ChartHasMonicStandardPresentation k Ω w) : DualDerivationsExistUnique k Ω w := by
  classical
  intro K C
  obtain ⟨hind, θ, G, -, -, h0, h1, hR⟩ := hS K C
  set t := C.coordinates with ht
  set T := Algebra.adjoin k (insert θ (Set.range t)) with hT
  set A := Algebra.adjoin k (Set.range t) with hA
  set K₁ := IntermediateField.adjoin k (Set.range t) with hK₁
  have hTR : T ≤ C.R := hR ▸ le_localizationAtCenterSubalgebra T
  have hRK : ∀ f ∈ C.R, f ∈ K := fun f hf => C.mem_field_of_mem_localRing hf
  have hAT : A ≤ T := Algebra.adjoin_mono (Set.subset_insert _ _)
  have hTK : T ≤ K.toSubalgebra := fun f hf => hRK f (hTR hf)
  have hAK : A ≤ K.toSubalgebra := hAT.trans hTK
  have hK1 : K₁ ≤ K := IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨j, rfl⟩; exact hRK _ (C.coordinates_mem j))
  have hθT : θ ∈ T := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hθK : θ ∈ K := hTK hθT
  have hKsub : ∀ f ∈ K, f ∈ IntermediateField.adjoin k (insert θ (Set.range t)) := by
    intro f hf
    have hR' : ∀ x ∈ C.R, x ∈ IntermediateField.adjoin k (insert θ (Set.range t)) := by
      intro x hx
      rw [hR] at hx
      obtain ⟨g', hg', h', hh', -, rfl⟩ := hx
      exact div_mem (IntermediateField.algebra_adjoin_le_adjoin k _ hg')
        (IntermediateField.algebra_adjoin_le_adjoin k _ hh')
    obtain ⟨g, hg, h, hh, -, rfl⟩ := C.exists_eq_div hf
    exact div_mem (hR' g hg) (hR' h hh)
  have hHne : (derivative (G.map (MvPolynomial.aeval (R := k) t).toRingHom)).eval θ ≠ 0 := fun e => by
    rw [e, map_zero] at h1; exact zero_ne_one h1
  set τ1 : C.CoordinateIndex → K₁ := fun j => ⟨t j, IntermediateField.subset_adjoin k _ ⟨j, rfl⟩⟩ with hτ1
  have hθsep : IsSeparable K₁ θ := by
    refine Desingularization.SemistableReduction.LocalMonomialization.ResidueAndValueIndependence.isSeparable_of_aeval_derivative_ne_zero (G.map (MvPolynomial.aeval (R := k) τ1).toRingHom) θ ?_ ?_
    · rw [aeval_map_mvPolynomialAeval_eq_eval K₁ τ1 (fun _ => rfl)]; exact h0
    · rw [derivative_map, aeval_map_mvPolynomialAeval_eq_eval K₁ τ1 (fun _ => rfl), ← derivative_map]; exact hHne
  have hsep : ∀ a ∈ K, IsSeparable K₁ a := by
    intro a ha
    have hle : K₁⟮θ⟯ ≤ separableClosure K₁ Ω :=
      IntermediateField.adjoin_simple_le_iff.2 (mem_separableClosure_iff.2 hθsep)
    have hKle : IntermediateField.adjoin k (insert θ (Set.range t)) ≤ (K₁⟮θ⟯).restrictScalars k := by
      rw [IntermediateField.adjoin_le_iff]
      rintro x (rfl | ⟨j, rfl⟩)
      · exact IntermediateField.mem_adjoin_simple_self K₁ x
      · exact (K₁⟮θ⟯).algebraMap_mem (τ1 j)
    exact mem_separableClosure_iff.1 (hle (hKle (hKsub a ha)))
  have hnu0 : ∀ i, C.logNormalizer i ≠ 0 := by
    rintro (i | i)
    · exact C.monomialCoordinates_ne_zero i
    · exact one_ne_zero
  have hnuR : ∀ i, C.logNormalizer i ∈ C.R := by
    rintro (i | i)
    · exact (C.x_mem i).1
    · exact C.R.one_mem
  have hnuK : ∀ i, C.logNormalizer i ∈ K := fun i => hRK _ (hnuR i)
  have htK : ∀ j, t j ∈ K := fun j => hRK _ (C.coordinates_mem j)
  have hdt : ∀ d : C.CoordinateIndex → Derivation k K Ω, C.IsDualDerivationBasis d → ∀ i j,
      d i ⟨t j, htK j⟩ = if i = j then C.logNormalizer j else 0 := fun d hd i j => hd i j _ rfl
  have hRes : ∀ d : C.CoordinateIndex → Derivation k K Ω, C.IsDualDerivationBasis d → ∀ i (f : K), (f : Ω) ∈ C.R →
      d i f / C.logNormalizer i ∈ C.R := by
    intro d hd i
    set E : Derivation k K Ω := (C.logNormalizer i)⁻¹ • d i with hE
    have hEa : ∀ f, E f = d i f / C.logNormalizer i := fun f => by
      rw [hE, Derivation.smul_apply, smul_eq_mul, div_eq_inv_mul]
    have s1 : ∀ x (hx : x ∈ A), E ⟨x, hAK hx⟩ ∈ C.R := by
      refine derivation_mem_of_generators_mem E C.R hAK (hAT.trans hTR) ?_
      rintro _ ⟨j, rfl⟩
      rw [hEa, hdt d hd i j]
      split_ifs with hij
      · subst hij; rw [div_self (hnu0 i)]; exact C.R.one_mem
      · rw [zero_div]; exact C.R.zero_mem
    set τK : C.CoordinateIndex → K := fun j => ⟨t j, htK j⟩ with hτK
    set p : Polynomial K := G.map (MvPolynomial.aeval (R := k) τK).toRingHom with hp
    have hmA : ∀ c : MvPolynomial C.CoordinateIndex k, MvPolynomial.aeval t c ∈ A := fun c => by
      rw [hA, Algebra.adjoin_range_eq_range_aeval]; exact ⟨_, rfl⟩
    have hcoef : ∀ n, E (p.coeff n) ∈ C.R := by
      intro n
      have : p.coeff n = ⟨MvPolynomial.aeval t (G.coeff n), hAK (hmA _)⟩ := by
        apply Subtype.ext
        rw [hp, coeff_map]
        exact RingHom.congr_fun (algebraMap_comp_mvPolynomialAeval K τK (fun _ => rfl)) (G.coeff n)
      rw [this]; exact s1 _ (hmA _)
    have sθ : E ⟨θ, hθK⟩ ∈ C.R := by
      have hder := Desingularization.SemistableReduction.ImmediateExtensions.DerivationBound.apply_eval E p ⟨θ, hθK⟩
      have hp0 : eval (⟨θ, hθK⟩ : K) p = 0 :=
        Subtype.ext (by rw [hp, coe_eval_map_mvPolynomialAeval K τK (fun _ => rfl)]; exact h0)
      have hu : ((eval (⟨θ, hθK⟩ : K) (derivative p) : K) : Ω) =
          ((derivative G).map (MvPolynomial.aeval (R := k) t).toRingHom).eval θ := by
        rw [hp, derivative_map, coe_eval_map_mvPolynomialAeval K τK (fun _ => rfl)]
      rw [hp0, map_zero, hu] at hder
      have h1' : w (((derivative G).map (MvPolynomial.aeval (R := k) t).toRingHom).eval θ) = 1 := by
        have := h1; rwa [derivative_map] at this
      set u := ((derivative G).map (MvPolynomial.aeval (R := k) t).toRingHom).eval θ with hu_def
      have hu0 : u ≠ 0 := fun e => by rw [e, map_zero] at h1'; exact zero_ne_one h1'
      have huR : u ∈ C.R := by
        refine hTR (Desingularization.SemistableReduction.LocalMonomialization.eval_mem (fun n => ?_) hθT)
        rw [coeff_map]; exact hAT (hmA _)
      have hux : u * E ⟨θ, hθK⟩ = -eval θ (Desingularization.SemistableReduction.ImmediateExtensions.DerivationBound.derivCoeffPoly E p) := by linear_combination -hder
      have e : E ⟨θ, hθK⟩ = -eval θ (Desingularization.SemistableReduction.ImmediateExtensions.DerivationBound.derivCoeffPoly E p) * u⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq₀ hu0, mul_comm]; exact hux
      rw [e]
      exact mul_mem (neg_mem (derivCoeffPoly_eval_mem E p θ C.R (hTR hθT) hcoef)) (C.inv_mem huR h1')
    have s2 : ∀ x (hx : x ∈ T), E ⟨x, hTK hx⟩ ∈ C.R := by
      refine derivation_mem_of_generators_mem E C.R hTK hTR ?_
      rintro s (rfl | ⟨j, rfl⟩)
      · exact sθ
      · exact s1 _ (Algebra.subset_adjoin ⟨j, rfl⟩)
    intro f hf
    rw [← hEa]
    have hf' := hf
    rw [hR] at hf'
    obtain ⟨g, hg, h, hh, hh1, e⟩ := hf'
    have h0' : h ≠ 0 := fun e0 => by rw [e0, map_zero] at hh1; exact zero_ne_one hh1
    have : f = ⟨g, hTK hg⟩ / ⟨h, hTK hh⟩ := Subtype.ext (by rw [e]; rfl)
    subst this
    rw [derivation_div E _ _ h0', div_eq_mul_inv]
    exact mul_mem (sub_mem (s2 g hg) (mul_mem hf (s2 h hh))) (C.inv_mem (hTR hh) hh1)
  refine ⟨?_, fun d hd => ⟨?_, hRes d hd, ?_, ?_, ?_⟩⟩
  · choose D hD using fun i => exists_derivation_adjoin_apply_generator hind i (C.logNormalizer i)
    choose d' hd' using fun i => (Desingularization.SemistableReduction.ImmediateExtensions.DerivationBound.exists_extend_and_ext_of_isSeparable hK1 hsep).1 (D i)
    refine ⟨d', fun i j f hf => ?_⟩
    have e : f = ⟨t j, hK1 (IntermediateField.subset_adjoin k _ ⟨j, rfl⟩)⟩ := Subtype.ext hf
    subst e
    rw [hd' i ⟨t j, IntermediateField.subset_adjoin k _ ⟨j, rfl⟩⟩, hD]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  · intro i f hf
    have e : d i f = d i f / C.logNormalizer i * C.logNormalizer i := (div_mul_cancel₀ _ (hnu0 i)).symm
    rw [e]; exact mul_mem (hRes d hd i f hf) (hnuR i)
  · intro i f
    refine Desingularization.SemistableReduction.ImmediateExtensions.DerivationBound.apply_mem_of_isSeparable hK1 (d i) f (hsep f f.2) K le_rfl
      (derivation_adjoin_mem_of_algebraAdjoin_mem (d i) hK1 K le_rfl fun x hx => ?_)
    refine derivation_mem_of_generators_mem (d i) K.toSubalgebra hAK hAK ?_ x hx
    rintro _ ⟨j, rfl⟩
    rw [hdt d hd i j]
    split_ifs
    · exact hnuK j
    · exact K.zero_mem
  · intro d' hd'
    funext i
    exact sub_eq_zero.1 (derivation_eq_zero_of_isSeparable_of_generators hK1 hsep (d' i - d i) fun j h => by
      rw [Derivation.sub_apply, hd' i j _ rfl, hd i j _ rfl, sub_self])
  · intro D τ hτ f
    have hsum : ∀ x, (∑ i, (D (τ i) / C.logNormalizer i) • d i) x = ∑ i, D (τ i) / C.logNormalizer i * d i x := by
      intro x
      show (Derivation.coeFnAddMonoidHom (∑ i, (D (τ i) / C.logNormalizer i) • d i)) x = _
      rw [map_sum, Finset.sum_apply]
      rfl
    have hz := derivation_eq_zero_of_isSeparable_of_generators hK1 hsep (D - ∑ i, (D (τ i) / C.logNormalizer i) • d i) (fun j h => by
      rw [Derivation.sub_apply, hsum, Finset.sum_eq_single j
        (fun i _ hij => by rw [hd i j _ rfl, if_neg hij, mul_zero]) (by simp), hd j j _ rfl, if_pos rfl,
        div_mul_cancel₀ _ (hnu0 j)]
      have : τ j = ⟨t j, h⟩ := Subtype.ext (hτ j)
      rw [this, sub_self])
    have := congrArg (fun E : Derivation k K Ω => E f) hz
    simp only [Derivation.sub_apply, Derivation.zero_apply, hsum] at this
    exact sub_eq_zero.1 this

end Desingularization.SemistableReduction.Charts
