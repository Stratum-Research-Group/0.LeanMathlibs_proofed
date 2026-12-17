import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HahnSeriesFields.MonomialBasisChange
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ProductChartEstimates
open Set MvPolynomial IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction

universe u

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem aeval_mem_intermediateField {K₀ : IntermediateField k (Ω)} {ι : Type*} {Y : ι → Ω}
    (hY : ∀ i, Y i ∈ K₀) (P : MvPolynomial ι k) : aeval Y P ∈ K₀ := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact K₀.algebraMap_mem a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hY i)

theorem laurentMonomial_mem_intermediateField {K₀ : IntermediateField k (Ω)} {ι : Type} [Fintype ι] {Y : ι → Ω}
    (hY : ∀ i, Y i ∈ K₀) (a : ι → ℤ) : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial Y a ∈ K₀ := by
  unfold Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial; exact prod_mem fun i _ => zpow_mem (hY i) _

namespace ZetaMonomial
variable {r₀ jT : ℕ} {x : Fin r₀ → Ω} {T : Fin jT → Ω} (D : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.MonomialBasisChange k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) x T)

noncomputable def zetaMonomialExponent (m : Fin D.c' → ℕ) : Fin r₀ ⊕ Fin jT → ℤ := ∑ l, (m l : ℤ) • D.b (Sum.inr l)

noncomputable def zetaMonomialConstant (m : Fin D.c' → ℕ) : k := ∏ l, D.sz l ^ m l

theorem zetaMonomialConstant_ne_zero (m : Fin D.c' → ℕ) : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.ZetaMonomial.zetaMonomialConstant D m ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (D.hsz l)

theorem valuation_prod_unitVar_pow (m : Fin D.c' → ℕ) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (∏ l, D.unitVar l ^ m l) = 1 := by
  rw [map_prod]; exact Finset.prod_eq_one fun l _ => by rw [map_pow, D.valuation_unitVar l, one_pow]

variable (hu : ∀ o, Sum.elim x T o ≠ 0)
include hu

theorem prod_unitVar_pow_eq (m : Fin D.c' → ℕ) :
    ∏ l, D.unitVar l ^ m l = algebraMap k Ω (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.ZetaMonomial.zetaMonomialConstant D m) * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim x T) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.ZetaMonomial.zetaMonomialExponent D m) := by
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.ZetaMonomial.zetaMonomialExponent, Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.ValueMapKernels.laurentMonomial_sum hu, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.ZetaMonomial.zetaMonomialConstant, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial_zsmul, zpow_natCast, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.MonomialBasisChange.unitVar, mul_pow, map_pow]

omit hu in
theorem laurentMonomial_zetaMonomialExponent_eq_mul (m : Fin D.c' → ℕ) : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim x T) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.ZetaMonomial.zetaMonomialExponent D m) =
    Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial x (fun j => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.ZetaMonomial.zetaMonomialExponent D m (Sum.inl j)) * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial T (fun i => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.ZetaMonomial.zetaMonomialExponent D m (Sum.inr i)) := by
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.laurentMonomial_sum_eq_prod_mul_prod]; rfl

theorem eq_of_zetaMonomialExponent_inr_eq (hVx : Desingularization.SemistableReduction.TerminalPresentations.ValuesMulIndependent k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) x) {m m' : Fin D.c' → ℕ}
    (h : (fun i => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.ZetaMonomial.zetaMonomialExponent D m (Sum.inr i)) = (fun i => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.ZetaMonomial.zetaMonomialExponent D m' (Sum.inr i))) : m = m' := by
  have hx : ∀ i, x i ≠ 0 := fun i => hu (Sum.inl i)
  have hT : ∀ i, T i ≠ 0 := fun i => hu (Sum.inr i)
  have e1 := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.ZetaMonomial.valuation_prod_unitVar_pow D m
  have e2 := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.ZetaMonomial.valuation_prod_unitVar_pow D m'
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.ZetaMonomial.prod_unitVar_pow_eq D hu, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.ZetaMonomial.laurentMonomial_zetaMonomialExponent_eq_mul D, map_mul, map_mul] at e1 e2
  rw [h] at e1
  have ht : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial T (fun i => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.ZetaMonomial.zetaMonomialExponent D m' (Sum.inr i))) ≠ 0 := (Valuation.ne_zero_iff _).2 (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial_ne_zero hT _)
  have hs : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (algebraMap k Ω (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.ZetaMonomial.zetaMonomialConstant D m)) ≠ 0 := (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.ZetaMonomial.zetaMonomialConstant_ne_zero D m))
  have hA' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial x (fun j => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.ZetaMonomial.zetaMonomialExponent D m' (Sum.inl j))) ≠ 0 := (Valuation.ne_zero_iff _).2 (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial_ne_zero hx _)
  have h3 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (algebraMap k Ω (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.ZetaMonomial.zetaMonomialConstant D m)) * Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial x (fun j => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.ZetaMonomial.zetaMonomialExponent D m (Sum.inl j))) =
      Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (algebraMap k Ω (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.ZetaMonomial.zetaMonomialConstant D m')) * Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial x (fun j => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.ZetaMonomial.zetaMonomialExponent D m' (Sum.inl j))) :=
    mul_right_cancel₀ ht (by rw [mul_assoc, e1, mul_assoc, e2])
  set a : Fin r₀ → ℤ := (fun j => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.ZetaMonomial.zetaMonomialExponent D m (Sum.inl j)) + -(fun j => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.ZetaMonomial.zetaMonomialExponent D m' (Sum.inl j)) with ha
  have hm : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial x a = Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial x (fun j => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.ZetaMonomial.zetaMonomialExponent D m (Sum.inl j)) * (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial x (fun j => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.ZetaMonomial.zetaMonomialExponent D m' (Sum.inl j)))⁻¹ := by
    rw [ha, Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial_add hx, Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial_neg]
  have hw : ∏ i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (x i) ^ a i = ((Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω).comap (algebraMap k Ω)) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.ZetaMonomial.zetaMonomialConstant D m' / Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.ZetaMonomial.zetaMonomialConstant D m) := by
    have h4 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial x a) = ∏ i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (x i) ^ a i := by
      rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial, map_prod]; exact Finset.prod_congr rfl fun i _ => map_zpow₀ _ _ _
    rw [← h4, hm, Valuation.comap_apply, map_div₀, map_div₀, map_mul, map_inv₀, eq_div_iff hs, mul_comm, ← mul_assoc, h3,
      mul_assoc, mul_inv_cancel₀ hA', mul_one]
  have ha0 := hVx.2 a _ (div_ne_zero (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.ZetaMonomial.zetaMonomialConstant_ne_zero D m') (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.ZetaMonomial.zetaMonomialConstant_ne_zero D m)) hw
  have hV : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.ZetaMonomial.zetaMonomialExponent D m = Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.ZetaMonomial.zetaMonomialExponent D m' := by
    funext o
    cases o with
    | inl j =>
      have := congrFun ha0 j
      simp only [ha, Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at this
      linarith
    | inr i => exact congrFun h i
  have hli : LinearIndependent ℤ (D.b ∘ Sum.inr) := D.b.linearIndependent.comp _ Sum.inr_injective
  have hs : ∑ l, ((m l : ℤ) - m' l) • (D.b ∘ Sum.inr) l = 0 := by
    simp only [Function.comp_apply, sub_smul, Finset.sum_sub_distrib]
    have := hV; unfold Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.ZetaMonomial.zetaMonomialExponent at this; rw [this, sub_self]
  have hz := Fintype.linearIndependent_iff.1 hli _ hs
  funext l
  have := hz l
  omega

end ZetaMonomial

def lastVarsExponent (n c : ℕ) (d : Fin (n + c) →₀ ℕ) : Fin c → ℕ := fun l => d (Fin.natAdd n l)

noncomputable def firstVarsExponent (n c : ℕ) (d : Fin (n + c) →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => d (Fin.castAdd c j)

theorem eq_of_lastVarsExponent_eq_of_firstVarsExponent_eq {n c : ℕ} {d d' : Fin (n + c) →₀ ℕ} (h1 : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.lastVarsExponent n c d = Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.lastVarsExponent n c d') (h2 : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.firstVarsExponent n c d = Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.firstVarsExponent n c d') : d = d' := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun l => ?_) i
  · have := congrArg (fun f : Fin n →₀ ℕ => f j) h2
    simpa [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.firstVarsExponent] using this
  · exact congrFun h1 l

open Classical in
noncomputable def coeffInLastVars {n c : ℕ} (P : MvPolynomial (Fin (n + c)) k) (m : Fin c → ℕ) : MvPolynomial (Fin n) k :=
  ∑ d ∈ P.support.filter (fun d => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.lastVarsExponent n c d = m), monomial (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.firstVarsExponent n c d) (P.coeff d)

open Classical in
theorem aeval_append_eq_sum_coeffInLastVars {n c : ℕ} (W : Fin n → Ω) (ζ : Fin c → Ω) (P : MvPolynomial (Fin (n + c)) k) :
    aeval (Fin.append W ζ) P = ∑ m ∈ P.support.image (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.lastVarsExponent n c), aeval W (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.coeffInLastVars P m) * ∏ l, ζ l ^ m l := by
  have h0 : aeval (Fin.append W ζ) P =
      ∑ d ∈ P.support, algebraMap k Ω (P.coeff d) * ∏ i, Fin.append W ζ i ^ d i := by
    rw [aeval_def, eval₂_eq']
  rw [h0, ← Finset.sum_fiberwise_of_maps_to (g := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.lastVarsExponent n c) (t := P.support.image (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.lastVarsExponent n c))
    (fun d hd => Finset.mem_image_of_mem _ hd)]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h1 : aeval W (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.coeffInLastVars P m) = ∑ d ∈ P.support.filter (fun d => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.lastVarsExponent n c d = m),
      algebraMap k Ω (P.coeff d) * ∏ j, W j ^ d (Fin.castAdd c j) := by
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.coeffInLastVars, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rfl
  rw [h1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hz : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.lastVarsExponent n c d = m := (Finset.mem_filter.1 hd).2
  rw [Fin.prod_univ_add, mul_assoc, ← hz]
  simp only [Fin.append_left, Fin.append_right, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.lastVarsExponent]

open Classical in
theorem valuation_coeff_coeffInLastVars_le_one {n c : ℕ} (vC : Valuation k ℝ≥0) (P : MvPolynomial (Fin (n + c)) k) (hP : ∀ d, vC (P.coeff d) ≤ 1)
    (m : Fin c → ℕ) (e : Fin n →₀ ℕ) : vC ((Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.coeffInLastVars P m).coeff e) ≤ 1 := by
  simp only [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.coeffInLastVars, coeff_sum, coeff_monomial]
  refine Valuation.map_sum_le _ fun d _ => ?_
  split_ifs
  · exact hP d
  · rw [map_zero]; exact zero_le

open Classical in
theorem coeff_coeffInLastVars {n c : ℕ} (P : MvPolynomial (Fin (n + c)) k) (d₀ : Fin (n + c) →₀ ℕ) :
    (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.coeffInLastVars P (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.lastVarsExponent n c d₀)).coeff (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.firstVarsExponent n c d₀) = P.coeff d₀ := by
  simp only [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.coeffInLastVars, coeff_sum, coeff_monomial]
  by_cases hd₀ : d₀ ∈ P.support
  · rw [Finset.sum_eq_single d₀]
    · simp
    · intro d hd hne
      rw [if_neg]; exact fun h => hne (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.eq_of_lastVarsExponent_eq_of_firstVarsExponent_eq (Finset.mem_filter.1 hd).2 h)
    · intro h; exact (h (Finset.mem_filter.2 ⟨hd₀, rfl⟩)).elim
  · rw [MvPolynomial.notMem_support_iff.1 hd₀]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [if_neg]
    intro h
    exact hd₀ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.eq_of_lastVarsExponent_eq_of_firstVarsExponent_eq (Finset.mem_filter.1 hd).2 h ▸ (Finset.mem_filter.1 hd).1)

theorem residuesAlgebraicIndependent_append_residueCoord_unitVar {K₀ : IntermediateField k (Ω)} (C₀ : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation (Ω)) K₀) {jT : ℕ}
    {T : Fin jT → Ω} (hT0 : ∀ i, T i ≠ 0)
    (hG : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation (Ω)) K₀.val T (fun i => ‖T i‖₊))
    (D : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.MonomialBasisChange k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) C₀.x T) (hu : ∀ o, Sum.elim C₀.x T o ≠ 0) :
    Desingularization.SemistableReduction.TerminalPresentations.ResiduesAlgebraicIndependent k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation (Ω)) (Fin.append C₀.W D.unitVar) := by
  classical
  intro P hP1 hPu
  obtain ⟨d₀, hd₀⟩ := hPu
  have hY : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (Fin.append C₀.W D.unitVar i) ≤ 1 := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun l => ?_) i
    · rw [Fin.append_left]; exact C₀.valuation_le_one (C₀.W_mem j)
    · rw [Fin.append_right, D.valuation_unitVar l]
  have hup : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (aeval (Fin.append C₀.W D.unitVar) P) ≤ 1 := Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.ProductCharts.valuation_aeval_le_one hY P hP1
  have hd₀s : d₀ ∈ P.support := by
    rw [MvPolynomial.mem_support_iff]; intro h; rw [h, map_zero] at hd₀; exact zero_ne_one hd₀
  have hres : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (aeval C₀.W (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.coeffInLastVars P (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.lastVarsExponent _ _ d₀))) = 1 :=
    C₀.resIndep (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.coeffInLastVars P (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.lastVarsExponent _ _ d₀)) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.valuation_coeff_coeffInLastVars_le_one _ P hP1 _) ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.firstVarsExponent _ _ d₀, by rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.coeff_coeffInLastVars]; exact hd₀⟩
  have hxK : ∀ i, C₀.x i ∈ K₀ := fun i => C₀.mem_field_of_mem_ring (C₀.x_mem i).1
  have hWK : ∀ l, C₀.W l ∈ K₀ := fun l => C₀.mem_field_of_mem_ring (C₀.W_mem l)
  let c : (Fin D.c' → ℕ) → K₀ := fun m =>
    ⟨aeval C₀.W (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.coeffInLastVars P m) * (algebraMap k Ω (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.ZetaMonomial.zetaMonomialConstant D m) * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial C₀.x (fun j => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.ZetaMonomial.zetaMonomialExponent D m (Sum.inl j))),
      mul_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.aeval_mem_intermediateField hWK _) (mul_mem (K₀.algebraMap_mem _) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.laurentMonomial_mem_intermediateField hxK _))⟩
  have hβ : Set.InjOn (fun m i => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.ZetaMonomial.zetaMonomialExponent D m (Sum.inr i)) (P.support.image (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.lastVarsExponent C₀.s D.c') : Set (Fin D.c' → ℕ)) :=
    fun m _ m' _ h => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.ZetaMonomial.eq_of_zetaMonomialExponent_inr_eq D hu C₀.valIndep h
  have hL := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.MonomialRefinement.norm_term_le_norm_sum_laurentMonomial hT0 hG (P.support.image (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.lastVarsExponent C₀.s D.c')) c (fun m i => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.ZetaMonomial.zetaMonomialExponent D m (Sum.inr i)) hβ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.lastVarsExponent _ _ d₀)
    (Finset.mem_image_of_mem _ hd₀s)
  have hterm : ∀ m, (c m : Ω) * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial T (fun i => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.ZetaMonomial.zetaMonomialExponent D m (Sum.inr i)) =
      aeval C₀.W (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.coeffInLastVars P m) * ∏ l, D.unitVar l ^ m l := fun m => by
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.ZetaMonomial.prod_unitVar_pow_eq D hu, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.ZetaMonomial.laurentMonomial_zetaMonomialExponent_eq_mul D]
    simp only [c]; ring
  simp only [hterm] at hL
  rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.aeval_append_eq_sum_coeffInLastVars, norm_mul, Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedPoint.normValuation_eq_one_iff.1 hres, Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedPoint.normValuation_eq_one_iff.1 (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.ZetaMonomial.valuation_prod_unitVar_pow D _), one_mul] at hL
  exact Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedPoint.normValuation_eq_one_iff.2 (le_antisymm (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedPoint.normValuation_le_one_iff.1 hup) hL)

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement
