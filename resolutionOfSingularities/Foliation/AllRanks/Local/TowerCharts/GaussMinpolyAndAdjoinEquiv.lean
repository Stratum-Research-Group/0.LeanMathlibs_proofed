import Foliation.AllRanks.Local.TowerCharts.TowerChartRationalPieces
import Foliation.CodimOne.CurvesInputs.LiftedCenterConjugates
import Foliation.CodimOne.CurvesInputs.LiftedResidueAlgebra

universe u

namespace Foliation.AllRanks.Local.TowerCharts

open Curves.LocalToGlobal StrictHenselianSetting Curves.Local.Derivations Polynomial

open IntermediateField.algebraAdjoinAdjoin in

theorem aeval_minpoly_eq_zero_of_irreducible {K Ω' : Type*} [Field K] [Field Ω'] [Algebra K Ω'] (s : Set Ω')
    (hs : AlgebraicIndependent K ((↑) : s → Ω')) (Q : Polynomial (Algebra.adjoin K s)) (hQ : Irreducible Q)
    {a : Ω'} (ha : aeval a Q = 0) {β : Ω'} (hβ : aeval β Q = 0) :
    minpoly (IntermediateField.adjoin K s) a ≠ 0 ∧ aeval β (minpoly (IntermediateField.adjoin K s) a) = 0 := by
  classical
  let e1 : MvPolynomial s K ≃ₐ[K] Algebra.adjoin K s :=
    hs.aevalEquiv.trans (Subalgebra.equivOfEq _ _ (by rw [Subtype.range_coe]))
  have : UniqueFactorizationMonoid (Algebra.adjoin K s) :=
    MulEquiv.uniqueFactorizationMonoid e1.toMulEquiv inferInstance
  letI := UniqueFactorizationMonoid.strongNormalizationMonoid (α := Algebra.adjoin K s)
  letI : NormalizedGCDMonoid (Algebra.adjoin K s) := UniqueFactorizationMonoid.toNormalizedGCDMonoid _
  have hQ0 : Q ≠ 0 := hQ.ne_zero
  have hdeg : Q.natDegree ≠ 0 := by
    intro h0
    have hc := Polynomial.eq_C_of_natDegree_eq_zero h0
    rw [hc, aeval_C] at ha
    have h1 : Q.coeff 0 = 0 := Subtype.ext ha
    apply hQ0; rw [hc, h1, _root_.map_zero]
  have hprim := hQ.isPrimitive hdeg
  have hQF : Irreducible (Q.map (algebraMap (Algebra.adjoin K s) (IntermediateField.adjoin K s))) :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hprim).1 hQ
  have haF : aeval a (Q.map (algebraMap (Algebra.adjoin K s) (IntermediateField.adjoin K s))) = 0 := by
    rw [aeval_map_algebraMap]; exact ha
  have hm := minpoly.eq_of_irreducible hQF haF
  have hinj : Function.Injective (algebraMap (Algebra.adjoin K s) (IntermediateField.adjoin K s)) :=
    IsFractionRing.injective _ _
  refine ⟨?_, ?_⟩
  · rw [← hm]
    refine mul_ne_zero ((Polynomial.map_ne_zero_iff hinj).2 hQ0) ?_
    rw [Ne, Polynomial.C_eq_zero, inv_eq_zero]
    exact Polynomial.leadingCoeff_ne_zero.2 ((Polynomial.map_ne_zero_iff hinj).2 hQ0)
  · rw [← hm, _root_.map_mul, aeval_map_algebraMap, hβ, zero_mul]

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {S : StrictHenselianSetting k Ω E}

theorem up_mem_adjoin_image (hS : S.IsStandardRings) (h1 : CoefficientFieldLifts S) {s : Set Ω} (hs : s ⊆ algClosureInCompletion S.residueField) :
    ∀ z ∈ Algebra.adjoin k s, z ∈ algClosureInCompletion S.residueField ∧ S.residueEvalInv z ∈ Algebra.adjoin k (S.residueEvalInv '' s) := by
  intro z hz
  induction hz using Algebra.adjoin_induction with
  | mem x hx => exact ⟨hs hx, Algebra.subset_adjoin ⟨x, hx, rfl⟩⟩
  | algebraMap r =>
    exact ⟨(algClosureInCompletion S.residueField).algebraMap_mem r, by rw [CodimOne.CurvesInputs.up_algebraMap_of_coefficientFieldLifts_of_isStdRg h1 hS]; exact Subalgebra.algebraMap_mem _ r⟩
  | add x y _ _ hx hy =>
    exact ⟨add_mem hx.1 hy.1, by rw [CodimOne.CurvesInputs.up_add_of_coefficientFieldLifts_of_isStdRg h1 hS hx.1 hy.1]; exact add_mem hx.2 hy.2⟩
  | mul x y _ _ hx hy =>
    exact ⟨mul_mem hx.1 hy.1, by rw [CodimOne.CurvesInputs.up_mul_of_coefficientFieldLifts_of_isStdRg h1 hS hx.1 hy.1]; exact mul_mem hx.2 hy.2⟩

theorem ev_mem_adjoin_of_mem_adjoin_image_up (hS : S.IsStandardRings) (h1 : CoefficientFieldLifts S) {s : Set Ω} (hs : s ⊆ algClosureInCompletion S.residueField) :
    ∀ w ∈ Algebra.adjoin k (S.residueEvalInv '' s), w ∈ S.liftFieldAlgClosure ∧ S.residueEval w ∈ Algebra.adjoin k s := by
  intro w hw
  induction hw using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨CodimOne.CurvesInputs.up_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1 (hs hy), by rw [CodimOne.CurvesInputs.ev_up_of_coefficientFieldLifts h1 (hs hy)]; exact Algebra.subset_adjoin hy⟩
  | algebraMap r => exact ⟨CodimOne.CurvesInputs.algebraMap_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1 r, by rw [hS.residueEval_algebraMap]; exact Subalgebra.algebraMap_mem _ r⟩
  | add x y _ _ hx hy =>
    exact ⟨CodimOne.CurvesInputs.add_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1 hx.1 hy.1, by rw [hS.residueEval_add _ hx.1.1 _ hy.1.1]; exact add_mem hx.2 hy.2⟩
  | mul x y _ _ hx hy =>
    exact ⟨CodimOne.CurvesInputs.mul_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1 hx.1 hy.1, by rw [hS.residueEval_mul _ hx.1.1 _ hy.1.1]; exact mul_mem hx.2 hy.2⟩

noncomputable def adjoinEquiv_up (hS : S.IsStandardRings) (h1 : CoefficientFieldLifts S) {s : Set Ω} (hs : s ⊆ algClosureInCompletion S.residueField) :
    Algebra.adjoin k s ≃+* Algebra.adjoin k (S.residueEvalInv '' s) where
  toFun z := ⟨S.residueEvalInv z, (up_mem_adjoin_image hS h1 hs z z.2).2⟩
  invFun w := ⟨S.residueEval w, (ev_mem_adjoin_of_mem_adjoin_image_up hS h1 hs w w.2).2⟩
  left_inv z := Subtype.ext (CodimOne.CurvesInputs.ev_up_of_coefficientFieldLifts h1 (up_mem_adjoin_image hS h1 hs z z.2).1)
  right_inv w := Subtype.ext (up_ev_of_mem_liftFieldAlgClosure_of_coefficientFieldLifts_of_isStdRg h1 hS (ev_mem_adjoin_of_mem_adjoin_image_up hS h1 hs w w.2).1)
  map_mul' x y := Subtype.ext (CodimOne.CurvesInputs.up_mul_of_coefficientFieldLifts_of_isStdRg h1 hS (up_mem_adjoin_image hS h1 hs x x.2).1 (up_mem_adjoin_image hS h1 hs y y.2).1)
  map_add' x y := Subtype.ext (CodimOne.CurvesInputs.up_add_of_coefficientFieldLifts_of_isStdRg h1 hS (up_mem_adjoin_image hS h1 hs x x.2).1 (up_mem_adjoin_image hS h1 hs y y.2).1)

theorem coe_adjoinEquiv_up (hS : S.IsStandardRings) (h1 : CoefficientFieldLifts S) {s : Set Ω} (hs : s ⊆ algClosureInCompletion S.residueField) (z : Algebra.adjoin k s) :
    ((adjoinEquiv_up hS h1 hs z : Algebra.adjoin k (S.residueEvalInv '' s)) : E) = S.residueEvalInv z := rfl

theorem aeval_map_up (hS : S.IsStandardRings) (h1 : CoefficientFieldLifts S) {s : Set Ω} (hs : s ⊆ algClosureInCompletion S.residueField) {T : Subalgebra k E}
    (Ψ : Algebra.adjoin k s →+* T) (hΨ : ∀ z, (Ψ z : E) = S.residueEvalInv z) (Q : Polynomial (Algebra.adjoin k s))
    {x : Ω} (hx : x ∈ algClosureInCompletion S.residueField) : aeval (S.residueEvalInv x) (Q.map Ψ) = S.residueEvalInv (aeval x Q) := by
  have hn : (Q.map Ψ).natDegree < Q.natDegree + 1 := Nat.lt_succ_of_le Polynomial.natDegree_map_le
  have hc : ∀ i, ((Q.coeff i : Algebra.adjoin k s) : Ω) ∈ algClosureInCompletion S.residueField := fun i =>
    (up_mem_adjoin_image hS h1 hs _ (Q.coeff i).2).1
  rw [aeval_eq_sum_range (p := Q), aeval_eq_sum_range' hn, Foliation.Curves.LocalToGlobal.StrictHenselianSetting.residueEvalInv_sum_of_isStandardRings hS h1 _ _ (fun i _ => ?_)]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Polynomial.coeff_map, Algebra.smul_def, Algebra.smul_def]
    show ((Ψ (Q.coeff i) : T) : E) * S.residueEvalInv x ^ i = S.residueEvalInv (((Q.coeff i : Algebra.adjoin k s) : Ω) * x ^ i)
    rw [hΨ, CodimOne.CurvesInputs.up_mul_of_coefficientFieldLifts_of_isStdRg h1 hS (hc i) (pow_mem hx i), up_pow_of_coefficientFieldLifts_of_isStdRg h1 hS hx]
  · rw [Algebra.smul_def]; exact mul_mem (hc i) (pow_mem hx i)

end Foliation.AllRanks.Local.TowerCharts
