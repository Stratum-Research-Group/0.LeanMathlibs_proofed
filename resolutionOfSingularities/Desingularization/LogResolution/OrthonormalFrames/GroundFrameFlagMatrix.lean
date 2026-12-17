import Desingularization.LogResolution.PurelyInseparableApproximation.DeckTransformation
import Desingularization.LogResolution.PurelyInseparableApproximation.OrthonormalFlagBasis
import Desingularization.LogResolution.UniformizationStates.FrameMatrices
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRange
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFiniteEquivalences
import Desingularization.LogResolution.OrthonormalFrames.GroundTaylorHom
import Desingularization.HahnEmbedding.ResidueAutomorphism
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.FlagMatrix
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
  {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ} {T : UltrametricSetting p η n n' j} (F : OrthonormalFlagFrame T)

lemma numGenerators_pos : 0 < F.M := by
  obtain ⟨a, ha, -⟩ := F.one
  exact lt_of_le_of_lt (Nat.zero_le _) (ha ▸ a.2)

lemma generators_zero : F.h ⟨0, numGenerators_pos F⟩ = 1 := by
  obtain ⟨a, ha, h1⟩ := F.one
  have : a = ⟨0, numGenerators_pos F⟩ := Fin.ext ha
  rw [← this]; exact h1

def flagMatrixCoeffField : Matrix (Fin F.M) (Fin F.M) T.K' := fun a l => ⟨F.A a l, F.A_mem a l⟩

lemma flagMatrixCoeffField_map_subtype : (flagMatrixCoeffField F).map (T.K'.subtype) = F.A := by
  ext a l; rfl

lemma det_flagMatrixCoeffField_ne_zero : (flagMatrixCoeffField F).det ≠ 0 := by
  rw [Matrix.det_of_lowerTriangular (flagMatrixCoeffField F) (fun i l h => ?_)]
  · refine Finset.prod_ne_zero_iff.mpr fun a _ => ?_
    intro h0
    exact (F.diag a).2 (congrArg Subtype.val h0)
  · exact Subtype.ext (F.tri i l h)

noncomputable def invFlagMatrix : Matrix (Fin F.M) (Fin F.M) P := ((flagMatrixCoeffField F)⁻¹).map (T.K'.subtype)

lemma invFlagMatrix_mem_coeffField (a l) : invFlagMatrix F a l ∈ T.K' := ((flagMatrixCoeffField F)⁻¹ a l).2

lemma invFlagMatrix_mul_flagMatrix : invFlagMatrix F * F.A = 1 := by
  have hu : IsUnit (flagMatrixCoeffField F).det := isUnit_iff_ne_zero.mpr (det_flagMatrixCoeffField_ne_zero F)
  rw [invFlagMatrix, ← flagMatrixCoeffField_map_subtype F, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ hu, Matrix.map_one _ (map_zero _) (map_one _)]

lemma basis_eq_flagMatrix_mulVec : F.x = F.A.mulVec (fun l => η (F.h l)) := by
  funext a; rw [F.x_eq a]; rfl

lemma map_generators_eq_invFlagMatrix_mulVec : (fun l => η (F.h l)) = (invFlagMatrix F).mulVec F.x := by
  rw [basis_eq_flagMatrix_mulVec F, Matrix.mulVec_mulVec, invFlagMatrix_mul_flagMatrix F, Matrix.one_mulVec]

lemma basis_zero : F.x ⟨0, numGenerators_pos F⟩ = 1 := by
  rw [F.x_eq]
  rw [Finset.sum_eq_single ⟨0, numGenerators_pos F⟩]
  · rw [generators_zero F, map_one, mul_one]
    have := F.A00 ⟨0, numGenerators_pos F⟩ rfl
    exact this
  · intro l _ hl
    rw [F.tri _ _ (by
      rw [Fin.lt_def]; exact Nat.pos_of_ne_zero fun h => hl (Fin.ext h)), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma sum_mul_map_generators_eq_sum_basis (c : Fin F.M → P) :
    ∑ l, c l * η (F.h l) = ∑ a, (Matrix.vecMul c (invFlagMatrix F)) a * F.x a := by
  have h1 : ∑ l, c l * η (F.h l) = c ⬝ᵥ (fun l => η (F.h l)) := rfl
  rw [h1, map_generators_eq_invFlagMatrix_mulVec F, Matrix.dotProduct_mulVec]
  rfl

lemma vecMul_invFlagMatrix_mem_coeffField {c : Fin F.M → P} (hc : ∀ l, c l ∈ T.K') (a) : Matrix.vecMul c (invFlagMatrix F) a ∈ T.K' := by
  simp only [Matrix.vecMul, dotProduct]
  exact T.K'.sum_mem fun l _ => T.K'.mul_mem (hc l) (invFlagMatrix_mem_coeffField F l a)

lemma eq_zero_of_sum_mul_map_generators_eq_zero {c : Fin F.M → P} (hc : ∀ l, c l ∈ T.K') (h0 : ∑ l, c l * η (F.h l) = 0) : c = 0 := by
  have hd : Matrix.vecMul c (invFlagMatrix F) = 0 := by
    funext a
    have h := F.orth (Matrix.vecMul c (invFlagMatrix F)) (vecMul_invFlagMatrix_mem_coeffField F hc) a
    rw [← sum_mul_map_generators_eq_sum_basis F c, h0, norm_zero] at h
    exact norm_le_zero_iff.mp h
  have : c = Matrix.vecMul (Matrix.vecMul c (invFlagMatrix F)) F.A := by
    rw [Matrix.vecMul_vecMul, invFlagMatrix_mul_flagMatrix F, Matrix.vecMul_one]
  rw [this, hd, Matrix.zero_vecMul]

end Desingularization.LogResolution.DeckTransformations.FlagMatrix

namespace Desingularization.LogResolution.DeckTransformations.FlagMatrix
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
  {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ} {T : UltrametricSetting p η n n' j} (F : OrthonormalFlagFrame T)

lemma map_baseGenerators_mem_coeffField (i : Fin T.l) : η (T.tb i) ∈ T.K' := by
  apply T.B₀_le
  rw [T.B0_eq]
  exact IntermediateField.subset_adjoin k _ ⟨i, rfl⟩

noncomputable def tGeneratorIndex (i : Fin T.l) : Fin F.M1 := (F.tb_mem i).choose

lemma dependentGenerators_tGeneratorIndex (i : Fin T.l) : F.h1 (tGeneratorIndex F i) = T.tb i := (F.tb_mem i).choose_spec

lemma relationCoeff_tGeneratorIndex (i : Fin T.l) (l : Fin F.M) :
    F.a (tGeneratorIndex F i) l = if l = ⟨0, numGenerators_pos F⟩ then η (T.tb i) else 0 := by
  set c : Fin F.M → P := fun l => F.a (tGeneratorIndex F i) l - if l = ⟨0, numGenerators_pos F⟩ then η (T.tb i) else 0 with hc
  have hcm : ∀ l, c l ∈ T.K' := fun l => by
    refine T.K'.sub_mem (F.a_mem _ _) ?_
    split_ifs
    · exact map_baseGenerators_mem_coeffField i
    · exact T.K'.zero_mem
  have hsum : ∑ l, c l * η (F.h l) = 0 := by
    simp only [hc, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, generators_zero F, map_one, mul_one]
    rw [← F.a_eq, dependentGenerators_tGeneratorIndex F i, sub_self]
  have := congrFun (eq_zero_of_sum_mul_map_generators_eq_zero F hcm hsum) l
  simp only [hc, Pi.zero_apply] at this
  exact sub_eq_zero.mp this

lemma relationCoeff_tGeneratorIndex_of_ne_zero (i : Fin T.l) (l : Fin F.M) (hl : (l : ℕ) ≠ 0) : F.a (tGeneratorIndex F i) l = 0 := by
  rw [relationCoeff_tGeneratorIndex F i l, if_neg fun h => hl (by rw [h])]

lemma relationCoeff_tGeneratorIndex_zero (i : Fin T.l) : F.a (tGeneratorIndex F i) ⟨0, numGenerators_pos F⟩ = η (T.tb i) := by
  rw [relationCoeff_tGeneratorIndex F i, if_pos rfl]

lemma exists_approxHom_exactBasis_eq_relationCoeff (i : Fin T.an.e0) : ∃ i', (T.an.al (T.an.s0 i) : P) = F.a (tGeneratorIndex F i') ⟨0, numGenerators_pos F⟩ := by
  obtain ⟨i', hi'⟩ := T.s0_mem i
  refine ⟨i', ?_⟩
  rw [relationCoeff_tGeneratorIndex_zero F i', T.an.al_s0 i, ← hi']
  rfl

noncomputable def varPBasisIndex (b : Fin T.an.e'') : Fin F.M ⊕ Fin F.M1 := by
  classical
  exact if h : ∃ l, F.h l = T.an.ss b then Sum.inl h.choose
    else Sum.inr ((F.ss_mem b).resolve_left h).choose

lemma sum_elim_varPBasisIndex (b : Fin T.an.e'') : Sum.elim F.h F.h1 (varPBasisIndex F b) = T.an.ss b := by
  classical
  unfold varPBasisIndex
  split_ifs with h
  · exact h.choose_spec
  · exact ((F.ss_mem b).resolve_left h).choose_spec

noncomputable def varPBasisRow (b : Fin T.an.e'') : Fin F.M → P :=
  Sum.elim (fun l => (Pi.single l 1 : Fin F.M → P)) (fun r => F.a r) (varPBasisIndex F b)

lemma varPBasisRow_mem_coeffField (b : Fin T.an.e'') (l : Fin F.M) : varPBasisRow F b l ∈ T.K' := by
  unfold varPBasisRow
  rcases varPBasisIndex F b with l' | r
  · simp only [Sum.elim_inl, Pi.single_apply]
    split_ifs
    · exact T.K'.one_mem
    · exact T.K'.zero_mem
  · exact F.a_mem r l

lemma sum_varPBasisRow_mul_map_generators (b : Fin T.an.e'') : ∑ l, varPBasisRow F b l * η (F.h l) = η (T.an.ss b : K) := by
  have hs := sum_elim_varPBasisIndex F b
  unfold varPBasisRow
  rcases hI : varPBasisIndex F b with l' | r
  · rw [hI] at hs
    simp only [Sum.elim_inl] at hs ⊢
    rw [← hs]
    simp [Pi.single_apply]
  · rw [hI] at hs
    simp only [Sum.elim_inr] at hs ⊢
    rw [← hs, F.a_eq]

noncomputable def varPBasisCoords (b : Fin T.an.e'') : Fin F.M → P :=
  Matrix.vecMul (varPBasisRow F b - (T.an.al (T.an.ss b) : P) • (Pi.single ⟨0, numGenerators_pos F⟩ 1 : Fin F.M → P)) (invFlagMatrix F)

lemma varPBasisCoords_mem_coeffField (b : Fin T.an.e'') (a : Fin F.M) : varPBasisCoords F b a ∈ T.K' := by
  refine vecMul_invFlagMatrix_mem_coeffField F (fun l => ?_) a
  refine T.K'.sub_mem (varPBasisRow_mem_coeffField F b l) ?_
  simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  split_ifs
  · exact T.K'.mul_mem (T.an.al _).2 T.K'.one_mem
  · exact T.K'.mul_mem (T.an.al _).2 T.K'.zero_mem

lemma vecMul_varPBasisCoords_flagMatrix (b : Fin T.an.e'') : Matrix.vecMul (varPBasisCoords F b) F.A =
    varPBasisRow F b - (T.an.al (T.an.ss b) : P) • (Pi.single ⟨0, numGenerators_pos F⟩ 1 : Fin F.M → P) := by
  rw [varPBasisCoords, Matrix.vecMul_vecMul, invFlagMatrix_mul_flagMatrix F, Matrix.vecMul_one]

lemma sum_varPBasisCoords_mul_basis (b : Fin T.an.e'') : ∑ a, varPBasisCoords F b a * F.x a = η (T.an.ss b : K) - T.an.al (T.an.ss b) := by
  have h := sum_mul_map_generators_eq_sum_basis F (varPBasisRow F b - (T.an.al (T.an.ss b) : P) • (Pi.single ⟨0, numGenerators_pos F⟩ 1 : Fin F.M → P))
  change _ = ∑ a, varPBasisCoords F b a * F.x a at h
  rw [← h]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, sum_varPBasisRow_mul_map_generators F b,
    Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    generators_zero F, map_one]

lemma norm_varPBasisCoords_le (b : Fin T.an.e'') (a : Fin F.M) : ‖varPBasisCoords F b a‖ ≤ T.an.ρ := by
  have h := F.orth (varPBasisCoords F b) (varPBasisCoords_mem_coeffField F b) a
  rw [sum_varPBasisCoords_mul_basis F b] at h
  exact h.trans (T.an.al_ss b)

end Desingularization.LogResolution.DeckTransformations.FlagMatrix

namespace Desingularization.LogResolution.DeckTransformations.FlagMatrix
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
  {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ} {T : UltrametricSetting p η n n' j} (F : OrthonormalFlagFrame T)

noncomputable def evalGenerators : MvPolynomial (Fin F.M ⊕ Fin F.M1) T.an.kst →+* K :=
  MvPolynomial.eval₂Hom T.an.kst.subtype (Sum.elim F.h F.h1)

lemma range_evalGenerators : (evalGenerators F).range = F.Aring := by
  rw [F.Aring_eq]
  apply le_antisymm
  · rintro _ ⟨Q, rfl⟩
    induction Q using MvPolynomial.induction_on with
    | C a => exact Subring.subset_closure (Or.inl (Or.inl (by simpa [evalGenerators] using a.2)))
    | add f g hf hg => rw [map_add]; exact Subring.add_mem _ hf hg
    | mul_X f i hf =>
      rw [map_mul]
      refine Subring.mul_mem _ hf (Subring.subset_closure ?_)
      rcases i with l | r
      · exact Or.inl (Or.inr ⟨l, by simp [evalGenerators]⟩)
      · exact Or.inr ⟨r, by simp [evalGenerators]⟩
  · rw [Subring.closure_le]
    rintro g ((hg | ⟨l, rfl⟩) | ⟨r, rfl⟩)
    · exact ⟨MvPolynomial.C ⟨g, hg⟩, by simp [evalGenerators]⟩
    · exact ⟨MvPolynomial.X (Sum.inl l), by simp [evalGenerators]⟩
    · exact ⟨MvPolynomial.X (Sum.inr r), by simp [evalGenerators]⟩

lemma evalGenerators_mem_generatedRing (Q) : evalGenerators F Q ∈ F.Aring := by rw [← range_evalGenerators F]; exact ⟨Q, rfl⟩

lemma exists_evalGenerators_eq {g : K} (hg : g ∈ F.Aring) : ∃ Q, evalGenerators F Q = g := by
  rw [← range_evalGenerators F] at hg; exact hg

lemma evalGenerators_eq_zero_iff (Q) : evalGenerators F Q = 0 ↔ Q ∈ Ideal.span (Set.range F.f) := F.f_ker Q

noncomputable def ringPBasisCard : ℕ := F.ypb.choose

noncomputable def ringPBasis : Fin (ringPBasisCard F) → K := F.ypb.choose_spec.choose

lemma ringPBasis_mem_generatedRing (i) : ringPBasis F i ∈ F.Aring := F.ypb.choose_spec.choose_spec.1 i

lemma existsUnique_ringPBasis_expansion : ∀ g ∈ F.Aring, ∃! r : (Fin T.l ⊕ Fin (ringPBasisCard F) → Fin p) → K,
    (∀ I, r I ∈ F.Aring) ∧ g = ∑ I, (∏ i, (Sum.elim T.tb (ringPBasis F)) i ^ ((I i : ℕ))) * r I ^ p :=
  F.ypb.choose_spec.choose_spec.2

noncomputable def ringPBasisPoly (b : Fin (ringPBasisCard F)) : MvPolynomial (Fin F.M ⊕ Fin F.M1) T.an.kst :=
  (exists_evalGenerators_eq F (ringPBasis_mem_generatedRing F b)).choose

lemma evalGenerators_ringPBasisPoly (b) : evalGenerators F (ringPBasisPoly F b) = ringPBasis F b := (exists_evalGenerators_eq F (ringPBasis_mem_generatedRing F b)).choose_spec

lemma exists_sub_sum_mem_span_relations (Q : MvPolynomial (Fin F.M ⊕ Fin F.M1) T.an.kst) :
    ∃ c : (Fin T.l → Fin p) → (Fin (ringPBasisCard F) → Fin p) → MvPolynomial (Fin F.M ⊕ Fin F.M1) T.an.kst,
    Q - ∑ I, ∑ J, (∏ i, MvPolynomial.X (Sum.inr (tGeneratorIndex F i)) ^ (I i : ℕ)) * (∏ b, ringPBasisPoly F b ^ (J b : ℕ)) * c I J ^ p ∈
      Ideal.span (Set.range F.f) := by
  classical
  obtain ⟨r, ⟨hrA, hr⟩, -⟩ := existsUnique_ringPBasis_expansion F (evalGenerators F Q) (evalGenerators_mem_generatedRing F Q)
  choose cQ hcQ using fun I => exists_evalGenerators_eq F (hrA I)
  refine ⟨fun I J => cQ (Equiv.sumArrowEquivProdArrow _ _ _ |>.symm (I, J)), ?_⟩
  set e := Equiv.sumArrowEquivProdArrow (Fin T.l) (Fin (ringPBasisCard F)) (Fin p) with he
  set g : (Fin T.l ⊕ Fin (ringPBasisCard F) → Fin p) → K :=
    fun I => (∏ i, (Sum.elim T.tb (ringPBasis F)) i ^ ((I i : ℕ))) * r I ^ p with hg
  rw [← evalGenerators_eq_zero_iff, map_sub, sub_eq_zero, hr]
  change ∑ I, g I = _
  rw [← e.symm.sum_comp g, Fintype.sum_prod_type, map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  simp only [hg, map_mul, map_prod, map_pow, hcQ]
  rw [Fintype.prod_sum_type]
  congr 1
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp [evalGenerators, dependentGenerators_tGeneratorIndex F i, he, Equiv.sumArrowEquivProdArrow]
  · refine Finset.prod_congr rfl fun b _ => ?_
    rw [evalGenerators_ringPBasisPoly F b]
    simp [he, Equiv.sumArrowEquivProdArrow]

end Desingularization.LogResolution.DeckTransformations.FlagMatrix

namespace Desingularization.LogResolution.DeckTransformations.FlagMatrix
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {K : Type u} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]

theorem isPBasis_comp_equiv {R : Type u} [CommRing R] {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι']
    [DecidableEq ι'] (σ : ι' ≃ ι) {t : ι → R} (h : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t) :
    Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (fun i => t (σ i)) := by
  let φ : (ι → Fin p) ≃ (ι' → Fin p) := σ.symm.arrowCongr (Equiv.refl _)
  have hφ : ∀ I i', φ I i' = I (σ i') := fun I i' => by simp [φ, Equiv.arrowCongr_apply]
  have hprod : ∀ I : ι → Fin p, (∏ i', t (σ i') ^ (φ I i' : ℕ)) = ∏ i, t i ^ (I i : ℕ) := by
    intro I
    simp only [hφ]
    exact Equiv.prod_comp σ (fun i => t i ^ (I i : ℕ))
  have hsum : ∀ c : (ι' → Fin p) → R, (∑ I', (∏ i', t (σ i') ^ (I' i' : ℕ)) * c I' ^ p) =
      ∑ I, (∏ i, t i ^ (I i : ℕ)) * c (φ I) ^ p := by
    intro c
    refine (Equiv.sum_comp φ (fun I' => (∏ i', t (σ i') ^ (I' i' : ℕ)) * c I' ^ p)).symm.trans ?_
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [hprod]
  intro f
  obtain ⟨a, ha, hu⟩ := h f
  refine ⟨fun I' => a (φ.symm I'), ?_, ?_⟩
  · show f = ∑ I', (∏ i', t (σ i') ^ (I' i' : ℕ)) * (a (φ.symm I')) ^ p
    rw [hsum]
    simp only [Equiv.symm_apply_apply]
    exact ha
  · intro b hb
    have hb' : f = ∑ I', (∏ i', t (σ i') ^ (I' i' : ℕ)) * b I' ^ p := hb
    rw [hsum] at hb'
    have h2 := hu (fun I => b (φ I)) hb'
    funext I'
    rw [← h2]
    simp

theorem isPBasis_of_ringPBasis (A : Subring K) (hfrac : ∀ g : K, ∃ c ∈ A, ∃ d ∈ A, d ≠ 0 ∧ g = c / d) {ι : Type}
    [Fintype ι] [DecidableEq ι] (τ : ι → K)
    (hpb : ∀ g ∈ A, ∃! r : (ι → Fin p) → K, (∀ I, r I ∈ A) ∧ g = ∑ I, (∏ i, τ i ^ (I i : ℕ)) * r I ^ p) :
    Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p τ := by
  classical
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  intro g
  obtain ⟨c, hc, d, hd, hd0, rfl⟩ := hfrac g
  obtain ⟨r, ⟨-, hr⟩, -⟩ := hpb (c * d ^ (p - 1)) (A.mul_mem hc (A.pow_mem hd _))
  have hrep : c / d = ∑ I, (∏ i, τ i ^ (I i : ℕ)) * (r I / d) ^ p := by
    have hdp : d ^ p = d ^ (p - 1) * d := by rw [← pow_succ]; congr 1; omega
    have : c / d = c * d ^ (p - 1) / d ^ p := by
      rw [hdp]; field_simp
    rw [this, hr, Finset.sum_div]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [div_pow, mul_div_assoc]
  refine ⟨fun I => r I / d, hrep, ?_⟩
  intro b hb
  set e : (ι → Fin p) → K := fun I => b I - r I / d with he
  have hsum0 : ∑ I, (∏ i, τ i ^ (I i : ℕ)) * e I ^ p = 0 := by
    simp only [he, sub_pow_char]
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← hb, ← hrep, sub_self]
  choose nI hnI dI hdI hdI0 heI using fun I => hfrac (e I)
  set D : K := ∏ I, dI I with hD
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun I _ => hdI0 I
  have heD : ∀ I, e I * D ∈ A := by
    intro I
    have : e I * D = nI I * ∏ J ∈ Finset.univ.erase I, dI J := by
      rw [heI I, hD, ← Finset.mul_prod_erase Finset.univ dI (Finset.mem_univ I)]
      field_simp [hdI0 I]
    rw [this]
    exact A.mul_mem (hnI I) (A.prod_mem fun J _ => hdI J)
  have hsumD : (0 : K) = ∑ I, (∏ i, τ i ^ (I i : ℕ)) * (e I * D) ^ p := by
    simp only [mul_pow, ← mul_assoc]
    rw [← Finset.sum_mul, hsum0, zero_mul]
  have hzero : (0 : K) = ∑ I : ι → Fin p, (∏ i, τ i ^ (I i : ℕ)) * ((fun _ => (0 : K)) I) ^ p := by
    simp [zero_pow hp.out.ne_zero]
  obtain ⟨r0, -, hu⟩ := hpb 0 A.zero_mem
  have h1 := hu (fun I => e I * D) ⟨heD, hsumD⟩
  have h2 := hu (fun _ => 0) ⟨fun _ => A.zero_mem, hzero⟩
  funext I
  have h3 := congrFun (h1.trans h2.symm) I
  simp only [mul_eq_zero, hD0, or_false] at h3
  simp only [he, sub_eq_zero] at h3
  exact h3

theorem card_eq_of_isPBasis {a b : ℕ} {τ : Fin a → K} {τ' : Fin b → K} (h : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p τ)
    (h' : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p τ') : a = b := by
  have e1 : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree p K a := ⟨τ, (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.isPBasis_iff_isPBasis p τ).1 h⟩
  have e2 : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree p K b := ⟨τ', (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.isPBasis_iff_isPBasis p τ').1 h'⟩
  exact (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.hasUniquePDegreeOfFrobeniusFinite p K (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.frobeniusFiniteOfHasPDegree p K a e1)).2 a b e1 e2

theorem card_eq_of_isPBasis_sum_elim {l a b : ℕ} (tb : Fin l → K) {y : Fin a → K} {y' : Fin b → K}
    (h : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim tb y)) (h' : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim tb y')) : a = b := by
  have g1 := isPBasis_comp_equiv (p := p) finSumFinEquiv.symm h
  have g2 := isPBasis_comp_equiv (p := p) finSumFinEquiv.symm h'
  have := card_eq_of_isPBasis g1 g2
  omega

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
  {p : ℕ} [Fact p.Prime] [CharP K p] {η : K →ₐ[k] P} {n n' j m : ℕ} {T : SettingWithHull p η n n' j m} (F : OrthonormalFlagFrame T.toUltrametricSetting)

lemma isPBasis_baseGenerators_ringPBasis : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim T.tb (ringPBasis F)) :=
  isPBasis_of_ringPBasis F.Aring F.frac _ (existsUnique_ringPBasis_expansion F)

lemma numBaseGenerators_add_ringPBasisCard : T.l + ringPBasisCard F = n := by
  obtain ⟨y', hy'⟩ := T.ysep
  have := card_eq_of_isPBasis_sum_elim T.tb (isPBasis_baseGenerators_ringPBasis F) hy'
  have h2 := T.nK
  omega

end

end Desingularization.LogResolution.DeckTransformations.FlagMatrix

namespace Desingularization.LogResolution.DeckTransformations.FlagMatrix
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
  {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n n' j : ℕ} {T : UltrametricSetting p η n n' j} (F : OrthonormalFlagFrame T)

omit [Fact p.Prime] in
lemma charP_coeffField : CharP T.K' p := (T.K'.subtype).charP Subtype.val_injective p

omit [Fact p.Prime] [CharP P p] in
lemma completeSpace_coeffField : CompleteSpace T.K' := Desingularization.AbsorbingWords.GaussPointIsometries.completeSpace_of_sphericallyComplete T.sph

noncomputable def coeffFieldVarPBasisCoords (b : Fin T.an.e'') (a : Fin F.M) : T.K' := ⟨varPBasisCoords F b a, varPBasisCoords_mem_coeffField F b a⟩

def coeffFieldRelationCoeff : Matrix (Fin F.M1) (Fin F.M) T.K' := fun r l => ⟨F.a r l, F.a_mem r l⟩

omit [Fact p.Prime] [CharP P p] in
lemma norm_coeffFieldVarPBasisCoords_le (b : Fin T.an.e'') (a : Fin F.M) : ‖coeffFieldVarPBasisCoords F b a‖ ≤ max T.an.ρ 0 :=
  (norm_varPBasisCoords_le F b a).trans (le_max_left _ _)

omit [Fact p.Prime] [CharP P p] in
lemma vecMul_coeffFieldVarPBasisCoords (b : Fin T.an.e'') :
    Sum.elim (fun l => (Pi.single l 1 : Fin F.M → T.K')) (fun r => coeffFieldRelationCoeff F r) (varPBasisIndex F b) -
      T.an.al (T.an.ss b) • (Pi.single ⟨0, numGenerators_pos F⟩ 1 : Fin F.M → T.K') = Matrix.vecMul (coeffFieldVarPBasisCoords F b) (flagMatrixCoeffField F) := by
  funext a
  apply Subtype.ext
  have h := congrFun (vecMul_varPBasisCoords_flagMatrix F b) a
  have hv : ((Matrix.vecMul (coeffFieldVarPBasisCoords F b) (flagMatrixCoeffField F) a : T.K') : P) = Matrix.vecMul (varPBasisCoords F b) F.A a := by
    rw [← flagMatrixCoeffField_map_subtype F]
    exact RingHom.map_vecMul T.K'.subtype (flagMatrixCoeffField F) (coeffFieldVarPBasisCoords F b) a
  rw [hv, h]
  simp only [varPBasisRow, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rcases varPBasisIndex F b with l | r
  · simp only [Sum.elim_inl, Pi.single_apply]
    split_ifs <;> simp
  · simp only [Sum.elim_inr, Pi.single_apply]
    split_ifs <;> simp [coeffFieldRelationCoeff]

noncomputable def groundTaylorHom : T.an.kst →+* MvPowerSeries (Fin F.M ⊕ Fin F.M1) T.K' :=
  haveI := charP_coeffField (T := T) (p := p)
  haveI := completeSpace_coeffField (T := T)
  Desingularization.LogResolution.DeckTransformations.GroundTaylorHom.groundTaylorHom T.an.s0 T.an.ss T.an.pbst (numGenerators_pos F) (varPBasisIndex F) T.an.al (fun c => T.an.al_le c) (coeffFieldVarPBasisCoords F)
    (le_max_right T.an.ρ 0) (max_lt T.an.ρ_lt zero_lt_one) (norm_coeffFieldVarPBasisCoords_le F)

lemma max_movingRadius_zero_mul_lt_one {R : ℝ} (hR : 1 ≤ R) (h : T.an.ρ * R < 1) : max T.an.ρ 0 * R < 1 := by
  rcases le_total T.an.ρ 0 with h0 | h0
  · rw [max_eq_right h0, zero_mul]; exact zero_lt_one
  · rw [max_eq_left h0]; exact h

noncomputable def fFiniteGroundFrameNoReductions : WoundFrames.FFiniteGroundFrame p T.K' T.an.kst :=
  haveI := charP_coeffField (T := T) (p := p)
  haveI := completeSpace_coeffField (T := T)
  { P := T.P₀.comap T.K'.subtype
    perf := fun x hx => by
      obtain ⟨y, hy, hyp⟩ := T.P₀_perf (x : P) hx
      exact ⟨⟨y, T.le₁ hy⟩, hy, Subtype.ext hyp⟩
    onto := fun r hr => by
      obtain ⟨x, hx, hxr⟩ := T.P₀_onto r hr
      exact ⟨⟨x, T.le₁ hx⟩, hx, hxr⟩
    j := j
    u := T.u
    opb := T.opb
    m := F.M
    M := flagMatrixCoeffField F
    diag := fun a => ⟨(F.diag a).1, fun h => (F.diag a).2 (congrArg Subtype.val h)⟩
    tri := fun a l h => Subtype.ext (F.tri a l h)
    e0 := T.an.e0
    e'' := T.an.e''
    s0 := T.an.s0
    ss := T.an.ss
    pbst := T.an.pbst
    al := T.an.al
    al_le := fun c => T.an.al_le c
    ρ := T.an.ρ
    ρ_lt := T.an.ρ_lt
    M1 := F.M1
    a := coeffFieldRelationCoeff F
    m_pos := numGenerators_pos F
    nt := T.l
    tIdx := tGeneratorIndex F
    t_row := fun i l hl => Subtype.ext (relationCoeff_tGeneratorIndex_of_ne_zero F i l hl)
    s0_t := fun i => by
      obtain ⟨i', hi'⟩ := exists_approxHom_exactBasis_eq_relationCoeff F i
      exact ⟨i', Subtype.ext hi'⟩
    ssIdx := varPBasisIndex F
    alT := groundTaylorHom F
    alT_s0 := Desingularization.LogResolution.DeckTransformations.GroundTaylorHom.groundTaylorHom_exactBasis _ _ _ _ _ _ _ _ _ _ _
    alT_ss := Desingularization.LogResolution.DeckTransformations.GroundTaylorHom.groundTaylorHom_movingBasis _ _ _ _ _ _ _ _ _ _ _ (flagMatrixCoeffField F) (fun a l h => Subtype.ext (F.tri a l h))
      (fun a h => (F.diag a).2 (congrArg Subtype.val h)) (Subtype.ext (F.A00 _ rfl)) (coeffFieldRelationCoeff F) (vecMul_coeffFieldVarPBasisCoords F)
    alT_le := Desingularization.LogResolution.DeckTransformations.GroundTaylorHom.norm_groundTaylorHom_apply_le_one _ _ _ _ _ _ _ _ _ _ _
    alT_cong := fun R ε hR hε hε1 hρR =>
      Desingularization.LogResolution.DeckTransformations.GroundTaylorHom.exists_weighted_norm_groundTaylorHom_sub_C_le _ _ _ _ _ _ _ _ _ _ _ R ε hR hε hε1 (max_movingRadius_zero_mul_lt_one hR hρR)
    nf := F.nf
    f := F.f
    mτ := ringPBasisCard F
    Tpol := ringPBasisPoly F
    pbA := exists_sub_sum_mem_span_relations F
    dg := F.N
    Ibar := ∅
    alT_in := fun R ε hR hε hε1 hρR =>
      Desingularization.LogResolution.DeckTransformations.GroundTaylorHom.memWeightedTate_groundTaylorHom _ _ _ _ _ _ _ _ _ _ _ R ε hR hε hε1 (max_movingRadius_zero_mul_lt_one hR hρR)
    M00 := Subtype.ext (F.A00 _ rfl) }

noncomputable def fFiniteGroundFrame : WoundFrames.FFiniteGroundFrame p T.K' T.an.kst :=
  { fFiniteGroundFrameNoReductions F with
    Ibar := {Gb | Gb.totalDegree ≤ F.N ∧ ∃ G : MvPowerSeries (Fin F.M) T.K', CoeffNormLeOne G ∧ Desingularization.NonarchimedeanAnalysis.IsRestricted G ∧
      (fFiniteGroundFrameNoReductions F).MemRelationIdealAtYZero G ∧ Desingularization.NonarchimedeanAnalysis.IsReduction G Gb} }

end
end Desingularization.LogResolution.DeckTransformations.FlagMatrix
