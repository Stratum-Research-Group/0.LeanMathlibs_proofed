import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.FunctorialResolution.JetTubes.JetSetup.CoactionProperties
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open MvPolynomial Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra AddMonoidAlgebra

noncomputable section

namespace WeightComponents

variable {k : Type u} [Field k] {r L : ℕ}

abbrev CharacterAlgebra (k : Type u) [Field k] (r : ℕ) : Type u := AddMonoidAlgebra k (CharacterGradings.CharacterLattice r)

def extractWeightFun (l : CharacterGradings.CharacterLattice r) (p : MvPolynomial (Fin L) (CharacterAlgebra k r)) : MvPolynomial (Fin L) k :=
  ∑ α ∈ p.support, monomial α ((p.coeff α).coeff l)

theorem coeff_extractWeightFun (l : CharacterGradings.CharacterLattice r) (p : MvPolynomial (Fin L) (CharacterAlgebra k r)) (β : Fin L →₀ ℕ) :
    (extractWeightFun l p).coeff β = (p.coeff β).coeff l := by
  classical
  simp only [extractWeightFun, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq',
    MvPolynomial.mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.mp h]; rfl

def extractWeight (l : CharacterGradings.CharacterLattice r) : MvPolynomial (Fin L) (CharacterAlgebra k r) →+ MvPolynomial (Fin L) k where
  toFun := extractWeightFun l
  map_zero' := by
    apply MvPolynomial.ext; intro β
    rw [coeff_extractWeightFun, MvPolynomial.coeff_zero_apply, MvPolynomial.coeff_zero_apply]; rfl
  map_add' p q := by
    apply MvPolynomial.ext; intro β
    rw [coeff_extractWeightFun, MvPolynomial.coeff_add_apply, MvPolynomial.coeff_add_apply, coeff_extractWeightFun, coeff_extractWeightFun,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

theorem coeff_extractWeight (l : CharacterGradings.CharacterLattice r) (p : MvPolynomial (Fin L) (CharacterAlgebra k r)) (β : Fin L →₀ ℕ) :
    (extractWeight l p).coeff β = (p.coeff β).coeff l := by
  exact coeff_extractWeightFun l p β

theorem extractWeight_mul_map (l : CharacterGradings.CharacterLattice r) (p : MvPolynomial (Fin L) (CharacterAlgebra k r)) (a : MvPolynomial (Fin L) k) :
    extractWeight l (p * map (algebraMap k (CharacterAlgebra k r)) a) = extractWeight l p * a := by
  apply MvPolynomial.ext; intro β
  rw [coeff_extractWeight, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coeff_extractWeight, MvPolynomial.coeff_map, mul_comm, ← Algebra.smul_def, AddMonoidAlgebra.coeff_smul,
    Finsupp.smul_apply, smul_eq_mul, mul_comm]

variable (wt : Fin L → CharacterGradings.CharacterLattice r)

def monomialWeight (α : Fin L →₀ ℕ) : CharacterGradings.CharacterLattice r := α.sum fun i n => n • wt i

theorem monomialWeight_add (α β : Fin L →₀ ℕ) : monomialWeight wt (α + β) = monomialWeight wt α + monomialWeight wt β := by
  exact Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

theorem monomialWeight_single (i : Fin L) (n : ℕ) : monomialWeight wt (Finsupp.single i n) = n • wt i := by
  exact Finsupp.sum_single_index (zero_smul _ _)

def weightedVars : Fin L → MvPolynomial (Fin L) (CharacterAlgebra k r) := fun i => C (single (wt i) 1) * X i

theorem aeval_weightedVars_monomial_one (α : Fin L →₀ ℕ) :
    aeval (weightedVars (k := k) wt) (monomial α (1 : k)) = monomial α (single (monomialWeight wt α) 1) := by
  classical
  refine Finsupp.induction α ?_ ?_
  · rw [show monomialWeight wt 0 = 0 from Finsupp.sum_zero_index, ← MvPolynomial.C_apply, ← MvPolynomial.C_apply,
      map_one, map_one, ← AddMonoidAlgebra.one_def, map_one]
  · intro i n β _ _ ih
    have hs : aeval (weightedVars (k := k) wt) (monomial (Finsupp.single i n) (1 : k)) =
        monomial (Finsupp.single i n) (single (n • wt i) 1) := by
      rw [← MvPolynomial.X_pow_eq_monomial, map_pow, MvPolynomial.aeval_X, weightedVars, mul_pow, ← map_pow,
        AddMonoidAlgebra.single_pow, one_pow, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
    rw [← one_mul (1 : k), ← MvPolynomial.monomial_mul, map_mul, hs, ih, MvPolynomial.monomial_mul,
      AddMonoidAlgebra.single_mul_single, one_mul, monomialWeight_add, monomialWeight_single]

theorem aeval_weightedVars_monomial (α : Fin L →₀ ℕ) (c : k) :
    aeval (weightedVars (k := k) wt) (monomial α c) = monomial α (single (monomialWeight wt α) c) := by
  have h : monomial α c = MvPolynomial.C c * monomial α (1 : k) := by rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [h, map_mul, MvPolynomial.aeval_C, aeval_weightedVars_monomial_one, ← Algebra.smul_def,
    MvPolynomial.smul_monomial, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]

theorem coeff_aeval_weightedVars (p : MvPolynomial (Fin L) k) (β : Fin L →₀ ℕ) :
    (aeval (weightedVars (k := k) wt) p).coeff β = single (monomialWeight wt β) (p.coeff β) := by
  refine MvPolynomial.induction_on' p (fun α c => ?_) (fun p q hp hq => ?_)
  · classical
    rw [aeval_weightedVars_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    split_ifs with h
    · rw [h]
    · exact (AddMonoidAlgebra.single_zero _).symm
  · rw [map_add, MvPolynomial.coeff_add_apply, MvPolynomial.coeff_add_apply, hp, hq, AddMonoidAlgebra.single_add]

def weightComponent (l : CharacterGradings.CharacterLattice r) (p : MvPolynomial (Fin L) k) : MvPolynomial (Fin L) k :=
  extractWeight l (aeval (weightedVars (k := k) wt) p)

theorem coeff_weightComponent (l : CharacterGradings.CharacterLattice r) (p : MvPolynomial (Fin L) k) (β : Fin L →₀ ℕ) :
    (weightComponent wt l p).coeff β = if monomialWeight wt β = l then p.coeff β else 0 := by
  classical
  rw [weightComponent, coeff_extractWeight, coeff_aeval_weightedVars, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]

theorem sum_weightComponent (p : MvPolynomial (Fin L) k) : ∑ l ∈ p.support.image (monomialWeight wt), weightComponent wt l p = p := by
  classical
  apply MvPolynomial.ext; intro β
  rw [MvPolynomial.coeff_sum]
  simp only [coeff_weightComponent]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · by_contra hne
    exact h (Finset.mem_image_of_mem _ (MvPolynomial.mem_support_iff.mpr fun h' => hne h'.symm))

theorem weightComponent_mem (I : Ideal (MvPolynomial (Fin L) k)) (p : MvPolynomial (Fin L) k)
    (hp : aeval (weightedVars (k := k) wt) p ∈ Ideal.map (map (algebraMap k (CharacterAlgebra k r))) I) (l : CharacterGradings.CharacterLattice r) :
    weightComponent wt l p ∈ I := by
  have key : ∀ q ∈ Ideal.map (map (algebraMap k (CharacterAlgebra k r))) I, ∀ c, extractWeight l (c * q) ∈ I := by
    intro q hq
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨a, ha, rfl⟩ c
      rw [extractWeight_mul_map]
      exact I.mul_mem_left _ ha
    · intro c
      rw [mul_zero, map_zero]
      exact I.zero_mem
    · intro x y _ _ hx hy c
      rw [mul_add, map_add]
      exact I.add_mem (hx c) (hy c)
    · intro d x _ hx c
      rw [smul_eq_mul, ← mul_assoc]
      exact hx (c * d)
  have h1 := key _ hp 1
  rw [one_mul] at h1
  exact h1

end WeightComponents

namespace JetSetup

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m) (hρ : IsRepresentation S.ρ)

def coordinateWeight (i : Fin S.L) : CharacterGradings.CharacterLattice S.jetData.rank :=
  Classical.choose (CharacterGradings.eq_single_of_isGroupLike (CharacterGradings.diagonalEntry S.ρ i (CharacterGradings.latticeGenerator (k := k)))
    (CharacterGradings.comul_diagonalEntry_generator S.ρ hρ i) (CharacterGradings.counit_diagonalEntry_generator S.ρ hρ i))

theorem diagonalEntry_coordinateWeight (i : Fin S.L) : CharacterGradings.diagonalEntry S.ρ i (CharacterGradings.latticeGenerator (k := k)) = single (S.coordinateWeight hρ i) 1 := by
  exact Classical.choose_spec (CharacterGradings.eq_single_of_isGroupLike _
    (CharacterGradings.comul_diagonalEntry_generator S.ρ hρ i) (CharacterGradings.counit_diagonalEntry_generator S.ρ hρ i))

theorem diagonal_rep_coordinateWeight (i : Fin S.L) : representationEval S.ρ (genericTorusMatrix (k := k) (r := S.jetData.rank) (L1 := S.L)) genericTorusUnit genericTorusSecondUnit i i =
    ∏ a, torusCoordinate k S.L S.jetData.rank a ^ S.coordinateWeight hρ i a := by
  have h := congrArg (CharacterGradings.characterAlg (k := k) (L1 := S.L) (r := S.jetData.rank))
    (S.diagonalEntry_coordinateWeight hρ i)
  rw [CharacterGradings.diagonalEntry_map, CharacterGradings.characterAlg_single, one_smul] at h
  have hu : (fun a => Units.map (CharacterGradings.characterAlg (k := k) (L1 := S.L) (r := S.jetData.rank) :
      WeightComponents.CharacterAlgebra k S.jetData.rank →* TorusFunctionField k S.L S.jetData.rank)
      (CharacterGradings.latticeGenerator a)) = CharacterGradings.torusUnits :=
    funext CharacterGradings.characterAlg_generator
  rw [hu] at h
  unfold CharacterGradings.diagonalEntry at h
  rw [CharacterGradings.diagonalUnits_torusUnits] at h
  exact h

theorem mem_gradedPiece_iff (l : Fin (S.jetData.rank + 2) → ℤ) (f : S.AmbientFunctionField) :
    f ∈ (S.coactionGrading hρ).pc l ↔ IsWeightVector (extendedCoaction S.ρ hρ S.M) l f := by
  exact Classical.choose_spec (exists_torus_grading_of_diagonal_representation S.ρ hρ S.M) l f

theorem embed_X_mem_gradedPiece (i : Fin S.L) : S.baseEmbedding (X i) ∈ (S.coactionGrading hρ).pc (S.coordinateWeight hρ i) := by
  rw [S.mem_gradedPiece_iff hρ]
  have h : S.baseEmbedding (X i) = extendedCoord k (Sum.inl i : ExtendedVariables S.L S.jetData.rank) := by
    simp only [JetSetup.baseEmbedding, AlgHom.comp_apply, rename_X, IsScalarTower.toAlgHom_apply]
  rw [h]
  exact isWeight_constant_coordinate S.ρ hρ S.M i _ (S.diagonal_rep_coordinateWeight hρ i)

theorem embed_monomial_one_mem_gradedPiece (α : Fin S.L →₀ ℕ) :
    S.baseEmbedding (monomial α (1 : k)) ∈ (S.coactionGrading hρ).pc (WeightComponents.monomialWeight (S.coordinateWeight hρ) α) := by
  classical
  refine Finsupp.induction α ?_ ?_
  · rw [show WeightComponents.monomialWeight (S.coordinateWeight hρ) 0 = 0 from Finsupp.sum_zero_index,
      ← MvPolynomial.C_apply, map_one, map_one]
    exact (S.coactionGrading hρ).one
  · intro i n β _ _ ih
    have hpow : ∀ n : ℕ, S.baseEmbedding (X i ^ n) ∈ (S.coactionGrading hρ).pc (n • S.coordinateWeight hρ i) := by
      intro n
      induction n with
      | zero =>
        rw [pow_zero, map_one, zero_smul]
        exact (S.coactionGrading hρ).one
      | succ n ihn =>
        rw [pow_succ, map_mul, succ_nsmul]
        exact (S.coactionGrading hρ).mul _ _ _ _ ihn (S.embed_X_mem_gradedPiece hρ i)
    rw [← one_mul (1 : k), ← MvPolynomial.monomial_mul, map_mul, ← MvPolynomial.X_pow_eq_monomial,
      WeightComponents.monomialWeight_add, WeightComponents.monomialWeight_single]
    exact (S.coactionGrading hρ).mul _ _ _ _ (hpow n) ih

theorem embed_monomial_mem_gradedPiece (α : Fin S.L →₀ ℕ) (c : k) :
    S.baseEmbedding (monomial α c) ∈ (S.coactionGrading hρ).pc (WeightComponents.monomialWeight (S.coordinateWeight hρ) α) := by
  have h : monomial α c = c • monomial α (1 : k) := by rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul]
  exact Submodule.smul_mem _ c (S.embed_monomial_one_mem_gradedPiece hρ α)

theorem embed_weightComponent_mem_gradedPiece (l : CharacterGradings.CharacterLattice S.jetData.rank) (p : MvPolynomial (Fin S.L) k) :
    S.baseEmbedding (WeightComponents.weightComponent (S.coordinateWeight hρ) l p) ∈ (S.coactionGrading hρ).pc l := by
  classical
  have hsum : WeightComponents.weightComponent (S.coordinateWeight hρ) l p =
      ∑ β ∈ p.support, WeightComponents.weightComponent (S.coordinateWeight hρ) l (monomial β (p.coeff β)) := by
    conv_lhs => rw [p.as_sum]
    simp only [WeightComponents.weightComponent, map_sum]
  rw [hsum, map_sum]
  refine Submodule.sum_mem _ fun β _ => ?_
  by_cases hβ : WeightComponents.monomialWeight (S.coordinateWeight hρ) β = l
  · have hm : WeightComponents.weightComponent (S.coordinateWeight hρ) l (monomial β (p.coeff β)) =
        monomial β (p.coeff β) := by
      apply MvPolynomial.ext; intro γ
      rw [WeightComponents.coeff_weightComponent, MvPolynomial.coeff_monomial]
      split_ifs with h1 h2 <;> simp_all [MvPolynomial.coeff_monomial]
    rw [hm, ← hβ]
    exact S.embed_monomial_mem_gradedPiece hρ β _
  · have hm : WeightComponents.weightComponent (S.coordinateWeight hρ) l (monomial β (p.coeff β)) = 0 := by
      apply MvPolynomial.ext; intro γ
      rw [WeightComponents.coeff_weightComponent, MvPolynomial.coeff_monomial, MvPolynomial.coeff_zero_apply]
      split_ifs with h1 h2 <;> simp_all
    rw [hm, map_zero]
    exact Submodule.zero_mem _

theorem aeval_torus_eq : (MvPolynomial.aeval (fun i => ∑ j, MvPolynomial.C ((representationEval S.ρ (CharacterGradings.diagonalUnits (CharacterGradings.latticeGenerator (k := k)))
      (CharacterGradings.latticeGenerator (Fin.natAdd S.jetData.rank 0)) (CharacterGradings.latticeGenerator (Fin.natAdd S.jetData.rank 1))) i j) * MvPolynomial.X j) :
      MvPolynomial (Fin S.L) k →ₐ[k] MvPolynomial (Fin S.L) (WeightComponents.CharacterAlgebra k S.jetData.rank)) =
      aeval (WeightComponents.weightedVars (S.coordinateWeight hρ)) := by
  apply MvPolynomial.algHom_ext; intro i
  rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X, WeightComponents.weightedVars, Finset.sum_eq_single i]
  · rw [← S.diagonalEntry_coordinateWeight hρ i]
    rfl
  · intro j _ hj
    have hdiag := ((hρ (WeightComponents.CharacterAlgebra k S.jetData.rank)).2.2
      (CharacterGradings.diagonalUnits (CharacterGradings.latticeGenerator (k := k)))
      (CharacterGradings.latticeGenerator (Fin.natAdd S.jetData.rank 0))
      (CharacterGradings.latticeGenerator (Fin.natAdd S.jetData.rank 1))
      (by rw [CharacterGradings.diagonalUnits_val]; exact Matrix.isDiag_diagonal _)) (Ne.symm hj)
    rw [hdiag, map_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem chart_algebras_homogeneity : S.ExistsHomogeneousCoverOfBaseIdeal hρ := by
  classical
  have hstab : ∀ p ∈ S.quotientIdealA, ∀ l,
      WeightComponents.weightComponent (S.coordinateWeight hρ) l p ∈ S.quotientIdealA := by
    intro p hp l
    refine WeightComponents.weightComponent_mem _ _ p ?_ l
    have h := (S.quotientStable (WeightComponents.CharacterAlgebra k S.jetData.rank)
      (CharacterGradings.diagonalUnits (CharacterGradings.latticeGenerator (k := k)))
      (CharacterGradings.latticeGenerator (Fin.natAdd S.jetData.rank 0))
      (CharacterGradings.latticeGenerator (Fin.natAdd S.jetData.rank 1))).2 p hp
    rw [← S.aeval_torus_eq hρ]
    exact h
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian S.quotientIdealA : S.quotientIdealA.FG)
  refine ⟨s.biUnion fun g => (g.support.image (WeightComponents.monomialWeight (S.coordinateWeight hρ))).image
      fun l => WeightComponents.weightComponent (S.coordinateWeight hρ) l g, ?_, ?_⟩
  · intro h hh
    simp only [Finset.mem_biUnion, Finset.mem_image] at hh
    obtain ⟨g, hg, l, _, rfl⟩ := hh
    have hgA : g ∈ S.quotientIdealA := hs ▸ Submodule.subset_span hg
    exact ⟨hstab g hgA l, ⟨l, S.embed_weightComponent_mem_gradedPiece hρ l g⟩⟩
  · refine le_trans ?_ (le_trans le_sup_left Ideal.le_radical)
    rw [← hs, Submodule.span_le]
    intro g hg
    rw [SetLike.mem_coe, ← WeightComponents.sum_weightComponent (S.coordinateWeight hρ) g]
    refine Ideal.sum_mem _ fun l hl => Ideal.subset_span ?_
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨g, Finset.mem_coe.mp hg, Finset.mem_image.mpr ⟨l, hl, rfl⟩⟩)

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
