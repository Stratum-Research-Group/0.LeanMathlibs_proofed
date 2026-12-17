import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.EquivariantFamilies.ExtendedEmbeddingVariables
import Desingularization.SemistableReduction.GoodOpenLoci.SpecializedParameter
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EquivariantActions.ResidueTrdegNear
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows.TowerExtensions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem exists_algebraicIndependentResidues_near_specialization [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.PerfectBaseField k] (hB : LargeField k Ω) (Z : LaterGaussExtension Y) {j : Fin Z.m}
    (hj : Z.r j = Y.ru) :
    ∃ (m : ℕ) (F : Fin m → adjoinTuple (adjoinTuple K ![Y.u]) Z.b),
      Desingularization.AlgebraicIndependentResidues k (normValuation Ω) (fun l => (F l : Ω)) ∧ m = Desingularization.residueTrdeg k (Desingularization.restrict (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) ∧
      (∀ l, Z.Qb (F l) ∈ Z.R₁.R) ∧
      ∀ c ϑ, IsSpecializationMap Z j c ϑ → ∀ l, ‖ϑ (F l) - (F l : Ω)‖ < 1 := by
  classical
  set L := adjoinTuple (adjoinTuple K ![Y.u]) Z.b with hLdef
  have hw : ImmediateExtensions.IsTrivialOnBase k Ω (normValuation Ω) := fun c hc => normValuation_eq_one_of_norm_eq_one (hB.triv c hc)
  have hw1 : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1 := hB.triv
  have htriv : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1 := fun c => by
    by_cases hc : c = 0
    · simp [hc]
    · exact (hB.triv c hc).le
  set T : Fin (Z.m + 1) → Ω := parameterAndGaussVariables Z with hTdef
  have hG0 : IsGaussTuple (normValuation Ω) K.val T (Fin.cons Y.ru Z.r) := isGaussTuple_variables Z
  have hrpos : ∀ i, 0 < (Fin.cons Y.ru Z.r : Fin (Z.m + 1) → ℝ≥0) i := fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using Y.ru_pos
    · simpa using (Z.r_mem j).1
  have hT0 : ∀ i, T i ≠ 0 := fun i h => by
    have := hG0.1 i
    rw [h, map_zero] at this
    exact (hrpos i).ne' this.symm
  have hG : IsGaussTuple (normValuation Ω) K.val T (fun i => ‖T i‖₊) := by
    have e : (fun i => ‖T i‖₊) = (Fin.cons Y.ru Z.r : Fin (Z.m + 1) → ℝ≥0) := funext fun i => hG0.1 i
    rw [e]; exact hG0
  have hu : ∀ o, Sum.elim X.C₁.x T o ≠ 0 := by
    rintro (i | m)
    · exact X.C₁.valIndep.1 i
    · exact hT0 m
  let S : Finset (Fin X.C₁.r ⊕ Fin (Z.m + 1) → ℤ) := Finset.univ.image fun i => Pi.single (Sum.inl i) 1
  have hS : ∀ a ∈ S, normValuation Ω (laurentMonomial (Sum.elim X.C₁.x T) a) < 1 := by
    intro a ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    rw [laurentMonomial_single]; exact (X.C₁.x_mem i).2
  obtain ⟨r', c', b, hrc, hVI, hlt, heq1, hpos, -, hmon⟩ :=
    Charts.TrivialOnBase.perronMultiplicative (Ω := Ω) (w := normValuation Ω) _ (Sum.elim X.C₁.x T) hu S hS
  let D : MonomialRefinement.PerronBasisData X.C₁.x T := ⟨r', c', b, by simpa using hrc, hVI, hlt, heq1,
    fun i j => hpos _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩) j, hmon⟩
  have hAppendResIndep : Desingularization.AlgebraicIndependentResidues k (normValuation Ω) (Fin.append X.C₁.W D.unitMonomial) := MonomialRefinement.algebraicIndependentResidues_append_unitMonomial htriv X.C₁ hT0 hG D hu
  have hK : Algebra.EssFiniteType k K := X.C₁.essFiniteType
  have hAbh := ImmediateExtensions.HenselizationPropositions.abhyankarInequality hw
  have hadj : adjoinTuple K T = L := adjoinTuple_variables Z
  have hLe : Algebra.EssFiniteType k L := by
    rw [← hadj]; exact MonomialRefinement.essFiniteType_sup_adjoin_of_finite hK _ (Set.finite_range _)
  have hKL : K ≤ L := (le_sup_left : K ≤ adjoinTuple K ![Y.u]).trans le_sup_left
  have huL : ∀ o, Sum.elim X.C₁.x T o ∈ L := by
    rintro (i | m)
    · exact hKL (X.C₁.mem_field_of_mem_localRing (X.C₁.x_mem i).1)
    · rw [← hadj]; exact (le_sup_right : adjoin k _ ≤ adjoinTuple K T) (subset_adjoin k _ ⟨m, rfl⟩)
  have hWL : ∀ j, X.C₁.W j ∈ L := fun j => hKL (X.C₁.mem_field_of_mem_localRing (X.C₁.W_mem j))
  have hζL0 : ∀ l, D.unitMonomial l ∈ L := fun l => D.unitMonomial_mem hu huL l
  have hFL : ∀ l, Fin.append X.C₁.W D.unitMonomial l ∈ L := fun l => by
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · rw [Fin.append_left]; exact hWL l
    · rw [Fin.append_right]; exact hζL0 l
  have le2 : X.C₁.s + D.c' ≤ Desingularization.residueTrdeg k (Desingularization.restrict (normValuation Ω) L) := le_resTrdeg_of_resIndep hw hAbh hLe hFL hAppendResIndep
  have le1 : D.r' ≤ Desingularization.rationalRank (Desingularization.restrict (normValuation Ω) L) :=
    le_ratRank_of_valIndep hw hAbh hLe (fun j => D.shiftedSmallMonomial_mem hu huL j) (D.multiplicativelyIndependentValues_shiftedSmallMonomial hu)
  obtain ⟨-, hrs⟩ := MonomialRefinement.trdeg_adjoinTuple_and_rank_add_residueTrdeg_of_isGaussTuple hw K hK (Z.m + 1) T hG hT0
  rw [hadj] at hrs
  have hr0 := X.C₁.r_eq
  have hs0 := X.C₁.s_eq
  have hrc' := D.hrc
  have hres : X.C₁.s + D.c' = Desingularization.residueTrdeg k (Desingularization.restrict (normValuation Ω) L) := by omega
  let xL : Fin X.C₁.r → L := fun i => ⟨X.C₁.x i, huL (Sum.inl i)⟩
  let TL : Fin (Z.m + 1) → L := fun j => ⟨T j, huL (Sum.inr j)⟩
  let uL : Fin X.C₁.r ⊕ Fin (Z.m + 1) → L := Sum.elim xL TL
  have huL' : ∀ o, (uL o : Ω) = Sum.elim X.C₁.x T o := by rintro (i | j) <;> rfl
  let ζL : Fin D.c' → L := fun l => laurentMonomial uL (D.b (Sum.inr l))
  have hζL' : ∀ l, (ζL l : Ω) = D.unitMonomial l := fun l => by
    show (L.val : L →+* Ω) (laurentMonomial uL (D.b (Sum.inr l))) = _
    rw [map_laurentMonomial]
    show laurentMonomial (fun o => (uL o : Ω)) _ = laurentMonomial (Sum.elim X.C₁.x T) _
    congr 1; funext o; exact huL' o
  let WL : Fin X.C₁.s → L := fun j => ⟨X.C₁.W j, hWL j⟩
  let F : Fin (X.C₁.s + D.c') → L := Fin.append WL ζL
  have hFcoe : ∀ l, (F l : Ω) = Fin.append X.C₁.W D.unitMonomial l := fun l => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) l
    · simp only [F, Fin.append_left]; rfl
    · simp only [F, Fin.append_right]; exact hζL' j
  refine ⟨X.C₁.s + D.c', F, ?_, hres, fun l => ?_, fun c ϑ hth l => ?_⟩
  · have e : (fun l => (F l : Ω)) = Fin.append X.C₁.W D.unitMonomial := funext hFcoe
    rw [e]; exact hAppendResIndep
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) l
    · simp only [F, Fin.append_left]
      exact (Z.above (WL j) (MonomialElements.firstChart_localRing_le_thirdChart_localRing X (X.C₁.W_mem j))).1
    · simp only [F, Fin.append_right]
      have hq : Z.Qb (ζL j) = laurentMonomial (fun o => Z.Qb (uL o)) (D.b (Sum.inr j)) := map_laurentMonomial (Z.Qb : L →+* Ω) _ _
      have hmo : ∀ o, Z.R₁.IsMonomial (Z.Qb (uL o)) := by
        rintro (i | i)
        · exact (Z.above (xL i) (MonomialElements.firstChart_localRing_le_thirdChart_localRing X (X.C₁.x_mem i).1)).2.2 (MonomialElements.isMonomial_thirdChart_of_isMonomial_firstChart X (MonomialElements.isMonomial_monomialCoordinates X.C₁ i))
        · show Z.R₁.IsMonomial (Z.Qb (TL i))
          rw [extendedEmbedding_eq_variables Z i (TL i) rfl]
          refine Fin.cases ?_ (fun i' => ?_) i
          · simpa [TowerExtensions.parameterAndGaussVariables] using Z.mono.1
          · simpa [TowerExtensions.parameterAndGaussVariables] using Z.mono.2 i'
      have hn : ∀ o, ‖Z.Qb (uL o)‖ = ‖Sum.elim X.C₁.x T o‖ := by
        rintro (i | i)
        · exact MonomialElements.norm_extendedEmbedding_logNormalizer Z (Sum.inl i) (xL i) rfl
        · show ‖Z.Qb (TL i)‖ = _
          rw [extendedEmbedding_eq_variables Z i (TL i) rfl]; rfl
      have hM : Z.R₁.IsMonomial (Z.Qb (ζL j)) := by
        rw [hq]; unfold laurentMonomial
        exact MonomialChart.IsMonomial.prod _ fun o _ => (hmo o).zpow _
      have h1 : ‖Z.Qb (ζL j)‖ = 1 := by
        rw [hq, norm_laurentMonomial]
        simp only [hn]
        rw [← norm_laurentMonomial]; exact D.norm_unitMonomial hu j
      exact hM.mem_localRing_of_valuation_eq_one (normValuation_eq_one_of_norm_eq_one h1)
  · refine Fin.addCases (fun j' => ?_) (fun j' => ?_) l
    · simp only [F, Fin.append_left]
      let bW : chartSubring X.C₁ := ⟨⟨X.C₁.W j', X.C₁.mem_field_of_mem_localRing (X.C₁.W_mem j')⟩, X.C₁.W_mem j'⟩
      rw [apply_eq_scaledSecondExtension hth bW (WL j') rfl]
      exact norm_scaledSecondExtension_sub_lt_one _ (norm_polynomialConstants_le_one hw1 Z hj c) bW
    · simp only [F, Fin.append_right]
      let bx : Fin X.C₁.r → chartSubring X.C₁ := fun i => ⟨⟨X.C₁.x i, X.C₁.mem_field_of_mem_localRing (X.C₁.x_mem i).1⟩, (X.C₁.x_mem i).1⟩
      choose y hy hyx using fun i => exists_scaledSecondExtension_eq_mul_of_isMonomial _ (norm_polynomialConstants_le_one hw1 Z hj c) (bx i) (MonomialElements.isMonomial_monomialCoordinates X.C₁ i)
      have hϑ : ∀ o, ϑ (uL o) = Sum.elim X.C₁.x T o * Sum.elim y (fun _ => (1 : Ω)) o := by
        rintro (i | i)
        · show ϑ (xL i) = X.C₁.x i * y i
          rw [apply_eq_scaledSecondExtension hth (bx i) (xL i) rfl, hyx i]
        · show ϑ (TL i) = T i * 1
          rw [hth.2 i (TL i) rfl, mul_one]
      have hq : ϑ (ζL j') = laurentMonomial (fun o => ϑ (uL o)) (D.b (Sum.inr j')) := map_laurentMonomial (ϑ : L →+* Ω) _ _
      rw [hq, hζL']
      simp only [hϑ]
      rw [laurentMonomial_mul]
      refine norm_mul_sub_self_lt_one (D.norm_unitMonomial hu j') (norm_laurentMonomial_sub_one_lt_one ?_ _)
      rintro (i | i)
      · exact hy i
      · simp

end Desingularization.SemistableReduction.EquivariantActions.ResidueTrdegNear
