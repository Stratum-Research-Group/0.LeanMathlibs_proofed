import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HahnSeriesFields.LaurentMonomialNormOnExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.GoodOpenLocus.GaussVariableRatio
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ResidueTrdegBound
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

theorem exists_residuesAlgebraicIndependent_near_isSpecialization [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω) (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) {j : Fin Z.m}
    (hj : Z.r j = Y.ru) :
    ∃ (m : ℕ) (F : Fin m → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b),
      Desingularization.SemistableReduction.TerminalPresentations.ResiduesAlgebraicIndependent k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (fun l => (F l : Ω)) ∧ m = Desingularization.SemistableReduction.TerminalPresentations.residueTrdeg k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b)) ∧
      (∀ l, Z.Qb (F l) ∈ Z.R₁.R) ∧
      ∀ c ϑ, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.IsSpecialization Z j c ϑ → ∀ l, ‖ϑ (F l) - (F l : Ω)‖ < 1 := by
  classical
  set L := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b with hLdef
  have hg := hB.ground
  have hw : Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.IsAdmissibleBase k Ω (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) := Or.inr hg
  set T : Fin (Z.m + 1) → Ω := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z with hTdef
  have hG0 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K.val T (Fin.cons Y.ru Z.r) := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.isGaussTuple_variables Z
  have hrpos : ∀ i, 0 < (Fin.cons Y.ru Z.r : Fin (Z.m + 1) → ℝ≥0) i := fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using Y.ru_pos
    · simpa using (Z.r_mem j).1
  have hT0 : ∀ i, T i ≠ 0 := fun i h => by
    have := hG0.1 i
    rw [h, map_zero] at this
    exact (hrpos i).ne' this.symm
  have hG : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K.val T (fun i => ‖T i‖₊) := by
    have e : (fun i => ‖T i‖₊) = (Fin.cons Y.ru Z.r : Fin (Z.m + 1) → ℝ≥0) := funext fun i => hG0.1 i
    rw [e]; exact hG0
  have hu : ∀ o, Sum.elim X.C₁.x T o ≠ 0 := by
    rintro (i | m)
    · exact X.C₁.valIndep.1 i
    · exact hT0 m
  obtain ⟨D, -⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.exists_monomialBasisChange_isUniformizerMultiple hg X.C₁.x T hu ∅ (fun m hm => absurd hm (Finset.notMem_empty m))
  have hResiduesAlgIndep : Desingularization.SemistableReduction.TerminalPresentations.ResiduesAlgebraicIndependent k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Fin.append X.C₁.W D.unitVar) := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.residuesAlgebraicIndependent_append_residueCoord_unitVar X.C₁ hT0 hG D hu
  have hK : Algebra.EssFiniteType k K := X.C₁.essFiniteType
  have hAbh := Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.HenselizationAndKrasner.abhyankarInequality hw
  have hadj : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K T = L := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.adjoinParams_variables Z
  have hLe : Algebra.EssFiniteType k L := by
    rw [← hadj]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.essFiniteType_sup_adjoin hK _ (Set.finite_range _)
  have hKL : K ≤ L := (le_sup_left : K ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]).trans le_sup_left
  have huL : ∀ o, Sum.elim X.C₁.x T o ∈ L := by
    rintro (i | m)
    · exact hKL (X.C₁.mem_field_of_mem_ring (X.C₁.x_mem i).1)
    · rw [← hadj]; exact (le_sup_right : adjoin k _ ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K T) (subset_adjoin k _ ⟨m, rfl⟩)
  have hWL : ∀ j, X.C₁.W j ∈ L := fun j => hKL (X.C₁.mem_field_of_mem_ring (X.C₁.W_mem j))
  have hζL0 : ∀ l, D.unitVar l ∈ L := fun l => D.unitVar_mem huL l
  have hFL : ∀ l, Fin.append X.C₁.W D.unitVar l ∈ L := fun l => by
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · rw [Fin.append_left]; exact hWL l
    · rw [Fin.append_right]; exact hζL0 l
  have le2 : X.C₁.s + D.c' ≤ Desingularization.SemistableReduction.TerminalPresentations.residueTrdeg k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L) := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.le_residueTrdeg hw hAbh hLe hFL hResiduesAlgIndep
  have le1 : D.r' ≤ Desingularization.SemistableReduction.TerminalPresentations.rationalRank k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L) :=
    Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.le_rationalRank hw hAbh hLe (fun j => D.boundaryVar_mem huL j) D.valuesMulIndependent_boundaryVar
  obtain ⟨-, hrs⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.adjoinParams_trdeg_and_rank_of_isGaussTuple hg K hK (Z.m + 1) T hG hT0
  rw [hadj] at hrs
  have hr0 := X.C₁.r_eq
  have hs0 := X.C₁.s_eq
  have hrc' := D.hrc
  have hres : X.C₁.s + D.c' = Desingularization.SemistableReduction.TerminalPresentations.residueTrdeg k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L) := by omega
  let xL : Fin X.C₁.r → L := fun i => ⟨X.C₁.x i, huL (Sum.inl i)⟩
  let TL : Fin (Z.m + 1) → L := fun j => ⟨T j, huL (Sum.inr j)⟩
  let uL : Fin X.C₁.r ⊕ Fin (Z.m + 1) → L := Sum.elim xL TL
  have huL' : ∀ o, (uL o : Ω) = Sum.elim X.C₁.x T o := by rintro (i | j) <;> rfl
  let ζL : Fin D.c' → L := fun l => algebraMap k L (D.sz l) * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial uL (D.b (Sum.inr l))
  have hmonL : ∀ e, ((Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial uL e : L) : Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim X.C₁.x T) e := fun e => by
    show (L.val : L →+* Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial uL e) = _
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ResidueTrdegBound.map_laurentMonomial]
    show Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (fun o => (uL o : Ω)) _ = Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim X.C₁.x T) _
    congr 1; funext o; exact huL' o
  have hζL' : ∀ l, (ζL l : Ω) = D.unitVar l := fun l => by
    show ((algebraMap k L (D.sz l) * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial uL (D.b (Sum.inr l)) : L) : Ω) = _
    rw [MulMemClass.coe_mul, hmonL]; rfl
  let WL : Fin X.C₁.s → L := fun j => ⟨X.C₁.W j, hWL j⟩
  let F : Fin (X.C₁.s + D.c') → L := Fin.append WL ζL
  have hFcoe : ∀ l, (F l : Ω) = Fin.append X.C₁.W D.unitVar l := fun l => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) l
    · simp only [F, Fin.append_left]; rfl
    · simp only [F, Fin.append_right]; exact hζL' j
  refine ⟨X.C₁.s + D.c', F, ?_, hres, fun l => ?_, fun c ϑ hth l => ?_⟩
  · have e : (fun l => (F l : Ω)) = Fin.append X.C₁.W D.unitVar := funext hFcoe
    rw [e]; exact hResiduesAlgIndep
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) l
    · simp only [F, Fin.append_left]
      exact (Z.above (WL j) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.firstChart_ring_le_thirdChart_ring X (X.C₁.W_mem j))).1
    · simp only [F, Fin.append_right]
      have hq : Z.Qb (ζL j) = algebraMap k Ω (D.sz j) * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (fun o => Z.Qb (uL o)) (D.b (Sum.inr j)) := by
        show Z.Qb (algebraMap k L (D.sz j) * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial uL (D.b (Sum.inr j))) = _
        rw [map_mul, AlgHom.commutes]
        congr 1
        exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ResidueTrdegBound.map_laurentMonomial (Z.Qb : L →+* Ω) _ _
      have hmo : ∀ o, Z.R₁.IsMonomial (Z.Qb (uL o)) := by
        rintro (i | i)
        · exact (Z.above (xL i) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.firstChart_ring_le_thirdChart_ring X (X.C₁.x_mem i).1)).2.2 (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.isMonomial_thirdChart_of_isMonomial_firstChart X (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.isMonomial_boundaryCoord X.C₁ i))
        · show Z.R₁.IsMonomial (Z.Qb (TL i))
          rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ResidueTrdegBound.extensionEmbedding_eq_variables Z i (TL i) rfl]
          refine Fin.cases ?_ (fun i' => ?_) i
          · simpa [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars] using Z.mono.1
          · simpa [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars] using Z.mono.2 i'
      have hn : ∀ o, ‖Z.Qb (uL o)‖ = ‖Sum.elim X.C₁.x T o‖ := by
        rintro (i | i)
        · exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.norm_extensionEmbedding_logScale Z (Sum.inl i) (xL i) rfl
        · show ‖Z.Qb (TL i)‖ = _
          rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ResidueTrdegBound.extensionEmbedding_eq_variables Z i (TL i) rfl]; rfl
      have hM : Z.R₁.IsMonomial (Z.Qb (ζL j)) := by
        rw [hq]; unfold Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial
        exact (Z.R₁.isMonomial_algebraMap (D.hsz j)).mul (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart.IsMonomial.prod _ fun o _ => (hmo o).zpow _)
      have h1 : ‖Z.Qb (ζL j)‖ = 1 := by
        rw [hq, norm_mul, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ResidueTrdegBound.norm_laurentMonomial]
        simp only [hn]
        rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ResidueTrdegBound.norm_laurentMonomial, ← norm_mul]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ResidueTrdegBound.norm_eq_one_of_normValuation_eq_one (D.valuation_unitVar j)
      exact hM.mem_ring_of_valuation_eq_one (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ResidueTrdegBound.normValuation_eq_one_of_norm_eq_one h1)
  · refine Fin.addCases (fun j' => ?_) (fun j' => ?_) l
    · simp only [F, Fin.append_left]
      let bW : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₁ := ⟨⟨X.C₁.W j', X.C₁.mem_field_of_mem_ring (X.C₁.W_mem j')⟩, X.C₁.W_mem j'⟩
      rw [Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueTrdegBound.apply_eq_secondExtensionAtScaledPoint_of_isSpecialization hth bW (WL j') rfl]
      exact Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueTrdegBound.norm_secondExtensionAtScaledPoint_sub_lt_one _ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.norm_evalConstantsAtRatio_le_one Z hj c hth.1) bW
    · simp only [F, Fin.append_right]
      let bx : Fin X.C₁.r → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₁ := fun i => ⟨⟨X.C₁.x i, X.C₁.mem_field_of_mem_ring (X.C₁.x_mem i).1⟩, (X.C₁.x_mem i).1⟩
      choose y hy hyx using fun i => Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueTrdegBound.exists_secondExtensionAtScaledPoint_eq_mul_of_isMonomial _ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.norm_evalConstantsAtRatio_le_one Z hj c hth.1) (bx i) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.isMonomial_boundaryCoord X.C₁ i)
      have hϑ : ∀ o, ϑ (uL o) = Sum.elim X.C₁.x T o * Sum.elim y (fun _ => (1 : Ω)) o := by
        rintro (i | i)
        · show ϑ (xL i) = X.C₁.x i * y i
          rw [Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueTrdegBound.apply_eq_secondExtensionAtScaledPoint_of_isSpecialization hth (bx i) (xL i) rfl, hyx i]
        · show ϑ (TL i) = T i * 1
          rw [hth.2.2.2 i (TL i) rfl, mul_one]
      have hq : ϑ (ζL j') = algebraMap k Ω (D.sz j') * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (fun o => ϑ (uL o)) (D.b (Sum.inr j')) := by
        show ϑ (algebraMap k L (D.sz j') * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial uL (D.b (Sum.inr j'))) = _
        rw [map_mul, AlgHom.commutes]
        congr 1
        exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ResidueTrdegBound.map_laurentMonomial (ϑ : L →+* Ω) _ _
      rw [hq, hζL']
      simp only [hϑ]
      rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ResidueTrdegBound.laurentMonomial_mul, ← mul_assoc]
      refine Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ResidueTrdegBound.norm_mul_sub_self_lt_one (z := D.unitVar j') (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ResidueTrdegBound.norm_eq_one_of_normValuation_eq_one (D.valuation_unitVar j')) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ResidueTrdegBound.norm_laurentMonomial_sub_one_lt_one ?_ _)
      rintro (i | i)
      · exact hy i
      · simp

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ResidueTrdegBound
