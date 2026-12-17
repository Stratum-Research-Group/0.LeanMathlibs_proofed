import Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.InvariantDrop.MinimalDegree
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.InvariantDrop
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.MonomialTowers Desingularization.WeakFactorization.MonomialTowers.InvariantRounds Desingularization.SemistableReduction.BirationalAlgebra

universe u

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]

theorem isUnitIn_pow {z : Subalgebra k K} {w : K} (h : _root_.Desingularization.LogRegularModels.IsUnitIn z w) (n : ℕ) : _root_.Desingularization.LogRegularModels.IsUnitIn z (w ^ n) := by
  exact ⟨pow_mem h.1 n, pow_ne_zero n h.2.1, by rw [← inv_pow]; exact pow_mem h.2.2 n⟩

theorem fin_eq_of_card_eq_one {r : ℕ} (hr : r = 1) (i : Fin r) : ∀ a : Fin r, a = i := by
  subst hr
  exact fun a => Subsingleton.elim a i

theorem succ_le_of_le_of_ne {r : ℕ} {i : Fin r} (hall : ∀ a : Fin r, a = i) {μ b : Fin r → ℕ} (hle : μ ≤ b) (hne : b ≠ μ) :
    μ i + 1 ≤ b i := by
  have hne' : μ i ≠ b i := by
    intro h
    apply hne
    funext a
    rw [hall a]
    exact h.symm
  exact Nat.succ_le_of_lt (lt_of_le_of_ne (hle i) hne')

theorem residualDegree_drop (hU : HypothesesPreservedByBlowup k) (hGC : GenericPointCharacterization k) {X : _root_.Desingularization.LogRegularModels.Model k K} {π II C : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ρ₀ : ℕ}
    (h3 : ResidualPrincipalInput X π II ρ₀) (hG : GoodCenter X π II ρ₀ C) {z R : Subalgebra k K}
    (hz : z ∈ nonMonomialLocusGenericPoints (_root_.Desingularization.LogRegularModels.normalizedBlowup X C) (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II) ρ₀) (hR : R ∈ X) (h1 : (1 : K) ∉ C R)
    (hd : _root_.Desingularization.LogRegularModels.Dominates z R) (P : LogMonomialPresentation π II R) :
    ∃ P' : LogMonomialPresentation (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II) z, residualDegree P' + 1 ≤ residualDegree P := by
  classical
  
  obtain ⟨hGen, i, D, hpar, hr', -⟩ := generic_point_chart hU hGC h3 hG hz hR h1 hd P
  have hall : ∀ a : Fin P.coordinates.r, a = i := fin_eq_of_card_eq_one hGen.1 i
  have hall' : ∀ a : Fin D.coords.r, a = D.exceptionalIndex := fin_eq_of_card_eq_one hr' D.exceptionalIndex
  have hAll : ∀ j, j ∈ hullIndices P := by
    intro j
    obtain ⟨j', hj', hjj⟩ := hGen.2 (P.unit j)
    rwa [P.unit_injective hjj] at hj'
  have hact : ∀ t, t ∈ activeParameters P := fun t => (mem_activeParameters P t).2 (hGen.2 t)
  
  have hS : SncSpace X π := h3.1.1
  obtain ⟨μ, i', hμ, hle, hA, hex, hCR, hII, -, hleast⟩ :=
    Transform.good_center_facts TowerComposition.monomialHull_eq_span_presentation h3 hG hR h1 P
  have h0 : μ ∉ P.initialSize := Transform.minimal_exponent_notMem_zeroPart hS hR P hμ hCR hII
  have hne : (residualExponents P).Nonempty := by
    obtain ⟨b, hb, -⟩ := hleast
    exact ⟨b, hb⟩
  have hμ' : ∃ j, μ ∈ P.size j := by
    obtain ⟨j, hj⟩ := hex
    exact ⟨j, (hA j).1 hj⟩
  obtain ⟨b0, hb0, -, hμb0, hdeg⟩ := residualDegree_lower_bound P hall hAll hle hμ' h0 hne
  
  have hnone : D.exponentIndex i = none := by
    cases hx : D.exponentIndex i with
    | none => rfl
    | some a' => exact (D.exponentIndex_ne_exceptional i (by rw [hx, hall' a'])).elim
  have he : ((P.coordinates.e i : Kˣ) : K) = D.centerGenerator * D.exponentUnit i := by
    have h := D.exponent_eq i
    rw [hnone] at h
    simpa [exponentGeneratorOrOne] using h
  have hpi : ∀ t, ∃ t', D.parameterIndex t = some (Sum.inr t') := by
    intro t
    rcases h : D.parameterIndex t with _ | (a | t')
    · exact absurd h (hpar t)
    · exact absurd h (D.parameterIndex_ne_exponent t a)
    · exact ⟨t', rfl⟩
  choose f hf using hpi
  have hfinj : Function.Injective f := by
    intro t s h
    refine D.parameterIndex_injective t s (by rw [hf t, hf s, h]) ?_
    rw [hf t]
    exact Option.some_ne_none _
  have hy : ∀ t, P.coordinates.y t = D.centerGenerator * D.parameterUnit t * D.coords.y (f t) := by
    intro t
    have h := D.parameter_eq t
    rw [hf t] at h
    simpa [coordinateOrOne, hact t] using h
  have hmon : ∀ b : Fin P.coordinates.r → ℕ, monomial P.coordinates b = ((P.coordinates.e i : Kˣ) : K) ^ b i := by
    intro b
    unfold monomial
    exact Fintype.prod_eq_single i (fun a h => (h (hall a)).elim)
  have hmon' : ∀ c : Fin D.coords.r → ℕ, monomial D.coords c = ((D.coords.e D.exceptionalIndex : Kˣ) : K) ^ c D.exceptionalIndex := by
    intro c
    unfold monomial
    exact Fintype.prod_eq_single D.exceptionalIndex (fun a h => (h (hall' a)).elim)
  have hsum : ∀ n : ℕ, ∑ _a : Fin D.coords.r, n = n := by
    intro n
    simp [hr']
  
  have hw : _root_.Desingularization.LogRegularModels.IsUnitIn z (D.generatorUnit * D.exponentUnit i) :=
    Localizations.IsUnitIn.mul D.generatorUnit_isUnitIn (D.exponentUnit_isUnitIn i)
  have hu1 : ∀ b : Fin P.coordinates.r → ℕ,
      _root_.Desingularization.LogRegularModels.IsUnitIn z ((D.generatorUnit * D.exponentUnit i) ^ b i) :=
    fun b => isUnitIn_pow hw (b i)
  have hu2 : ∀ (b : Fin P.coordinates.r → ℕ) (j : Fin P.coefficient'),
      _root_.Desingularization.LogRegularModels.IsUnitIn z
        ((D.generatorUnit * D.exponentUnit i) ^ b i * D.generatorUnit * D.parameterUnit (P.unit j)) :=
    fun b j => Localizations.IsUnitIn.mul (Localizations.IsUnitIn.mul (hu1 b) D.generatorUnit_isUnitIn)
      (D.parameterUnit_isUnitIn (P.unit j))
  have heq1 : ∀ b : Fin P.coordinates.r → ℕ, monomial P.coordinates b =
      (D.generatorUnit * D.exponentUnit i) ^ b i * monomial D.coords (fun _ => b i) := by
    intro b
    rw [hmon, hmon', he, D.centerGenerator_eq]
    ring
  have heq2 : ∀ (b : Fin P.coordinates.r → ℕ) (j : Fin P.coefficient'),
      monomial P.coordinates b * P.coordinates.y (P.unit j) =
        ((D.generatorUnit * D.exponentUnit i) ^ b i * D.generatorUnit * D.parameterUnit (P.unit j)) *
          (monomial D.coords (fun _ => b i + 1) * D.coords.y (f (P.unit j))) := by
    intro b j
    rw [hmon, hmon', hy, he, D.centerGenerator_eq]
    ring
  
  have hloc : IsLocalSubalgebra z :=
    ToricResolution.PrincipalMonomialIdeals.isLocalSubalgebra_of_mem_normalizedBlowup
      (subalgebraSpectrumProperties k) hz.1
  have hpull : _root_.Desingularization.LogRegularModels.pullback X II z =
      _root_.Desingularization.LogRegularModels.spanIn z (II R) :=
    IdealSheaves.pull_eq_spanIn_of_dominates (ChartProperties.subalgebraSpectrumProperties k)
      (ChartProperties.gradingProperties k) (ChartProperties.normalVarietyProperties k) hS.is_variety hR hloc hd
  let P' : LogMonomialPresentation (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II) z :=
    { coordinates := D.coords
      snc := D.coords_snc
      coefficient' := P.coefficient'
      unit := fun j => f (P.unit j)
      unit_injective := hfinj.comp P.unit_injective
      initialSize := (fun b (_ : Fin D.coords.r) => b i) '' P.initialSize
      size := fun j => (fun b (_ : Fin D.coords.r) => b i + 1) '' P.size j
      presentation_eq := by
        rw [hpull, P.presentation_eq, IdealSheaves.spanIn_spanIn_of_le hd.1]
        apply spanIn_eq_of_unit_multiples
        · rintro x (⟨b, hb, rfl⟩ | hx)
          · exact ⟨_, _, hu1 b, Or.inl ⟨_, ⟨b, hb, rfl⟩, rfl⟩, heq1 b⟩
          · obtain ⟨j, b, hb, rfl⟩ := Set.mem_iUnion.1 hx
            exact ⟨_, _, hu2 b j, Or.inr (Set.mem_iUnion.2 ⟨j, _, ⟨b, hb, rfl⟩, rfl⟩), heq2 b j⟩
        · rintro x (⟨_, ⟨b, hb, rfl⟩, rfl⟩ | hx)
          · refine ⟨_, _, ⟨(hu1 b).2.2, inv_ne_zero (hu1 b).2.1, by simpa using (hu1 b).1⟩,
              Or.inl ⟨b, hb, rfl⟩, ?_⟩
            rw [heq1 b, ← mul_assoc, inv_mul_cancel₀ (hu1 b).2.1, one_mul]
          · obtain ⟨j, _, ⟨b, hb, rfl⟩, rfl⟩ := Set.mem_iUnion.1 hx
            refine ⟨_, _, ⟨(hu2 b j).2.2, inv_ne_zero (hu2 b j).2.1, by simpa using (hu2 b j).1⟩,
              Or.inr (Set.mem_iUnion.2 ⟨j, b, hb, rfl⟩), ?_⟩
            dsimp only
            rw [heq2 b j, ← mul_assoc, inv_mul_cancel₀ (hu2 b j).2.1, one_mul]
      nondegenerate := by
        obtain ⟨b, hb | hb⟩ := P.nondegenerate
        · exact ⟨_, Or.inl ⟨b, hb, rfl⟩⟩
        · obtain ⟨j, hb⟩ := Set.mem_iUnion.1 hb
          exact ⟨_, Or.inr (Set.mem_iUnion.2 ⟨j, b, hb, rfl⟩)⟩ }
  refine ⟨P', ?_⟩
  
  have hup : minTotalDegree (residualExponents P') ≤ b0 i := by
    have hmem : (fun (_ : Fin D.coords.r) => b0 i) ∈ residualExponents P' := Or.inl ⟨b0, hb0, rfl⟩
    exact (minDegree_le hmem).trans (hsum (b0 i)).le
  have hlow : μ i + 1 ≤ minTotalDegree (P'.initialSize ∪ ⋃ j, P'.size j) := by
    refine le_minDegree P'.nondegenerate ?_
    rintro b' (⟨b, hb, rfl⟩ | hb')
    · rw [hsum]
      exact succ_le_of_le_of_ne hall (hle b (Or.inl hb)) (fun h => h0 (h ▸ hb))
    · obtain ⟨j, b, hb, rfl⟩ := Set.mem_iUnion.1 hb'
      rw [hsum]
      exact Nat.succ_le_succ (hle b (Or.inr (Set.mem_iUnion.2 ⟨j, hb⟩)) i)
  have hdef : residualDegree P' =
      minTotalDegree (residualExponents P') - minTotalDegree (P'.initialSize ∪ ⋃ j, P'.size j) := rfl
  omega

end Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.InvariantDrop
