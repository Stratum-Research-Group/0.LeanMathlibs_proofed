import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.PartialMonomialSum
import Desingularization.LogResolution.StableChartRefinement.StabilityProperties
import Desingularization.LogResolution.ValuationCharts.TrivialValuationProductCharts
import Desingularization.LogResolution.StableChartRefinement.GaussTupleCorank
import Desingularization.LogResolution.StableChartRefinement.HenselizationSubalgebra
import Desingularization.LogResolution.StableChartRefinement.ChartTower
import Desingularization.LogResolution.AbhyankarInequality.ValuedFieldProperties
import Desingularization.LogResolution.AbhyankarInequality.AbhyankarInequality
import Desingularization.LogResolution.ValuationCharts.PrimeSubfield
import Desingularization.LogResolution.ValuationCharts.PositiveBasisChange
import Desingularization.LogResolution.ValuationCharts.ChartProperties
import Desingularization.LogResolution.ValuationCharts.CenterSubalgebra
import Desingularization.LogResolution.ValuationCharts.ResidueTranscendence
import Desingularization.LogResolution.ValuationCharts.CenterLocalization
import Desingularization.LogResolution.ValuationCharts.Monomials
import Desingularization.LogResolution.LocalMonomialization.ValuationCharts
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasis
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ChartRingPBasis
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.PrimeCoordinateIdeal
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Desingularization.LogResolution.FunctionFieldModels.FunctionFieldModels
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisLiftUniqueness
import Desingularization.LogResolution.FFiniteResolution.PBasis.KaehlerBasisOfPBasis
import Desingularization.LogResolution.ThickLocalUniformization.FGClosedUnderComponents
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.MonomialDenominators
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.FieldCharts
import Desingularization.LogResolution.ThickLocalUniformization.PSpansWithinLocalization
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisFractionRing
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRange
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.PthPowerSubfield
import Desingularization.LogResolution.ValuationCharts.LogValues
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.LogDerivativeMatrix
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ValuationNormedField
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.LogJacobianNormBounds
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.GaussTuples
import Desingularization.LogResolution.FFiniteResolution.PBasis.PCombinations
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRangeFinrank
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisPropositions
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace TorusInvariants
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
variable {κg : Subfield Ω}

def invariantField (g : Ω ≃ₐ[k] Ω) : IntermediateField k Ω where
  carrier := {y | g y = y}
  mul_mem' {x y} hx hy := by simp only [Set.mem_ofPred_eq, map_mul] at *; rw [hx, hy]
  one_mem' := map_one g
  add_mem' {x y} hx hy := by simp only [Set.mem_ofPred_eq, map_add] at *; rw [hx, hy]
  zero_mem' := map_zero g
  algebraMap_mem' c := g.commutes c
  inv_mem' x hx := by simp only [Set.mem_ofPred_eq, map_inv₀] at *; rw [hx]

abbrev adjoinInitial (K₀ : IntermediateField k Ω) {j : ℕ} (T : Fin j → Ω) (m : ℕ) : IntermediateField k Ω :=
  K₀ ⊔ adjoin k (T '' {i | (i : ℕ) < m})

theorem adjoinInitial_succ (K₀ : IntermediateField k Ω) {j : ℕ} (T : Fin j → Ω) {m : ℕ} (hm : m < j) :
    adjoinInitial K₀ T (m + 1) = adjoinInitial K₀ T m ⊔ k⟮T ⟨m, hm⟩⟯ := by
  apply le_antisymm
  · refine sup_le (le_sup_left.trans le_sup_left) ((adjoin_le_iff).2 ?_)
    rintro _ ⟨i, hi, rfl⟩
    simp only [Set.mem_ofPred_eq] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
    · exact (le_sup_left : adjoinInitial K₀ T m ≤ _) ((le_sup_right : adjoin k _ ≤ adjoinInitial K₀ T m) (subset_adjoin k _ ⟨i, hi, rfl⟩))
    · have : i = ⟨m, hm⟩ := Fin.ext hi
      subst this
      exact (le_sup_right : k⟮T ⟨m, hm⟩⟯ ≤ _) (mem_adjoin_simple_self k _)
  · refine sup_le (sup_le le_sup_left ((adjoin.mono _ _ _ ?_).trans le_sup_right)) ?_
    · exact Set.image_mono fun i (hi : (i : ℕ) < m) => (Nat.lt_succ_of_lt hi : (i : ℕ) < m + 1)
    · refine adjoin_simple_le_iff.2 ((le_sup_right : adjoin k _ ≤ adjoinInitial K₀ T (m + 1)) (subset_adjoin k _ ?_))
      exact ⟨⟨m, hm⟩, Nat.lt_succ_self m, rfl⟩

theorem adjoinInitial_zero (K₀ : IntermediateField k Ω) {j : ℕ} (T : Fin j → Ω) : adjoinInitial K₀ T 0 = K₀ := by
  simp [adjoinInitial]

theorem adjoinInitial_eq_sup_adjoin (K₀ : IntermediateField k Ω) {j : ℕ} (T : Fin j → Ω) :
    adjoinInitial K₀ T j = K₀ ⊔ adjoin k (Set.range T) := by
  have : T '' {i | (i : ℕ) < j} = Set.range T := by
    rw [← Set.image_univ]; congr 1; ext i; simp
  rw [adjoinInitial, this]

variable [Desingularization.LogResolution.IsPerfectPrimeField k] [IsAlgClosed Ω]

theorem hasLocalMonomialization_sup_adjoin_of_isGaussVariable (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) {K₀ : IntermediateField k Ω}
    (hK₀ : ∃ A, IsAffineModel κg w K₀ A) {j : ℕ} (T : Fin j → Ω)
    (hg : ∀ m (hm : m < j), IsGaussVariable w (adjoinInitial K₀ T m) (T ⟨m, hm⟩)) (hE : HasLocalMonomialization κg w K₀) :
    HasLocalMonomialization κg w (K₀ ⊔ adjoin k (Set.range T)) := by
  have key : ∀ m, m ≤ j → (∃ A, IsAffineModel κg w (adjoinInitial K₀ T m) A) ∧ HasLocalMonomialization κg w (adjoinInitial K₀ T m) := by
    intro m
    induction m with
    | zero => intro _; rw [adjoinInitial_zero]; exact ⟨hK₀, hE⟩
    | succ m ih =>
      intro hm
      obtain ⟨h1, h2⟩ := ih (by omega)
      rw [adjoinInitial_succ K₀ T (by omega : m < j)]
      exact ⟨(LocalUniformizationCharts.TrivialOnGroundField.gaussExtGroundMonomializationFull_of_isTrivialOn hw _ _ _ h1 (hg m (by omega))).1,
        (LocalUniformizationCharts.TrivialOnGroundField.gaussExtLocalMonomialization_of_isTrivialOn hw _ _ _ h1 (hg m (by omega)) h2).1⟩
  rw [← adjoinInitial_eq_sup_adjoin]; exact (key j le_rfl).2

end TorusInvariants

open Desingularization.LogResolution.PushedBall.TorusInvariants in
theorem torusInvariant_isGaussExtension {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.LogResolution.IsPerfectPrimeField k]
    (hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1) : TorusInvariantIsGaussExtension k Ω := by
  intro κg K₀ j T N a hEssFiniteType hAI hGa hTor
  have key : ∀ i (F : IntermediateField k Ω), F ≤ K₀ ⊔ adjoin k (T '' {i}ᶜ) → ∀ G : Polynomial Ω,
      (∀ e, G.coeff e ∈ F) → ∀ e, normValuation Ω (G.coeff e) * normValuation Ω (T i) ^ e ≤ normValuation Ω (G.eval (T i)) := by
    intro i F hF G hG e
    obtain ⟨Φ, l, hK, hT⟩ := hTor i
    have hg : ∀ z, normValuation Ω (Φ.g z) = normValuation Ω z := fun z => Subtype.ext (Φ.iso z)
    have hFL : K₀ ⊔ adjoin k (T '' {i}ᶜ) ≤ adjoinTuple K₀ T :=
      sup_le le_sup_left ((adjoin.mono _ _ _ (Set.image_subset_range _ _)).trans le_sup_right)
    have hfix : ∀ y ∈ K₀ ⊔ adjoin k (T '' {i}ᶜ), Φ.g y = y := by
      have : K₀ ⊔ adjoin k (T '' {i}ᶜ) ≤ invariantField Φ.g := by
        refine sup_le (fun y hy => hK y hy) ((adjoin_le_iff).2 ?_)
        rintro _ ⟨i', hi', rfl⟩
        show Φ.g (T i') = T i'
        rw [hT i', if_neg (fun h => hi' (Set.mem_singleton_iff.2 h))]
      exact fun y hy => this hy
    have hTL : T i ∈ adjoinTuple K₀ T :=
      (le_sup_right : adjoin k (Set.range T) ≤ adjoinTuple K₀ T) (subset_adjoin k _ ⟨i, rfl⟩)
    have hgt : Φ.g (T i) = T i * (1 + a l) := by rw [hT i, if_pos rfl]
    exact coeff_mul_pow_le_eval_of_apply_eq_mul_one_add (fun c hc => hw c hc) hGa l Φ.g hg hFL hfix hTL hgt G (fun e => hF (hG e)) e
  refine ⟨isGaussTuple_of_forall_coeff_mul_pow_le T fun i G hG e => key i _ le_rfl G hG e, fun hE => ?_⟩
  refine hasLocalMonomialization_sup_adjoin_of_isGaussVariable (fun c hc => hw c hc) hEssFiniteType.1 T (fun m hm => ⟨hAI.ne_zero _, fun G hG e => ?_⟩) hE
  refine key ⟨m, hm⟩ (adjoinInitial K₀ T m) (sup_le_sup_left (adjoin.mono _ _ _ ?_) K₀) G hG e
  rintro _ ⟨i, hi, rfl⟩
  refine ⟨i, fun h => ?_, rfl⟩
  have : (i : ℕ) = m := congrArg Fin.val (Set.mem_singleton_iff.1 h)
  simp only [Set.mem_ofPred_eq] at hi; omega

end Desingularization.LogResolution.PushedBall
