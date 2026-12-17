import Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.InvariantDrop.CenterPoint
import Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.Transform.GoodCenterFacts
import Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.CenterIndices
import Desingularization.WeakFactorization.LogChartChanges.AfterCoordinateBlowup
import Desingularization.WeakFactorization.MonomialTowers.UnitTimesMonomial
import Desingularization.SemistableReduction.FunctionFieldModels.CenterOfTrivialGrading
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

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

noncomputable def activeParameters {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (P : LogMonomialPresentation π II R) : Finset (Fin P.coordinates.c) := by
  classical exact (Finset.univ.filter (fun j => j ∈ hullIndices P)).image P.unit

theorem mem_activeParameters {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (P : LogMonomialPresentation π II R) (t : Fin P.coordinates.c) :
    t ∈ activeParameters P ↔ ∃ j ∈ hullIndices P, P.unit j = t := by
  classical
  simp only [activeParameters, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

theorem center_generators_eq {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (P : LogMonomialPresentation π II R) (i : Fin P.coordinates.r) :
    (fun a => ((P.coordinates.e a : Kˣ) : K)) '' (({i} : Finset (Fin P.coordinates.r)) : Set (Fin P.coordinates.r)) ∪
      P.coordinates.y '' ((activeParameters P : Finset (Fin P.coordinates.c)) : Set (Fin P.coordinates.c)) =
    insert ((P.coordinates.e i : Kˣ) : K) ((fun j => P.coordinates.y (P.unit j)) '' hullIndices P) := by
  classical
  ext x
  simp only [Set.mem_union, Set.mem_image, Finset.coe_singleton, Set.mem_singleton_iff, Finset.mem_coe,
    mem_activeParameters, Set.mem_insert_iff]
  constructor
  · rintro (⟨a, rfl, rfl⟩ | ⟨t, ⟨j, hj, rfl⟩, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨j, hj, rfl⟩
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact Or.inl ⟨i, rfl, rfl⟩
    · exact Or.inr ⟨P.unit j, ⟨j, hj, rfl⟩, rfl⟩

def exponentGeneratorOrOne {z : Subalgebra k K} {πz : Set K} (Cd' : _root_.Desingularization.LogRegularModels.LogCoordinates z πz) : Option (Fin Cd'.r) → K
  | none => 1
  | some a' => ((Cd'.e a' : Kˣ) : K)

def coordinateOrOne {z : Subalgebra k K} {πz : Set K} (Cd' : _root_.Desingularization.LogRegularModels.LogCoordinates z πz) : Option (Fin Cd'.r ⊕ Fin Cd'.c) → K
  | none => 1
  | some (Sum.inl a') => ((Cd'.e a' : Kˣ) : K)
  | some (Sum.inr t') => Cd'.y t'

structure ChartOverCenter (X : _root_.Desingularization.LogRegularModels.Model k K) (π C : _root_.Desingularization.LogRegularModels.IdealSheaf k K) {II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (P : LogMonomialPresentation π II R)
    (i : Fin P.coordinates.r) (z : Subalgebra k K) where
  coords : _root_.Desingularization.LogRegularModels.LogCoordinates z (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C) z)
  centerGenerator : K
  exceptionalIndex : Fin coords.r
  generatorUnit : K
  exponentIndex : Fin P.coordinates.r → Option (Fin coords.r)
  parameterIndex : Fin P.coordinates.c → Option (Fin coords.r ⊕ Fin coords.c)
  exponentUnit : Fin P.coordinates.r → K
  parameterUnit : Fin P.coordinates.c → K
  coords_snc : SncCoordinates coords
  pullback_center_eq : _root_.Desingularization.LogRegularModels.pullback X C z = _root_.Desingularization.LogRegularModels.spanIn z {centerGenerator}
  generatorUnit_isUnitIn : _root_.Desingularization.LogRegularModels.IsUnitIn z generatorUnit
  centerGenerator_eq : centerGenerator = generatorUnit * ((coords.e exceptionalIndex : Kˣ) : K)
  exponentUnit_isUnitIn : ∀ a, _root_.Desingularization.LogRegularModels.IsUnitIn z (exponentUnit a)
  parameterUnit_isUnitIn : ∀ t, _root_.Desingularization.LogRegularModels.IsUnitIn z (parameterUnit t)
  exponent_eq : ∀ a, ((P.coordinates.e a : Kˣ) : K) = (if a ∈ ({i} : Finset (Fin P.coordinates.r)) then centerGenerator else 1) * exponentUnit a * exponentGeneratorOrOne coords (exponentIndex a)
  parameter_eq : ∀ t, P.coordinates.y t = (if t ∈ activeParameters P then centerGenerator else 1) * parameterUnit t * coordinateOrOne coords (parameterIndex t)
  exponentIndex_ne_none : ∀ a, a ∉ ({i} : Finset (Fin P.coordinates.r)) → exponentIndex a ≠ none
  parameterIndex_ne_exponent : ∀ t a', parameterIndex t ≠ some (Sum.inl a')
  cover : ∀ a' : Fin coords.r, a' = exceptionalIndex ∨ ∃ a, exponentIndex a = some a'
  exponentIndex_ne_exceptional : ∀ a, exponentIndex a ≠ some exceptionalIndex
  fy_i₀ : ∀ t, parameterIndex t ≠ some (Sum.inl exceptionalIndex)
  exponentIndex_injective : ∀ a b, exponentIndex a = exponentIndex b → exponentIndex a ≠ none → a = b
  parameterIndex_injective : ∀ t s, parameterIndex t = parameterIndex s → parameterIndex t ≠ none → t = s

end

theorem card_add_le_of_index_maps {r c r' c' : ℕ} (i : Fin r) (i₀ : Fin r') (fe : Fin r → Option (Fin r'))
    (fy : Fin c → Option (Fin r' ⊕ Fin c'))
    (h1 : ∀ a, a ≠ i → fe a ≠ none) (h2 : ∀ a, fe a ≠ some i₀) (h3 : ∀ t, fy t ≠ none)
    (h4 : ∀ t a, fy t ≠ some (Sum.inl a)) (h5 : ∀ a b, fe a = fe b → fe a ≠ none → a = b)
    (h6 : ∀ t s, fy t = fy s → fy t ≠ none → t = s) : r + c ≤ r' + c' := by
  classical
  have hy : ∀ t, ∃ t', fy t = some (Sum.inr t') := by
    intro t
    rcases hft : fy t with _ | (a | t')
    · exact absurd hft (h3 t)
    · exact absurd hft (h4 t a)
    · exact ⟨t', rfl⟩
  choose gy hgy using hy
  have hc : c ≤ c' := by
    have hinj : Function.Injective gy := by
      intro t s hts
      apply h6 t s _ (h3 t)
      rw [hgy t, hgy s, hts]
    simpa using Fintype.card_le_of_injective gy hinj
  have he : ∀ a, a ≠ i → ∃ a', fe a = some a' := by
    intro a ha
    rcases hfa : fe a with _ | a'
    · exact absurd hfa (h1 a ha)
    · exact ⟨a', rfl⟩
  choose ge hge using he
  let f : Fin r → Fin r' := fun a => if ha : a = i then i₀ else ge a ha
  have hr : r ≤ r' := by
    have hinj : Function.Injective f := by
      intro a b hab
      by_cases ha : a = i <;> by_cases hb : b = i
      · exact ha.trans hb.symm
      · dsimp only [f] at hab
        rw [dif_pos ha, dif_neg hb] at hab
        exact absurd (by rw [hge b hb, ← hab]) (h2 b)
      · dsimp only [f] at hab
        rw [dif_neg ha, dif_pos hb] at hab
        exact absurd (by rw [hge a ha, hab]) (h2 a)
      · dsimp only [f] at hab
        rw [dif_neg ha, dif_neg hb] at hab
        apply h5 a b _ (h1 a ha)
        rw [hge a ha, hge b hb, hab]
    simpa using Fintype.card_le_of_injective f hinj
  omega

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]

theorem chartOverCenter_nonempty {X : _root_.Desingularization.LogRegularModels.Model k K} {π II C : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) (hC : IsPermissibleCenter X π C)
    {R z : Subalgebra k K} (hR : R ∈ X) (P : LogMonomialPresentation π II R) (i : Fin P.coordinates.r)
    (hCR : C R = _root_.Desingularization.LogRegularModels.spanIn R (insert ((P.coordinates.e i : Kˣ) : K) ((fun j => P.coordinates.y (P.unit j)) '' hullIndices P)))
    (hz : z ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X C) (hd : _root_.Desingularization.LogRegularModels.Dominates z R) : Nonempty (ChartOverCenter X π C P i z) := by
  classical
  have hC' : C R = _root_.Desingularization.LogRegularModels.spanIn R
      ((fun a => ((P.coordinates.e a : Kˣ) : K)) '' (({i} : Finset (Fin P.coordinates.r)) : Set (Fin P.coordinates.r)) ∪
        P.coordinates.y '' ((activeParameters P : Finset (Fin P.coordinates.c)) : Set (Fin P.coordinates.c))) := by
    rw [center_generators_eq P i]
    exact hCR
  obtain ⟨Cd', g, i₀, ζ, fe, fy, ue, uy, hsnc, hpb, hζ, hg, hue, huy, hexp, hpar, hne, hinl, hcov, hnei₀, hfyi₀,
      hinje, hinjy, -⟩ :=
    Desingularization.WeakFactorization.LogChartChanges.exists_log_coordinates_after_coordinate_blowup k K X π C R z
      P.coordinates {i} (activeParameters P) hX hC hR P.snc (Or.inl ⟨i, by simp⟩) hC' hz hd
  exact ⟨⟨Cd', g, i₀, ζ, fe, fy, ue, uy, hsnc, hpb, hζ, hg, hue, huy,
    fun a => (hexp a).trans (by rcases fe a with _ | a' <;> rfl),
    fun t => (hpar t).trans (by rcases fy t with _ | (a' | t') <;> rfl),
    hne, hinl, hcov, hnei₀, hfyi₀, hinje, hinjy⟩⟩

end Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.InvariantDrop
