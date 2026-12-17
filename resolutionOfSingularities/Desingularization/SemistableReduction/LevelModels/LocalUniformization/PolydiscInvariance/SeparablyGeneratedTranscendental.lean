import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.BallGroupLaw
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries IntermediateField
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.BallGaussPointProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem trdeg_eq_add_of_isPurelyTranscendentalBy (i : K →ₐ[k] K') {s : ℕ} (v : Fin s → K') (hV : IsPurelyTranscendentalBy i v) :
    Algebra.trdeg k K' = Algebra.trdeg k K + s := by
  set L := i.fieldRange with hL
  have h1 : Algebra.trdeg k L = Algebra.trdeg k K := (AlgEquiv.ofInjectiveField i).trdeg_eq.symm
  have hmem : ∀ x : K', x ∈ IntermediateField.adjoin L (Set.range v) := by
    intro x
    have hx : x ∈ IntermediateField.adjoin k (Set.range i ∪ Set.range v) := by rw [hV.2]; trivial
    have hle : IntermediateField.adjoin k (Set.range i ∪ Set.range v) ≤
        (IntermediateField.adjoin L (Set.range v)).restrictScalars k := by
      rw [IntermediateField.adjoin_le_iff]
      rintro z (⟨y, rfl⟩ | ⟨a, rfl⟩)
      · exact (IntermediateField.adjoin L (Set.range v)).algebraMap_mem (⟨i y, y, rfl⟩ : L)
      · exact IntermediateField.subset_adjoin L _ ⟨a, rfl⟩
    exact hle hx
  have halg : Algebra.IsAlgebraic (Algebra.adjoin L (Set.range v)) K' := by
    constructor
    intro x
    obtain ⟨r, hr, t, ht, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 (hmem x)
    by_cases ht0 : t = 0
    · rw [ht0, div_zero]; exact isAlgebraic_zero
    refine ⟨Polynomial.C (⟨t, ht⟩ : Algebra.adjoin L (Set.range v)) * Polynomial.X -
      Polynomial.C ⟨r, hr⟩, ?_, ?_⟩
    · intro h
      have := congrArg (fun p => Polynomial.coeff p 1) h
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
        Polynomial.coeff_C, Polynomial.coeff_zero] at this
      simp at this
      exact ht0 (congrArg Subtype.val this)
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      show t * (r / t) - r = 0
      field_simp; ring
  have hT : IsTranscendenceBasis L v := hV.1.isTranscendenceBasis_iff_isAlgebraic.2 halg
  have h2 : Algebra.trdeg L K' = s := by
    have := hT.lift_cardinalMk_eq_trdeg
    simpa using this.symm
  rw [← trdeg_add_eq k L (A := K'), h1, h2]

theorem isSeparable_apply_of_forall_mem (i : K →ₐ[k] K') {ι : Type} (x : ι → K) (L : IntermediateField k K') (hL : ∀ a, i (x a) ∈ L)
    (f : K) (hf : IsSeparable (adjoin k (Set.range x)) f) : IsSeparable L (i f) := by
  set F0 := adjoin k (Set.range x)
  have hle : F0.map i ≤ L := by
    rw [adjoin_map, adjoin_le_iff]
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact hL a
  have hmem : ∀ y : F0, i y ∈ L := fun y => hle ⟨y, y.2, rfl⟩
  let φ : F0 →+* L :=
    { toFun := fun y => ⟨i y, hmem y⟩
      map_one' := by ext; simp
      map_mul' := by intros; ext; simp
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  have hsep : ((minpoly F0 f).map φ).Separable := (show (minpoly F0 f).Separable from hf).map
  have hcomp : (algebraMap L K').comp φ = i.toRingHom.comp (algebraMap F0 K) := by
    ext y; rfl
  have hev : Polynomial.aeval (i f) ((minpoly F0 f).map φ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
    have h0 := minpoly.aeval F0 f
    rw [Polynomial.aeval_def] at h0
    have h1 := Polynomial.hom_eval₂ (minpoly F0 f) (algebraMap F0 K) (i : K →+* K') f
    rw [h0, map_zero] at h1
    exact h1.symm
  exact hsep.of_dvd (minpoly.dvd L (i f) hev)

theorem isSeparablyGenerated_sumElim_of_isPurelyTranscendentalBy (i : K →ₐ[k] K') {ι σ : Type} (v : ι → K') (x : σ → K) (hv : IsPurelyTranscendentalBy i v) (hs : IsSeparablyGenerated vk x) :
    IsSeparablyGenerated vk (Sum.elim (fun a => i (x a)) v) := by
  intro g
  set L := adjoin k (Set.range (Sum.elim (fun a => i (x a)) v))
  have hT : ∀ a, v a ∈ L := fun a => subset_adjoin _ _ ⟨Sum.inr a, rfl⟩
  have hx : ∀ a, i (x a) ∈ L := fun a => subset_adjoin _ _ ⟨Sum.inl a, rfl⟩
  have htop : (separableClosure L K').restrictScalars k = ⊤ := by
    rw [eq_top_iff, ← hv.2, adjoin_le_iff]
    rintro y (⟨f, rfl⟩ | ⟨a, rfl⟩)
    · show i f ∈ separableClosure L K'
      rw [mem_separableClosure_iff]
      exact isSeparable_apply_of_forall_mem i x L hx f (hs f)
    · show v a ∈ separableClosure L K'
      rw [mem_separableClosure_iff]
      exact isSeparable_algebraMap (⟨v a, hT a⟩ : L)
  have hg : g ∈ (separableClosure L K').restrictScalars k := htop ▸ mem_top
  exact mem_separableClosure_iff.1 hg

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.BallGaussPointProperties
