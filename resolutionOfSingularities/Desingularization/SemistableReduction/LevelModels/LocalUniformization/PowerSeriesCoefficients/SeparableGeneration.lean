import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.RescaledTaylorTranslation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries IntermediateField
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.BallTranslations
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isSeparable_map_of_mem (i : K →ₐ[k] K') {ι : Type} (x : ι → K) (L : IntermediateField k K') (hL : ∀ a, i (x a) ∈ L)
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

theorem isSeparablyGenerated_sumElim (i : K →ₐ[k] K') (T : K') {σ : Type} (x : σ → K) (hv : IsPureTranscendentalGeneratedBy i ![T]) (hs : IsSeparablyGenerated vk x) :
    IsSeparablyGenerated vk (Sum.elim (fun a => i (x a)) (fun _ : Unit => T)) := by
  intro g
  set L := adjoin k (Set.range (Sum.elim (fun a => i (x a)) (fun _ : Unit => T)))
  have hT : T ∈ L := subset_adjoin _ _ ⟨Sum.inr (), rfl⟩
  have hx : ∀ a, i (x a) ∈ L := fun a => subset_adjoin _ _ ⟨Sum.inl a, rfl⟩
  have htop : (separableClosure L K').restrictScalars k = ⊤ := by
    rw [eq_top_iff, ← hv.2, adjoin_le_iff]
    rintro y (⟨f, rfl⟩ | ⟨a, rfl⟩)
    · show i f ∈ separableClosure L K'
      rw [mem_separableClosure_iff]
      exact isSeparable_map_of_mem i x L hx f (hs f)
    · show ![T] a ∈ separableClosure L K'
      rw [mem_separableClosure_iff, Fin.fin_one_eq_zero a]
      exact isSeparable_algebraMap (⟨T, hT⟩ : L)
  have hg : g ∈ (separableClosure L K').restrictScalars k := htop ▸ mem_top
  exact mem_separableClosure_iff.1 hg

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.BallTranslations
