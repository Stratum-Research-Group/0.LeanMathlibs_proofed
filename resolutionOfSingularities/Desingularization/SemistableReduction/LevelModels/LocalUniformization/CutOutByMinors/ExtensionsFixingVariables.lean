import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.DominationOfCenters
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.TorusPresentationChart
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isSeparable_map_of_adjoin_range (i : K →ₐ[k] K') {ι : Type} (x : ι → K) (L : IntermediateField k K') (hL : ∀ a, i (x a) ∈ L)
    (f : K) (hf : IsSeparable (IntermediateField.adjoin k (Set.range x)) f) : IsSeparable L (i f) := by
  set F0 := IntermediateField.adjoin k (Set.range x)
  have hle : F0.map i ≤ L := by
    rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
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

theorem isSeparablyGenerated_sumElim (i : K →ₐ[k] K') (u : K') {σ : Type} (x : σ → K) (hv : IsPurelyTranscendentalBy i ![u]) (hs : IsSeparablyGenerated vk x) :
    IsSeparablyGenerated vk (Sum.elim ![u] (fun a => i (x a))) := by
  intro g
  set L := IntermediateField.adjoin k (Set.range (Sum.elim ![u] (fun a => i (x a))))
  have hT : u ∈ L := IntermediateField.subset_adjoin _ _ ⟨Sum.inl 0, rfl⟩
  have hx : ∀ a, i (x a) ∈ L := fun a => IntermediateField.subset_adjoin _ _ ⟨Sum.inr a, rfl⟩
  have htop : (separableClosure L K').restrictScalars k = ⊤ := by
    rw [eq_top_iff, ← hv.2, IntermediateField.adjoin_le_iff]
    rintro y (⟨f, rfl⟩ | ⟨a, rfl⟩)
    · show i f ∈ separableClosure L K'
      rw [mem_separableClosure_iff]
      exact isSeparable_map_of_adjoin_range i x L hx f (hs f)
    · show ![u] a ∈ separableClosure L K'
      rw [mem_separableClosure_iff, Fin.fin_one_eq_zero a]
      exact isSeparable_algebraMap (⟨u, hT⟩ : L)
  have hg : g ∈ (separableClosure L K').restrictScalars k := htop ▸ IntermediateField.mem_top
  exact mem_separableClosure_iff.1 hg

theorem map_apply_of_isExtensionFixing {ι σ : Type} {i : K →ₐ[k] K'} {v : ι → K'} {τ : K → MvPowerSeries σ K}
    {τ' : K' → MvPowerSeries σ K'} (h : IsExtensionFixing i v τ τ') (f : K) :
    τ' (i f) = MvPowerSeries.map (i : K →+* K') (τ f) := by
  ext d
  rw [coeff_map]
  exact h.1 f d

theorem radius_eq_of_extendsPresentationFixingVars {ι : Type} {i : K →ₐ[k] K'} {v : ι → K'} {p : LocalPresentation vk K} {p' : LocalPresentation vk K'}
    (hI : ExtendsPresentationFixingVars i v p p') : p'.T = i p.T := by
  obtain ⟨⟨_, -, ⟨_, hT⟩, -⟩, -⟩ := hI
  simpa using hT

end
end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.TorusPresentationChart
