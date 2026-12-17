import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.BallPresentation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.ComposeExpansions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.InducedPresentationProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

def IsInducedAlong (ξ : Subalgebra vk.integer K) (ρ : ξ →ₐ[vk.integer] K') {σ : Type} (τ : K → MvPowerSeries σ K)
    (τ' : K' → MvPowerSeries σ K') : Prop :=
  ∀ f : ξ, ∀ d, ∃ hf : coeff d (τ f) ∈ ξ, coeff d (τ' (ρ f)) = ρ ⟨_, hf⟩

theorem map_val_injective (ξ : Subalgebra vk.integer K) (σ : Type) :
    Function.Injective (map (σ := σ) ξ.val.toRingHom) := by
  intro F G h
  ext d
  have := congrArg (coeff d) h
  simp only [coeff_map] at this
  exact this

def liftToSubalgebra {ξ : Subalgebra vk.integer K} {σ : Type} {F : MvPowerSeries σ K} (hF : HasCoeffsIn (ξ : Set K) F) :
    MvPowerSeries σ ξ :=
  fun d => ⟨coeff d F, hF d⟩

theorem coeff_liftToSubalgebra {ξ : Subalgebra vk.integer K} {σ : Type} {F : MvPowerSeries σ K} (hF : HasCoeffsIn (ξ : Set K) F) (d) :
    coeff d (liftToSubalgebra hF) = ⟨coeff d F, hF d⟩ := rfl

theorem map_liftToSubalgebra {ξ : Subalgebra vk.integer K} {σ : Type} {F : MvPowerSeries σ K} (hF : HasCoeffsIn (ξ : Set K) F) :
    map ξ.val.toRingHom (liftToSubalgebra hF) = F := by
  ext d
  rw [coeff_map]
  rfl

theorem liftToSubalgebra_eq {ξ : Subalgebra vk.integer K} {σ : Type} {F : MvPowerSeries σ K} (hF : HasCoeffsIn (ξ : Set K) F)
    {G : MvPowerSeries σ ξ} (h : map ξ.val.toRingHom G = F) : liftToSubalgebra hF = G :=
  map_val_injective ξ σ (by rw [map_liftToSubalgebra, h])

theorem hasCoeffsIn_map_val {ξ : Subalgebra vk.integer K} {σ : Type} (G : MvPowerSeries σ ξ) :
    HasCoeffsIn (ξ : Set K) (map ξ.val.toRingHom G) := by
  intro d
  rw [coeff_map]
  exact (coeff d G).2

theorem IsInducedAlong.hasCoeffsIn {ξ : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'} {σ : Type} {τ : K → MvPowerSeries σ K}
    {τ' : K' → MvPowerSeries σ K'} (h : IsInducedAlong ξ ρ τ τ') (f : ξ) : HasCoeffsIn (ξ : Set K) (τ f) :=
  fun d => (h f d).1

theorem IsInducedAlong.apply_eq_map_liftToSubalgebra {ξ : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'} {σ : Type} {τ : K → MvPowerSeries σ K}
    {τ' : K' → MvPowerSeries σ K'} (h : IsInducedAlong ξ ρ τ τ') (f : ξ) :
    τ' (ρ f) = map ρ.toRingHom (liftToSubalgebra (h.hasCoeffsIn f)) := by
  ext d
  rw [coeff_map, (h f d).2]
  rfl

theorem IsInducedAlong.exists_mvPowerSeries_map_eq {ξ : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'} {σ : Type} {τ : K → MvPowerSeries σ K}
    {τ' : K' → MvPowerSeries σ K'} (h : IsInducedAlong ξ ρ τ τ') (f : ξ) :
    ∃ G : MvPowerSeries σ ξ, map ξ.val.toRingHom G = τ f ∧ map ρ.toRingHom G = τ' (ρ f) :=
  ⟨liftToSubalgebra (h.hasCoeffsIn f), map_liftToSubalgebra _, (h.apply_eq_map_liftToSubalgebra f).symm⟩

theorem isInducedAlong_of_exists_mvPowerSeries {ξ : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'} {σ : Type} {τ : K → MvPowerSeries σ K}
    {τ' : K' → MvPowerSeries σ K'}
    (h : ∀ f : ξ, ∃ G : MvPowerSeries σ ξ, map ξ.val.toRingHom G = τ f ∧ map ρ.toRingHom G = τ' (ρ f)) :
    IsInducedAlong ξ ρ τ τ' := by
  intro f d
  obtain ⟨G, h1, h2⟩ := h f
  have hc : coeff d (τ f) ∈ ξ := by rw [← h1]; exact hasCoeffsIn_map_val G d
  refine ⟨hc, ?_⟩
  rw [← h2, coeff_map]
  have : coeff d G = ⟨_, hc⟩ := Subtype.ext (by show _ = coeff d (τ f); rw [← h1, coeff_map]; rfl)
  rw [this]
  rfl

theorem IsInducedAlong.composeExpansions {ξ : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'} {σ₁ σ₂ : Type} {τ₁ : K → MvPowerSeries σ₁ K}
    {τ₁' : K' → MvPowerSeries σ₁ K'} {τ₂ : K → MvPowerSeries σ₂ K} {τ₂' : K' → MvPowerSeries σ₂ K'}
    (h1 : IsInducedAlong ξ ρ τ₁ τ₁') (h2 : IsInducedAlong ξ ρ τ₂ τ₂') : IsInducedAlong ξ ρ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.composeExpansions τ₁ τ₂) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.composeExpansions τ₁' τ₂') := by
  intro f d
  obtain ⟨hc2, e2⟩ := h2 f (Finsupp.sumFinsuppEquivProdFinsupp d).2
  obtain ⟨hc1, e1⟩ := h1 ⟨_, hc2⟩ (Finsupp.sumFinsuppEquivProdFinsupp d).1
  refine ⟨hc1, ?_⟩
  show coeff _ (τ₁' (coeff _ (τ₂' (ρ f)))) = _
  rw [e2, e1]
  rfl

theorem map_subst {ξ : Subalgebra vk.integer K} {S : Type u} [CommRing S] (φ : ξ →+* S) {σ τ : Type} [Finite σ]
    (c : σ → MvPowerSeries τ ξ) (hc : ∀ i, constantCoeff (c i) = 0) (G : MvPowerSeries σ ξ) :
    map φ (subst c G) = subst (fun i => map φ (c i)) (map φ G) :=
  MvPowerSeries.map_subst (hasSubst_of_constantCoeff_zero hc) G

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.InducedPresentationProperties
