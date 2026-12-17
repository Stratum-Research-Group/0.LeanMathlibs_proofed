import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.InducedExpansions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.InducedPresentationProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem inducesPresentation_mk_iff {ξ : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'} {N : ℕ} {τ : K →ₐ[k] MvPowerSeries (Fin N) K}
    {i0 : ∀ f, constantCoeff (τ f) = f} {T : K} {ε : Fin N → Bool} {fT : τ T = C T} {lv : MapsFieldOfDefinitionToPowerSeries vk τ}
    {τ' : K' →ₐ[k] MvPowerSeries (Fin N) K'} {i0' : ∀ f, constantCoeff (τ' f) = f} {T' : K'}
    {ε' : Fin N → Bool} {fT' : τ' T' = C T'} {lv' : MapsFieldOfDefinitionToPowerSeries vk τ'} :
    InducesPresentation ξ ρ ⟨N, τ, i0, T, ε, fT, lv⟩ ⟨N, τ', i0', T', ε', fT', lv'⟩ ↔
      (∀ a, ε' a = ε a) ∧ (∃ hT : T ∈ ξ, T' = ρ ⟨T, hT⟩) ∧ IsInducedAlong ξ ρ τ τ' := by
  have key : ∀ (h : N = N) (d : Fin N →₀ ℕ), Finsupp.equivMapDomain (finCongr h) d = d := by
    intro h d; ext a; simp
  constructor
  · rintro ⟨h, h1, h2, h3⟩
    refine ⟨fun a => by simpa using h1 a, h2, fun f d => ?_⟩
    obtain ⟨hf, e⟩ := h3 f d
    have hc : coeff d (τ f) ∈ ξ := by simpa only [key] using hf
    refine ⟨hc, ?_⟩
    rw [e]
    exact congrArg ρ (Subtype.ext (congrArg (fun d => coeff d (τ (f : K))) (key h d)))
  · rintro ⟨h1, h2, h3⟩
    refine ⟨rfl, fun a => by simpa using h1 a, h2, fun f d => ?_⟩
    obtain ⟨hf, e⟩ := h3 f d
    have hc : coeff (Finsupp.equivMapDomain (finCongr rfl) d) (τ f) ∈ ξ := by
      simpa only [key] using hf
    refine ⟨hc, ?_⟩
    rw [e]
    exact congrArg ρ (Subtype.ext (congrArg (fun d => coeff d (τ (f : K))) (key rfl d).symm))

noncomputable def restrictRingHom (ξ : Subalgebra vk.integer K) {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K) (hk : MapsCoeffsInto τ ξ) :
    ξ →+* MvPowerSeries σ ξ where
  toFun f := liftToSubalgebra (hk f f.2)
  map_one' := liftToSubalgebra_eq _ (by simp)
  map_mul' f g := liftToSubalgebra_eq _ (by rw [map_mul, map_liftToSubalgebra, map_liftToSubalgebra]; simp)
  map_zero' := liftToSubalgebra_eq _ (by simp)
  map_add' f g := liftToSubalgebra_eq _ (by
    rw [RingHom.map_add, map_liftToSubalgebra, map_liftToSubalgebra]
    exact (τ.toRingHom.map_add (f : K) (g : K)).symm)

theorem map_val_restrictRingHom (ξ : Subalgebra vk.integer K) {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K) (hk : MapsCoeffsInto τ ξ) (f : ξ) :
    map ξ.val.toRingHom (restrictRingHom ξ τ hk f) = τ f := map_liftToSubalgebra _

theorem restrictRingHom_eq (ξ : Subalgebra vk.integer K) {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K) (hk : MapsCoeffsInto τ ξ) (f : ξ)
    {G : MvPowerSeries σ ξ} (h : map ξ.val.toRingHom G = τ f) : restrictRingHom ξ τ hk f = G := liftToSubalgebra_eq _ h

noncomputable def inducedRingHom (ξ : Subalgebra vk.integer K) (ρ : ξ →ₐ[vk.integer] K') {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K)
    (hk : MapsCoeffsInto τ ξ) (hs : Function.Surjective ρ)
    (hK : ∀ f : ξ, ρ f = 0 → map ρ.toRingHom (restrictRingHom ξ τ hk f) = 0) : K' →+* MvPowerSeries σ K' :=
  RingHom.liftOfSurjective ρ.toRingHom hs
    ⟨(map ρ.toRingHom).comp (restrictRingHom ξ τ hk), fun f hf => RingHom.mem_ker.mpr (hK f (RingHom.mem_ker.mp hf))⟩

theorem inducedRingHom_apply (ξ : Subalgebra vk.integer K) (ρ : ξ →ₐ[vk.integer] K') {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K)
    (hk : MapsCoeffsInto τ ξ) (hs : Function.Surjective ρ)
    (hK : ∀ f : ξ, ρ f = 0 → map ρ.toRingHom (restrictRingHom ξ τ hk f) = 0) (f : ξ) :
    inducedRingHom ξ ρ τ hk hs hK (ρ f) = map ρ.toRingHom (restrictRingHom ξ τ hk f) :=
  RingHom.liftOfSurjective_comp_apply ρ.toRingHom hs _ f

theorem inducedRingHom_algebraMap (ξ : Subalgebra vk.integer K) (ρ : ξ →ₐ[vk.integer] K') {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K)
    (hk : MapsCoeffsInto τ ξ) (hs : Function.Surjective ρ)
    (hK : ∀ f : ξ, ρ f = 0 → map ρ.toRingHom (restrictRingHom ξ τ hk f) = 0) (c : k) :
    inducedRingHom ξ ρ τ hk hs hK (algebraMap k K' c) = algebraMap k (MvPowerSeries σ K') c := by
  have hO : ∀ c : k, vk c ≤ 1 → inducedRingHom ξ ρ τ hk hs hK (algebraMap k K' c) = C (algebraMap k K' c) := by
    intro c hc
    let r : vk.integer := ⟨c, (Valuation.mem_integer_iff _ _).2 hc⟩
    have h1 : algebraMap k K' c = ρ (algebraMap vk.integer ξ r) := (ρ.commutes r).symm
    have h2 : restrictRingHom ξ τ hk (algebraMap vk.integer ξ r) = C (algebraMap vk.integer ξ r) :=
      restrictRingHom_eq _ _ _ _ (by
        rw [map_C]
        show C (algebraMap k K c) = τ (algebraMap k K c)
        rw [τ.commutes, MvPowerSeries.algebraMap_apply])
    rw [h1, inducedRingHom_apply, h2, map_C]
    rfl
  rw [MvPowerSeries.algebraMap_apply]
  rcases le_total (vk c) 1 with h | h
  · exact hO c h
  have hc0 : c ≠ 0 := by rintro rfl; simp at h
  have e1 := hO c⁻¹ (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h)
  have hu : algebraMap k K' c * algebraMap k K' c⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hc0, map_one]
  calc inducedRingHom ξ ρ τ hk hs hK (algebraMap k K' c)
      = inducedRingHom ξ ρ τ hk hs hK (algebraMap k K' c) * (C (algebraMap k K' c⁻¹) * C (algebraMap k K' c)) := by
        rw [← map_mul, mul_comm (algebraMap k K' c⁻¹), hu, map_one, mul_one]
    _ = (inducedRingHom ξ ρ τ hk hs hK (algebraMap k K' c) * inducedRingHom ξ ρ τ hk hs hK (algebraMap k K' c⁻¹)) *
        C (algebraMap k K' c) := by rw [e1, mul_assoc]
    _ = C (algebraMap k K' c) := by rw [← map_mul, hu, map_one, one_mul]

noncomputable def inducedAlgHom (ξ : Subalgebra vk.integer K) (ρ : ξ →ₐ[vk.integer] K') {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K)
    (hk : MapsCoeffsInto τ ξ) (hs : Function.Surjective ρ)
    (hK : ∀ f : ξ, ρ f = 0 → map ρ.toRingHom (restrictRingHom ξ τ hk f) = 0) : K' →ₐ[k] MvPowerSeries σ K' :=
  AlgHom.mk (inducedRingHom ξ ρ τ hk hs hK) (inducedRingHom_algebraMap ξ ρ τ hk hs hK)

theorem inducedAlgHom_apply (ξ : Subalgebra vk.integer K) (ρ : ξ →ₐ[vk.integer] K') {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K)
    (hk : MapsCoeffsInto τ ξ) (hs : Function.Surjective ρ)
    (hK : ∀ f : ξ, ρ f = 0 → map ρ.toRingHom (restrictRingHom ξ τ hk f) = 0) (f : ξ) :
    inducedAlgHom ξ ρ τ hk hs hK (ρ f) = map ρ.toRingHom (restrictRingHom ξ τ hk f) :=
  inducedRingHom_apply ξ ρ τ hk hs hK f

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.InducedPresentationProperties
