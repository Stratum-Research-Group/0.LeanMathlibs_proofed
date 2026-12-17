import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.BotSubalgebraHom
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.InducedSeriesMaps
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.InducedPresentationProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem inducesPresentation_mk_iff {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} {N : ℕ} {τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin N) K}
    {i0 : ∀ f, constantCoeff (τ f) = f} {T : K} {ε : Fin N → Bool} {fT : τ T = C T}
    {τ' : K' →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin N) K'} {i0' : ∀ f, constantCoeff (τ' f) = f} {T' : K'}
    {ε' : Fin N → Bool} {fT' : τ' T' = C T'} :
    InducesPresentation ξ ρ ⟨N, τ, i0, T, ε, fT⟩ ⟨N, τ', i0', T', ε', fT'⟩ ↔
      (∀ a, ε' a = ε a) ∧ (∃ hT : T ∈ ξ, T' = ρ ⟨T, hT⟩) ∧ IsInducedSeriesMap ξ ρ τ τ' := by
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

noncomputable def restrictedRingHom (ξ : Subalgebra k K) {σ : Type} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (hk : Preserves τ ξ) :
    ξ →+* MvPowerSeries σ ξ where
  toFun f := liftCoeffs (hk f f.2)
  map_one' := liftCoeffs_eq_of_map_eq _ (by simp)
  map_mul' f g := liftCoeffs_eq_of_map_eq _ (by rw [map_mul, map_liftCoeffs, map_liftCoeffs]; simp)
  map_zero' := liftCoeffs_eq_of_map_eq _ (by simp)
  map_add' f g := liftCoeffs_eq_of_map_eq _ (by rw [map_add, map_liftCoeffs, map_liftCoeffs]; simp)

theorem map_restrictedRingHom (ξ : Subalgebra k K) {σ : Type} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (hk : Preserves τ ξ) (f : ξ) :
    map ξ.val.toRingHom (restrictedRingHom ξ τ hk f) = τ f := map_liftCoeffs _

theorem restrictedRingHom_eq_of_map_eq (ξ : Subalgebra k K) {σ : Type} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (hk : Preserves τ ξ) (f : ξ)
    {G : MvPowerSeries σ ξ} (h : map ξ.val.toRingHom G = τ f) : restrictedRingHom ξ τ hk f = G := liftCoeffs_eq_of_map_eq _ h

noncomputable def inducedRingHom (ξ : Subalgebra k K) (ρ : ξ →ₐ[k] K') {σ : Type} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K)
    (hk : Preserves τ ξ) (hs : Function.Surjective ρ)
    (hK : ∀ f : ξ, ρ f = 0 → map ρ.toRingHom (restrictedRingHom ξ τ hk f) = 0) : K' →+* MvPowerSeries σ K' :=
  RingHom.liftOfSurjective ρ.toRingHom hs
    ⟨(map ρ.toRingHom).comp (restrictedRingHom ξ τ hk), fun f hf => RingHom.mem_ker.mpr (hK f (RingHom.mem_ker.mp hf))⟩

theorem inducedRingHom_apply (ξ : Subalgebra k K) (ρ : ξ →ₐ[k] K') {σ : Type} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K)
    (hk : Preserves τ ξ) (hs : Function.Surjective ρ)
    (hK : ∀ f : ξ, ρ f = 0 → map ρ.toRingHom (restrictedRingHom ξ τ hk f) = 0) (f : ξ) :
    inducedRingHom ξ ρ τ hk hs hK (ρ f) = map ρ.toRingHom (restrictedRingHom ξ τ hk f) :=
  RingHom.liftOfSurjective_comp_apply ρ.toRingHom hs _ f

noncomputable def inducedAlgHom (ξ : Subalgebra k K) (ρ : ξ →ₐ[k] K') {σ : Type} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K)
    (hk : Preserves τ ξ) (hs : Function.Surjective ρ)
    (hK : ∀ f : ξ, ρ f = 0 → map ρ.toRingHom (restrictedRingHom ξ τ hk f) = 0) : K' →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K' :=
  AlgHom.mk (inducedRingHom ξ ρ τ hk hs hK) (Desingularization.LogResolution.FFiniteRings.PDegree.map_algebraMap_bot _)

theorem inducedAlgHom_apply (ξ : Subalgebra k K) (ρ : ξ →ₐ[k] K') {σ : Type} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K)
    (hk : Preserves τ ξ) (hs : Function.Surjective ρ)
    (hK : ∀ f : ξ, ρ f = 0 → map ρ.toRingHom (restrictedRingHom ξ τ hk f) = 0) (f : ξ) :
    inducedAlgHom ξ ρ τ hk hs hK (ρ f) = map ρ.toRingHom (restrictedRingHom ξ τ hk f) :=
  inducedRingHom_apply ξ ρ τ hk hs hK f

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.InducedPresentationProperties
