import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ComponentExpansion
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeTorusCommutesInduced
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable (i : K →ₐ[k] K') {ι : Type} [Fintype ι] (v : ι → K') {j j' : ℕ} (G : TorusGrading k K j)
  (G' : TorusGrading k K' j') (σ : Fin j' ≃ Fin j ⊕ ι) (tor : LocalPresentation k K) (tor' : LocalPresentation k K')

omit [Algebra k K'] in
theorem eq_on_adjoin_of_eq_on_algebraMap {L : Type u} [CommRing L] (S : Set K)
    (φ ψ : K →+* L) (hk : ∀ c : k, φ (algebraMap k K c) = ψ (algebraMap k K c)) (h : ∀ f ∈ S, φ f = ψ f) :
    ∀ f ∈ IntermediateField.adjoin k S, φ f = ψ f := by
  intro f hf
  induction hf using IntermediateField.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap x => exact hk x
  | add x y _ _ hx hy => simp [hx, hy]
  | mul x y _ _ hx hy => simp [hx, hy]
  | inv x _ hx =>
    by_cases h0 : x = 0
    · simp [h0]
    have h1 : φ x * φ x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
    have h2 : ψ x * ψ x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
    calc φ x⁻¹ = φ x⁻¹ * (ψ x * ψ x⁻¹) := by rw [h2, mul_one]
      _ = (φ x * φ x⁻¹) * ψ x⁻¹ := by rw [← hx]; ring
      _ = ψ x⁻¹ := by rw [h1, one_mul]

theorem expansion_map_eq_rename_mapCoeffs (hB : PowerSeriesHomExtensionLaws k) (hpc : ∀ l e, (G'.pc (fun b => Sum.elim l e (σ b)) : Set K') = cubeGradedPiece i G v l e)
    (hN : tor.N = j) (hN' : tor'.N = j')
    (hτ : ∀ l : Fin j → ℤ, ∀ f ∈ G.pc l, tor.τ f * ∏ b : Fin tor.N, (1 + X b) ^ (-l (Fin.cast hN b)).toNat =
      C f * ∏ b : Fin tor.N, (1 + X b) ^ (l (Fin.cast hN b)).toNat)
    (hτ' : ∀ l : Fin j' → ℤ, ∀ f ∈ G'.pc l, tor'.τ f * ∏ b : Fin tor'.N, (1 + X b) ^ (-l (Fin.cast hN' b)).toNat =
      C f * ∏ b : Fin tor'.N, (1 + X b) ^ (l (Fin.cast hN' b)).toNat) (x : K) :
    tor'.τ (i x) = rename (baseVarEmbedding σ hN hN') (mapCoeffs i (tor.τ x)) := by
  have : IsDomain (MvPowerSeries (Fin tor'.N) K') := NoZeroDivisors.to_isDomain _
  let Ψ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin tor'.N) K' :=
    ((rename (baseVarEmbedding σ hN hN') : MvPowerSeries (Fin tor.N) K' →ₐ[K'] _).restrictScalars (⊥ : Subfield k)).comp
      ((MvPowerSeries.mapAlgHom (i.restrictScalars (⊥ : Subfield k))).comp tor.τ)
  have hΨ : ∀ y, Ψ y = rename (baseVarEmbedding σ hN hN') (mapCoeffs i (tor.τ y)) := by
    intro y; rw [mapCoeffs_eq_map]; rfl
  have hhom : ∀ l, ∀ f ∈ G.pc l, tor'.τ (i f) = Ψ f := by
    intro l f hl
    rw [hΨ, expansion_map_of_mem_component i v G G' σ tor tor' hpc hN hN' hτ hτ' l f hl]
  have key := eq_on_adjoin_of_eq_on_algebraMap (k := k) (⋃ l, (G.pc l : Set K))
    ((tor'.τ : K' →+* MvPowerSeries (Fin tor'.N) K').comp (i : K →+* K')) (Ψ : K →+* MvPowerSeries (Fin tor'.N) K')
    (fun c => hhom 0 _ (by rw [Algebra.algebraMap_eq_smul_one]; exact (G.pc 0).smul_mem c G.one))
    (fun f hf => by
      obtain ⟨l, hl⟩ := Set.mem_iUnion.1 hf
      exact hhom l f hl) x (by rw [adjoin_iUnion_component_eq_top G]; trivial)
  rw [← hΨ]
  exact key

theorem expansion_cubeVariable_eq (hpc : ∀ l e, (G'.pc (fun b => Sum.elim l e (σ b)) : Set K') = cubeGradedPiece i G v l e)
    (hN' : tor'.N = j')
    (hτ' : ∀ l : Fin j' → ℤ, ∀ f ∈ G'.pc l, tor'.τ f * ∏ b : Fin tor'.N, (1 + X b) ^ (-l (Fin.cast hN' b)).toNat =
      C f * ∏ b : Fin tor'.N, (1 + X b) ^ (l (Fin.cast hN' b)).toNat) (a : ι) :
    tor'.τ (v a) = C (v a) * (1 + X ((cubeTorusVarEquiv σ hN').symm (Sum.inr a))) := by
  classical
  have hva : v a ∈ G'.pc (fun b => Sum.elim (0 : Fin j → ℤ) (Pi.single a (1 : ℤ)) (σ b)) := by
    have : v a ∈ (G'.pc (fun b => Sum.elim (0 : Fin j → ℤ) (Pi.single a (1 : ℤ)) (σ b)) : Set K') := by
      rw [hpc]
      refine ⟨1, G.one, ?_⟩
      rw [map_one, one_mul, Fintype.prod_eq_single a]
      · simp
      · intro b hb; simp [Pi.single_apply, hb]
    exact this
  have h1 := hτ' _ _ hva
  have e1 := prod_one_add_X_pow_cast_eq_mul (R := K') σ hN' (fun s => (-Sum.elim (0 : Fin j → ℤ) (Pi.single a (1 : ℤ)) s).toNat)
  have e2 := prod_one_add_X_pow_cast_eq_mul (R := K') σ hN' (fun s => (Sum.elim (0 : Fin j → ℤ) (Pi.single a (1 : ℤ)) s).toNat)
  beta_reduce at e1 e2
  rw [e1, e2] at h1
  have p1 : ∀ b : ι, (-((Pi.single a 1 : ι → ℤ) b)).toNat = 0 := by
    intro b; by_cases hb : b = a
    · subst hb; simp
    · simp [Pi.single_apply, hb]
  have p2 : (∏ b : ι, (1 + X ((cubeTorusVarEquiv σ hN').symm (Sum.inr b)) : MvPowerSeries (Fin tor'.N) K') ^
      ((Pi.single a 1 : ι → ℤ) b).toNat) = 1 + X ((cubeTorusVarEquiv σ hN').symm (Sum.inr a)) := by
    rw [Fintype.prod_eq_single a]
    · simp
    · intro b hb; simp [Pi.single_apply, hb]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, neg_zero, Int.toNat_zero, pow_zero,
    Finset.prod_const_one, one_mul, p1, mul_one, p2] at h1
  exact h1
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeTorusCommutesInduced
