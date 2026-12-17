import Desingularization.FunctorialResolution.ChainConstruction.ValuativeChartConditions
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.ChainConstruction

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidQuotient

noncomputable section

variable {k A K : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing K] [Algebra A K] {Q : BigradedData A K}
  {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)]

def NormBound (S : JetSetup k A K Q q m) {ι : Type} (Ach : ι → Subalgebra k S.AmbientFunctionField) (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (d : ℕ)
    {R : Type u} [CommRing R] [Algebra k R] (toR : Q.bigradedAlgebra →+* R) (Tch : R) :
    ∀ (κ : Type u) [Field κ] [Algebra k κ], (R →ₐ[k] HahnRing κ) → ℝ → Prop :=
  fun κ _ _ η r => ∃ P : Q.FibrePoint (HahnRing κ), (∀ x, P.eval x = η (toR x)) ∧ ∃ (i₀ : ι) (y : Ach i₀ →ₐ[k] HahnRing κ),
    (∀ v (hv : S.ambientCoordinate v ∈ Ach i₀), y ⟨_, hv⟩ = S.basePointCoordinates P (η Tch) v) ∧
    r = setNorm y {a : Ach i₀ | (a : S.AmbientFunctionField) ∈ Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i₀)} ^ d

lemma formalPoint_ext {κ : Type u} [Field κ] (P P' : Q.FibrePoint (HahnRing κ)) (h : P.eval = P'.eval) : P = P' := by
  obtain ⟨e, he⟩ := P
  obtain ⟨e', he'⟩ := P'
  cases h
  rfl

lemma psiIdeal_eq_boundedValuationSet (S : JetSetup k A K Q q m) {ι : Type} (Ach : ι → Subalgebra k S.AmbientFunctionField) (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (d : ℕ)
    {R : Type u} [CommRing R] [Algebra k R] (toR : Q.bigradedAlgebra →+* R) (Tch : R) :
    jetIdealSet S Ach J d toR Tch = boundedValuationSet Tch (NormBound S Ach J d toR Tch) := by
  ext f
  simp only [jetIdealSet, boundedValuationSet, Set.mem_ofPred_eq]
  constructor
  · intro hf κ _ _ hκ η h0 h1 r hr
    obtain ⟨P, hP, i₀, y, hy, rfl⟩ := hr
    exact hf κ hκ η h0 h1 P hP i₀ y hy
  · intro hf κ _ _ hκ η h0 h1 P hP i₀ y hy
    exact hf κ hκ η h0 h1 _ ⟨P, hP, i₀, y, hy, rfl⟩

lemma normBound_unique (S : JetSetup k A K Q q m) {ι : Type} (Ach : ι → Subalgebra k S.AmbientFunctionField) (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (d : ℕ)
    (hco : ∀ i v, S.ambientCoordinate v ∈ Ach i) (hCoh : S.SupNormsCoherent Ach hco J)
    {R : Type u} [CommRing R] [Algebra k R] (toR : Q.bigradedAlgebra →+* R) (Tch : R) :
    ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ η : R →ₐ[k] HahnRing κ,
      0 < hahnNorm (η Tch) → hahnNorm (η Tch) < 1 → ∀ r r', NormBound S Ach J d toR Tch κ η r → NormBound S Ach J d toR Tch κ η r' →
        r = r' := by
  intro κ _ _ hκ η h0 h1 r r' hr hr'
  obtain ⟨P, hP, i₀, y, hy, rfl⟩ := hr
  obtain ⟨P', hP', i₁, y', hy', rfl⟩ := hr'
  have hPP : P = P' := formalPoint_ext P P' (RingHom.ext fun x => (hP x).trans (hP' x).symm)
  subst hPP
  have hT : y ⟨S.ambientCoordinate (Sum.inr (Sum.inl ())), hco i₀ _⟩ = η Tch := by
    rw [hy]
    simp [JetSetup.basePointCoordinates]
  have hsame : ∀ v, y ⟨S.ambientCoordinate v, hco i₀ v⟩ = y' ⟨S.ambientCoordinate v, hco i₁ v⟩ := fun v =>
    (hy v (hco i₀ v)).trans (hy' v (hco i₁ v)).symm
  rw [hCoh κ hκ i₀ i₁ y y' hsame (by rw [hT]; exact h0) (by rw [hT]; exact h1)]

lemma chart_of_tube_localization (S : JetSetup k A K Q q m) {ι : Type} (Ach : ι → Subalgebra k S.AmbientFunctionField) (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField)
    (d : ℕ) {R A₁ : Type u} [CommRing R] [Algebra k R] [CommRing A₁] [Algebra k A₁] (toR : Q.bigradedAlgebra →+* R) (Tch : R)
    (toA : Q.bigradedAlgebra →+* A₁) (T₁ : A₁) (u : R) (u₁ : A₁) (Φ : Localization.Away u ≃+* Localization.Away u₁)
    (hΦS : ∀ x, Φ (algebraMap R _ (toR x)) = algebraMap A₁ _ (toA x))
    (hΦT : Φ (algebraMap R _ Tch) = algebraMap A₁ _ T₁)
    (hkR : ∀ c : k, algebraMap k R c = toR (algebraMap A Q.bigradedAlgebra (algebraMap k A c)))
    (hkA : ∀ c : k, algebraMap k A₁ c = toA (algebraMap A Q.bigradedAlgebra (algebraMap k A c)))
    (JS : Ideal A₁) (N : ℕ) (hJS : T₁ ^ N ∈ JS) (hNR : NormalizedBlowupRegularOver JS T₁) (hN : IsNoetherianRing A₁)
    (hic : IsIntegrallyClosed A₁) (hft : Algebra.FiniteType k A₁) (hT₁ : T₁ ∈ nonZeroDivisors A₁)
    (hPt : ∀ (κ : Type u) [Field κ] (η : R →+* HahnRing κ), ∃ P : Q.FibrePoint (HahnRing κ), P.eval = η.comp toR)
    (hfun : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ η₁ : A₁ →ₐ[k] HahnRing κ,
      0 < hahnNorm (η₁ T₁) → hahnNorm (η₁ T₁) < 1 → ∀ P : Q.FibrePoint (HahnRing κ), (∀ s, P.eval s = η₁ (toA s)) →
        ∃ (i₀ : ι) (y : Ach i₀ →ₐ[k] HahnRing κ), (∀ v (hv : S.ambientCoordinate v ∈ Ach i₀), y ⟨_, hv⟩ = S.basePointCoordinates P (η₁ T₁) v) ∧
          setNorm η₁ (JS : Set A₁) = setNorm y {a : Ach i₀ | (a : S.AmbientFunctionField) ∈ Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i₀)} ^ d) :
    IsValuativeChart Tch (NormBound S Ach J d toR Tch) T₁ JS N u u₁ Φ := by
  refine ⟨hN, hic, hft, hT₁, fun c => by rw [hkR, hkA, hΦS], hΦT, hJS, hNR, ?_⟩
  intro κ _ _ hκ η η₁ hu hη₁ h0 h1
  have hA : ∀ s, η₁ (toA s) = η (toR s) := fun s => by
    rw [hη₁, ← hΦS, RingEquiv.symm_apply_apply]
    exact IsLocalization.lift_eq _ _
  have hT : η₁ T₁ = η Tch := by
    rw [hη₁, ← hΦT, RingEquiv.symm_apply_apply]
    exact IsLocalization.lift_eq _ _
  obtain ⟨P, hP⟩ := hPt κ (η : R →+* HahnRing κ)
  have hPA : ∀ s, P.eval s = η₁ (toA s) := fun s => by
    rw [hP, hA]; rfl
  obtain ⟨i₀, y, hy, hnorm⟩ := hfun κ hκ η₁ (by rw [hT]; exact h0) (by rw [hT]; exact h1) P hPA
  refine ⟨_, ⟨P, fun x => by rw [hP]; rfl, i₀, y, fun v hv => by rw [hy, hT], hnorm⟩, rfl⟩

end

end Desingularization.FunctorialResolution.ChainConstruction
