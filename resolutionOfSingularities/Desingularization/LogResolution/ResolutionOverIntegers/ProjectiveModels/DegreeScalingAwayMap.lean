import Mathlib

open HomogeneousLocalization

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjEmbedding

variable {A B σ τ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] {𝒜 : ℕ → σ}
  [GradedRing 𝒜] [CommRing B] [SetLike τ B] [AddSubgroupClass τ B] {ℬ : ℕ → τ} [GradedRing ℬ]
  (φ : B →+* A) (d : ℕ) (hφ : ∀ n b, b ∈ ℬ n → φ b ∈ 𝒜 (n * d))

theorem powers_le_comap_powers (f : B) :
    Submonoid.powers f ≤ (Submonoid.powers (φ f)).comap φ := by
  rintro _ ⟨n, rfl⟩
  exact ⟨n, by simp⟩

noncomputable abbrev localizationAwayMap (f : B) :
    Localization (Submonoid.powers f) →+* Localization (Submonoid.powers (φ f)) :=
  IsLocalization.map _ φ (powers_le_comap_powers φ f)

include hφ in
noncomputable def awayMapOfDegreeScalingFun (f : B) (x : Away ℬ f) : Away 𝒜 (φ f) :=
  Quotient.map' (fun c => (⟨c.deg * d, ⟨φ c.num, hφ _ _ c.num.2⟩, ⟨φ c.den, hφ _ _ c.den.2⟩,
      powers_le_comap_powers φ f c.den_mem⟩ : NumDenSameDeg 𝒜 (Submonoid.powers (φ f))))
    (fun x y (e : x.embedding = y.embedding) => by
      apply_fun localizationAwayMap φ f at e
      simp_rw [HomogeneousLocalization.NumDenSameDeg.embedding, Localization.mk_eq_mk',
        IsLocalization.map_mk', ← Localization.mk_eq_mk'] at e
      exact e) x

theorem val_awayMapOfDegreeScalingFun (f : B) (x : Away ℬ f) :
    (awayMapOfDegreeScalingFun φ d hφ f x).val = localizationAwayMap φ f x.val := by
  obtain ⟨c, rfl⟩ := mk_surjective x
  simp only [awayMapOfDegreeScalingFun, val_mk]
  change Localization.mk _ _ = _
  rw [Localization.mk_eq_mk', Localization.mk_eq_mk', IsLocalization.map_mk']

noncomputable def awayMapOfDegreeScaling (f : B) : Away ℬ f →+* Away 𝒜 (φ f) where
  toFun := awayMapOfDegreeScalingFun φ d hφ f
  map_one' := val_injective _ (by rw [val_awayMapOfDegreeScalingFun, val_one, val_one, map_one])
  map_mul' x y := val_injective _ (by simp only [val_awayMapOfDegreeScalingFun, val_mul, map_mul])
  map_zero' := val_injective _ (by rw [val_awayMapOfDegreeScalingFun, val_zero, val_zero, map_zero])
  map_add' x y := val_injective _ (by simp only [val_awayMapOfDegreeScalingFun, val_add, map_add])

theorem val_awayMapOfDegreeScaling (f : B) (x : Away ℬ f) :
    (awayMapOfDegreeScaling φ d hφ f x).val = localizationAwayMap φ f x.val :=
  val_awayMapOfDegreeScalingFun φ d hφ f x

theorem awayMapOfDegreeScaling_awayMap {f g x : B} {e : ℕ} (hg : g ∈ ℬ e) (hx : x = f * g)
    (hx' : φ x = φ f * φ g) (a : Away ℬ f) :
    awayMapOfDegreeScaling φ d hφ x (awayMap ℬ hg hx a) =
      awayMap 𝒜 (hφ e g hg) hx' (awayMapOfDegreeScaling φ d hφ f a) := by
  apply val_injective
  rw [val_awayMapOfDegreeScaling, val_awayMap, val_awayMap, val_awayMapOfDegreeScaling]
  rw [← RingHom.comp_apply, ← RingHom.comp_apply]
  congr 1
  apply IsLocalization.ringHom_ext (Submonoid.powers f)
  ext b
  simp [Localization.awayLift, IsLocalization.Away.lift, IsLocalization.lift_eq,
    IsLocalization.map_eq]

theorem awayMapOfDegreeScaling_surjective {f : B} (hf : f ∈ ℬ 1)
    (hsurj : ∀ n, 1 ≤ n → ∀ a ∈ 𝒜 (n * d), ∃ b ∈ ℬ n, φ b = a) :
    Function.Surjective (awayMapOfDegreeScaling φ d hφ f) := by
  intro y
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective 𝒜 (hφ 1 f hf) y
  have h1 : a * φ f ∈ 𝒜 ((n + 1) * d) := by
    have := SetLike.mul_mem_graded ha (hφ 1 f hf)
    convert this using 2
    simp [smul_eq_mul]
    ring
  obtain ⟨b, hb, hba⟩ := hsurj (n + 1) (by omega) _ h1
  refine ⟨Away.mk ℬ hf (n + 1) b (by simpa using hb), ?_⟩
  apply val_injective
  rw [val_awayMapOfDegreeScaling, Away.val_mk, Away.val_mk, Localization.mk_eq_mk',
    IsLocalization.map_mk', ← Localization.mk_eq_mk']
  refine Localization.mk_eq_mk_iff.mpr (Localization.r_iff_exists.mpr ⟨1, ?_⟩)
  simp only [hba, map_pow, OneMemClass.coe_one, one_mul]
  ring

theorem awayMapOfDegreeScaling_isLocalizationElem_pow {f g : B} (hf : f ∈ ℬ 1) (hg : g ∈ ℬ 1) :
    (awayMapOfDegreeScaling φ d hφ f (Away.isLocalizationElem hf hg)) ^ d =
      Away.isLocalizationElem (hφ 1 f hf) (hφ 1 g hg) := by
  apply val_injective
  rw [val_pow, val_awayMapOfDegreeScaling, Away.val_mk, Away.val_mk, Localization.mk_eq_mk',
    IsLocalization.map_mk', ← Localization.mk_eq_mk', Localization.mk_pow]
  refine Localization.mk_eq_mk_iff.mpr (Localization.r_iff_exists.mpr ⟨1, ?_⟩)
  simp

end Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjEmbedding
