import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FiniteLocalBaseChange
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.FiniteBaseChange

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

namespace SpaceRestrictScalars

variable {Λ Λ'' K : Type u} [CommRing Λ] [CommRing Λ''] [Field K] [Algebra Λ K] [Algebra Λ'' Λ] [Algebra Λ'' K]
  [IsScalarTower Λ'' Λ K]

theorem restrictSubalgebra_injective : Function.Injective (restrictSubalgebra (Λ'' := Λ'') : Subalgebra Λ K → Subalgebra Λ'' K) :=
  Subalgebra.restrictScalars_injective Λ''

def subalgebraOfAlgebraMapMem (O : Subalgebra Λ'' K) (h : ∀ c : Λ, algebraMap Λ K c ∈ O) : Subalgebra Λ K :=
  { O.toSubsemiring with algebraMap_mem' := h }

theorem adjoin_eq_restrictSubalgebra_adjoin (S : Set K) (hS : ∀ c : Λ, algebraMap Λ K c ∈ S) :
    Algebra.adjoin Λ'' S = restrictSubalgebra (Λ'' := Λ'') (Algebra.adjoin Λ S) := by
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    intro x hx
    exact (Subalgebra.mem_restrictScalars Λ'').2 (Algebra.subset_adjoin hx)
  · have hl : ∀ c : Λ, algebraMap Λ K c ∈ Algebra.adjoin Λ'' S := fun c => Algebra.subset_adjoin (hS c)
    have h2 : Algebra.adjoin Λ S ≤ subalgebraOfAlgebraMapMem (Algebra.adjoin Λ'' S) hl := by
      rw [Algebra.adjoin_le_iff]
      intro x hx
      exact (Algebra.subset_adjoin hx : x ∈ Algebra.adjoin Λ'' S)
    intro x hx
    exact (h2 ((Subalgebra.mem_restrictScalars Λ'').1 hx) : x ∈ Algebra.adjoin Λ'' S)

theorem normalization_restrictSubalgebra (B : Subalgebra Λ K) : ToricExtension.normalization (restrictSubalgebra (Λ'' := Λ'') B) = restrictSubalgebra (normalization B) := by
  unfold ToricExtension.normalization
  refine adjoin_eq_restrictSubalgebra_adjoin (Λ'' := Λ'') {x : K | IsIntegral B x} (fun c => ?_)
  exact isIntegral_algebraMap (R := B) (A := K) (x := ⟨algebraMap Λ K c, B.algebraMap_mem c⟩)

theorem normalization_adjoin_restrictSubalgebra (R : Subalgebra Λ K) (T : Set K) :
    ToricExtension.normalization (Algebra.adjoin Λ'' ((restrictSubalgebra (Λ'' := Λ'') R : Set K) ∪ T)) =
      restrictSubalgebra (ToricExtension.normalization (Algebra.adjoin Λ ((R : Set K) ∪ T))) := by
  rw [adjoin_eq_restrictSubalgebra_adjoin ((restrictSubalgebra (Λ'' := Λ'') R : Set K) ∪ T) (fun c => Or.inl (R.algebraMap_mem c))]
  exact normalization_restrictSubalgebra _

theorem idealSheafBaseChange_restrictSubalgebra (h1 : ∀ R : Subalgebra Λ K, subalgebraAdjoin (restrictSubalgebra (Λ'' := Λ'') R) = R) (J : IdealSheaf Λ K) (R : Subalgebra Λ K) :
    idealSheafBaseChange (Λ'' := Λ'') J (restrictSubalgebra R) = J R := by
  show J (subalgebraAdjoin (restrictSubalgebra (Λ'' := Λ'') R)) = J R
  rw [h1]

theorem spanIn_restrictSubalgebra (R : Subalgebra Λ K) (S : Set K) : spanIn (restrictSubalgebra (Λ'' := Λ'') R) S = spanIn R S := rfl

theorem isNormalVariety_spaceRestrictScalars (h3 : ∀ A : Subalgebra Λ K, ToricExtension.IsNormalAffineChart A ↔ ToricExtension.IsNormalAffineChart (restrictSubalgebra (Λ'' := Λ'') A))
    (h4 : ∀ A : Subalgebra Λ K, spec (restrictSubalgebra (Λ'' := Λ'') A) = restrictSubalgebra '' spec A)
    {W : PointSpace Λ K} (hW : IsNormalVariety W) : IsNormalVariety (spaceRestrictScalars (Λ'' := Λ'') W) := by
  obtain ⟨⟨s, hsf, hsn, hsc, hWs⟩, hsep⟩ := hW
  refine ⟨⟨restrictSubalgebra '' s, hsf.image _, hsn.image _, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    exact (h3 A).1 (hsc A hA)
  · show restrictSubalgebra '' W = _
    rw [hWs, Set.image_iUnion₂, Set.biUnion_image]
    simp only [h4]
  · rintro _ ⟨R, hR, rfl⟩ _ ⟨R', hR', rfl⟩ O hO hd hd'
    have hOl : ∀ c : Λ, algebraMap Λ K c ∈ O := fun c => hd.1 ((Subalgebra.mem_restrictScalars Λ'').2 (R.algebraMap_mem c))
    rw [hsep R hR R' hR' (subalgebraOfAlgebraMapMem O hOl) hO hd hd']

theorem isNormalVariety_of_spaceRestrictScalars (h3 : ∀ A : Subalgebra Λ K, ToricExtension.IsNormalAffineChart A ↔ ToricExtension.IsNormalAffineChart (restrictSubalgebra (Λ'' := Λ'') A))
    (h4 : ∀ A : Subalgebra Λ K, spec (restrictSubalgebra (Λ'' := Λ'') A) = restrictSubalgebra '' spec A)
    (h5 : ∀ A : Subalgebra Λ'' K, ToricExtension.IsNormalAffineChart A → ∃ A' : Subalgebra Λ K, A = restrictSubalgebra A')
    {W : PointSpace Λ K} (hW : IsNormalVariety (spaceRestrictScalars (Λ'' := Λ'') W)) : IsNormalVariety W := by
  obtain ⟨⟨s, hsf, hsn, hsc, hWs⟩, hsep⟩ := hW
  have hs : ∀ A ∈ s, ∃ A', A = restrictSubalgebra A' := fun A hA => h5 A (hsc A hA)
  refine ⟨⟨restrictSubalgebra ⁻¹' s, hsf.preimage (fun _ _ _ _ h => restrictSubalgebra_injective h), ?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨A, hA⟩ := hsn
    obtain ⟨A', rfl⟩ := hs A hA
    exact ⟨A', hA⟩
  · intro A hA
    exact (h3 A).2 (hsc _ hA)
  · apply Set.image_injective.2 (restrictSubalgebra_injective (Λ'' := Λ''))
    rw [Set.image_iUnion₂]
    change spaceRestrictScalars W = _
    rw [hWs]
    ext x
    simp only [Set.mem_iUnion, Set.mem_preimage]
    constructor
    · rintro ⟨A, hA, hx⟩
      obtain ⟨A', rfl⟩ := hs A hA
      exact ⟨A', hA, by rw [← h4]; exact hx⟩
    · rintro ⟨A', hA, hx⟩
      exact ⟨restrictSubalgebra A', hA, by rw [h4]; exact hx⟩
  · intro R hR R' hR' O hO hd hd'
    exact restrictSubalgebra_injective (hsep (restrictSubalgebra R) ⟨R, hR, rfl⟩ (restrictSubalgebra R') ⟨R', hR', rfl⟩ (restrictSubalgebra O) hO hd hd')

theorem isOpenSubspace_iff_spaceRestrictScalars (h3 : ∀ A : Subalgebra Λ K, ToricExtension.IsNormalAffineChart A ↔ ToricExtension.IsNormalAffineChart (restrictSubalgebra (Λ'' := Λ'') A))
    (h4 : ∀ A : Subalgebra Λ K, spec (restrictSubalgebra (Λ'' := Λ'') A) = restrictSubalgebra '' spec A)
    (h5 : ∀ A : Subalgebra Λ'' K, ToricExtension.IsNormalAffineChart A → ∃ A' : Subalgebra Λ K, A = restrictSubalgebra A')
    (V W : PointSpace Λ K) :
    IsOpenSubspace V W ↔ IsOpenSubspace (spaceRestrictScalars (Λ'' := Λ'') V) (spaceRestrictScalars W) := by
  constructor
  · rintro ⟨hVW, hV⟩
    refine ⟨Set.image_mono hVW, ?_⟩
    rintro _ ⟨R, hR, rfl⟩
    obtain ⟨A, hA, hRA, hAV⟩ := hV R hR
    exact ⟨restrictSubalgebra A, (h3 A).1 hA, by rw [h4]; exact ⟨R, hRA, rfl⟩, by rw [h4]; exact Set.image_mono hAV⟩
  · rintro ⟨hVW, hV⟩
    refine ⟨(Set.image_subset_image_iff restrictSubalgebra_injective).1 hVW, ?_⟩
    intro R hR
    obtain ⟨A'', hA, hRA, hAV⟩ := hV (restrictSubalgebra R) ⟨R, hR, rfl⟩
    obtain ⟨A, rfl⟩ := h5 A'' hA
    rw [h4] at hRA hAV
    exact ⟨A, (h3 A).2 hA, restrictSubalgebra_injective.mem_set_image.1 hRA, (Set.image_subset_image_iff restrictSubalgebra_injective).1 hAV⟩

theorem isCoherentIdeal_iff_spaceRestrictScalars (h1 : ∀ R : Subalgebra Λ K, subalgebraAdjoin (restrictSubalgebra (Λ'' := Λ'') R) = R)
    (h3 : ∀ A : Subalgebra Λ K, ToricExtension.IsNormalAffineChart A ↔ ToricExtension.IsNormalAffineChart (restrictSubalgebra (Λ'' := Λ'') A))
    (h4 : ∀ A : Subalgebra Λ K, spec (restrictSubalgebra (Λ'' := Λ'') A) = restrictSubalgebra '' spec A)
    (h5 : ∀ A : Subalgebra Λ'' K, ToricExtension.IsNormalAffineChart A → ∃ A' : Subalgebra Λ K, A = restrictSubalgebra A')
    (W : PointSpace Λ K) (J : IdealSheaf Λ K) :
    IsCoherentIdeal W J ↔ IsCoherentIdeal (spaceRestrictScalars (Λ'' := Λ'') W) (idealSheafBaseChange J) := by
  constructor
  · intro hJ A'' hA hAW
    obtain ⟨A, rfl⟩ := h5 A'' hA
    rw [h4] at hAW
    obtain ⟨S, hSf, hSA, hS0, hS⟩ := hJ A ((h3 A).2 hA) ((Set.image_subset_image_iff restrictSubalgebra_injective).1 hAW)
    refine ⟨S, hSf, hSA, hS0, ?_⟩
    rw [h4]
    rintro _ ⟨R, hR, rfl⟩
    rw [idealSheafBaseChange_restrictSubalgebra h1]
    exact hS R hR
  · intro hJ A hA hAW
    obtain ⟨S, hSf, hSA, hS0, hS⟩ := hJ (restrictSubalgebra A) ((h3 A).1 hA) (by rw [h4]; exact Set.image_mono hAW)
    refine ⟨S, hSf, hSA, hS0, fun R hR => ?_⟩
    have := hS (restrictSubalgebra R) (by rw [h4]; exact ⟨R, hR, rfl⟩)
    rwa [idealSheafBaseChange_restrictSubalgebra h1] at this

theorem isCosupportedIn_iff_spaceRestrictScalars (h1 : ∀ R : Subalgebra Λ K, subalgebraAdjoin (restrictSubalgebra (Λ'' := Λ'') R) = R)
    (W : PointSpace Λ K) (J π : IdealSheaf Λ K) :
    IsCosupportedIn W J π ↔ IsCosupportedIn (spaceRestrictScalars (Λ'' := Λ'') W) (idealSheafBaseChange J) (idealSheafBaseChange π) := by
  constructor
  · rintro h _ ⟨R, hR, rfl⟩
    rw [idealSheafBaseChange_restrictSubalgebra h1, idealSheafBaseChange_restrictSubalgebra h1]
    exact h R hR
  · intro h R hR
    have := h (restrictSubalgebra R) ⟨R, hR, rfl⟩
    rwa [idealSheafBaseChange_restrictSubalgebra h1, idealSheafBaseChange_restrictSubalgebra h1] at this

theorem idealSheafBaseChange_pullback (h1 : ∀ R : Subalgebra Λ K, subalgebraAdjoin (restrictSubalgebra (Λ'' := Λ'') R) = R)
    (W : PointSpace Λ K) (J : IdealSheaf Λ K) (R : Subalgebra Λ K) :
    idealSheafBaseChange (Λ'' := Λ'') (pullback W J) (restrictSubalgebra R) = pullback (spaceRestrictScalars (Λ'' := Λ'') W) (idealSheafBaseChange J) (restrictSubalgebra R) := by
  rw [idealSheafBaseChange_restrictSubalgebra h1]
  simp only [pullback]
  rw [spanIn_restrictSubalgebra]
  congr 1
  ext f
  constructor
  · rintro ⟨R0, hR0, hd, hf⟩
    exact ⟨restrictSubalgebra R0, ⟨R0, hR0, rfl⟩, hd, by rw [idealSheafBaseChange_restrictSubalgebra h1]; exact hf⟩
  · rintro ⟨_, ⟨R0, hR0, rfl⟩, hd, hf⟩
    rw [idealSheafBaseChange_restrictSubalgebra h1] at hf
    exact ⟨R0, hR0, hd, hf⟩

theorem spaceRestrictScalars_normalizedBlowup (h1 : ∀ R : Subalgebra Λ K, subalgebraAdjoin (restrictSubalgebra (Λ'' := Λ'') R) = R)
    (h4 : ∀ A : Subalgebra Λ K, spec (restrictSubalgebra (Λ'' := Λ'') A) = restrictSubalgebra '' spec A)
    (W : PointSpace Λ K) (J : IdealSheaf Λ K) :
    spaceRestrictScalars (Λ'' := Λ'') (normalizedBlowup W J) = normalizedBlowup (spaceRestrictScalars W) (idealSheafBaseChange J) := by
  ext R''
  constructor
  · rintro ⟨R', ⟨R, hR, j, hj, hj0, A, rfl, hRA, hd⟩, rfl⟩
    refine ⟨restrictSubalgebra R, ⟨R, hR, rfl⟩, j, by rw [idealSheafBaseChange_restrictSubalgebra h1]; exact hj, hj0, _, rfl, ?_, hd⟩
    rw [idealSheafBaseChange_restrictSubalgebra h1, normalization_adjoin_restrictSubalgebra, h4]
    exact ⟨R', hRA, rfl⟩
  · rintro ⟨_, ⟨R, hR, rfl⟩, j, hj, hj0, A, rfl, hRA, hd⟩
    rw [idealSheafBaseChange_restrictSubalgebra h1] at hj hRA
    rw [normalization_adjoin_restrictSubalgebra, h4] at hRA
    obtain ⟨R', hR', rfl⟩ := hRA
    exact ⟨R', ⟨R, hR, j, hj, hj0, _, rfl, hR', hd⟩, rfl⟩

def logCoordinatesRestrictScalars {R : Subalgebra Λ K} {p : Set K} (C : LogCoordinates R p) : LogCoordinates (restrictSubalgebra (Λ'' := Λ'') R) p :=
  ⟨C.r, C.c, C.e, C.Q, C.y, C.fg, C.sat, C.gen, C.mem, C.yR, C.maxl, C.dimq, C.dim, C.mono, C.inj, C.bdry⟩

def logCoordinatesOfRestrictScalars {R : Subalgebra Λ K} {p : Set K} (C : LogCoordinates (restrictSubalgebra (Λ'' := Λ'') R) p) : LogCoordinates R p :=
  ⟨C.r, C.c, C.e, C.Q, C.y, C.fg, C.sat, C.gen, C.mem, C.yR, C.maxl, C.dimq, C.dim, C.mono, C.inj, C.bdry⟩

theorem isLogRegular_iff_idealSheafBaseChange (h1 : ∀ R : Subalgebra Λ K, subalgebraAdjoin (restrictSubalgebra (Λ'' := Λ'') R) = R)
    (π : IdealSheaf Λ K) (R : Subalgebra Λ K) : IsLogRegular π R ↔ IsLogRegular (idealSheafBaseChange (Λ'' := Λ'') π) (restrictSubalgebra R) := by
  unfold IsLogRegular
  rw [idealSheafBaseChange_restrictSubalgebra h1]
  exact ⟨fun ⟨C⟩ => ⟨logCoordinatesRestrictScalars C⟩, fun ⟨C⟩ => ⟨logCoordinatesOfRestrictScalars C⟩⟩

theorem isSncAt_iff_idealSheafBaseChange (h1 : ∀ R : Subalgebra Λ K, subalgebraAdjoin (restrictSubalgebra (Λ'' := Λ'') R) = R)
    (π : IdealSheaf Λ K) (R : Subalgebra Λ K) : IsSncAt π R ↔ IsSncAt (idealSheafBaseChange (Λ'' := Λ'') π) (restrictSubalgebra R) := by
  unfold IsSncAt
  rw [idealSheafBaseChange_restrictSubalgebra h1]
  exact ⟨fun ⟨C, hC⟩ => ⟨logCoordinatesRestrictScalars C, hC⟩, fun ⟨C, hC⟩ => ⟨logCoordinatesOfRestrictScalars C, hC⟩⟩

end SpaceRestrictScalars

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.FiniteBaseChange.SpaceRestrictScalars in
theorem spaceNotionsRestrictScalars_of_chartsRestrictScalars (hC : ChartsRestrictScalars.{u}) : SpaceNotionsRestrictScalars.{u} := by
  intro Λ Λ'' K _ _ _ _ _ _ _ hB
  obtain ⟨h1, -, h3, h4, h5⟩ := hC Λ Λ'' K hB
  exact ⟨fun W => ⟨isNormalVariety_spaceRestrictScalars h3 h4, isNormalVariety_of_spaceRestrictScalars h3 h4 h5⟩, fun V W _ => isOpenSubspace_iff_spaceRestrictScalars h3 h4 h5 V W,
    fun W J _ => isCoherentIdeal_iff_spaceRestrictScalars h1 h3 h4 h5 W J, isCosupportedIn_iff_spaceRestrictScalars h1, idealSheafBaseChange_pullback h1, fun W J _ _ => spaceRestrictScalars_normalizedBlowup h1 h4 W J,
    isLogRegular_iff_idealSheafBaseChange h1, isSncAt_iff_idealSheafBaseChange h1⟩

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.FiniteBaseChange
