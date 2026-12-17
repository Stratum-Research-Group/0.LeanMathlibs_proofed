import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.ChartsRestrictScalars
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.SpaceRestrictScalars
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FramesRestrictScalars
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ComponentFrame
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ToricLogBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.BaseChangeRealizability
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.QuasiProjectiveRestrictScalars
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FiniteBaseChangeDatum
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartBundle
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.FiniteBaseChange

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

section
variable {Λ Λ'' K : Type u} [CommRing Λ] [CommRing Λ''] [Field K] [Algebra Λ K] [Algebra Λ'' Λ] [Algebra Λ'' K]
  [IsScalarTower Λ'' Λ K]

def IsIdealSheafRestrictScalars (J : IdealSheaf Λ K) (J'' : IdealSheaf Λ'' K) : Prop := ∀ R : Subalgebra Λ K, J'' (restrictSubalgebra R) = J R

def idealSheafDescent (J'' : IdealSheaf Λ'' K) : IdealSheaf Λ K := fun R => J'' (restrictSubalgebra R)

abbrev divisorsRestrictScalars {m : ℕ} (D : Fin m → Set (Subalgebra Λ K)) : Fin m → Set (Subalgebra Λ'' K) := fun i => restrictSubalgebra '' D i

theorem isIdealSheafRestrictScalars_idealSheafBaseChange (J : IdealSheaf Λ K) : IsIdealSheafRestrictScalars J (idealSheafBaseChange (Λ'' := Λ'') J) :=
  fun R => SpaceRestrictScalars.idealSheafBaseChange_restrictSubalgebra ChartRestrictScalars.subalgebraAdjoin_restrictSubalgebra J R

theorem isIdealSheafRestrictScalars_idealSheafDescent (J'' : IdealSheaf Λ'' K) : IsIdealSheafRestrictScalars (idealSheafDescent (Λ := Λ) J'') J'' := fun _ => rfl

theorem restrictSubalgebra_injective : Function.Injective (restrictSubalgebra (Λ'' := Λ'') : Subalgebra Λ K → Subalgebra Λ'' K) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.FiniteBaseChange.SpaceRestrictScalars.restrictSubalgebra_injective

theorem restrictSubalgebra_mem_spaceRestrictScalars_iff {W : PointSpace Λ K} {R : Subalgebra Λ K} : restrictSubalgebra (Λ'' := Λ'') R ∈ spaceRestrictScalars (Λ'' := Λ'') W ↔ R ∈ W :=
  restrictSubalgebra_injective.mem_set_image

theorem spaceRestrictScalars_injective : Function.Injective (spaceRestrictScalars (Λ'' := Λ'') : PointSpace Λ K → PointSpace Λ'' K) :=
  Set.image_injective.2 restrictSubalgebra_injective

theorem IsIdealSheafRestrictScalars.idealMul {I J : IdealSheaf Λ K} {I'' J'' : IdealSheaf Λ'' K} (hI : IsIdealSheafRestrictScalars I I'') (hJ : IsIdealSheafRestrictScalars J J'') :
    IsIdealSheafRestrictScalars (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealMul I J) (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealMul I'' J'') := fun R => by
  show spanIn (restrictSubalgebra (Λ'' := Λ'') R) {f | ∃ a ∈ I'' (restrictSubalgebra R), ∃ b ∈ J'' (restrictSubalgebra R), f = a * b} = _
  rw [hI R, hJ R]; rfl

theorem IsIdealSheafRestrictScalars.pullback {J : IdealSheaf Λ K} {J'' : IdealSheaf Λ'' K} (hJ : IsIdealSheafRestrictScalars J J'') (W : PointSpace Λ K) :
    IsIdealSheafRestrictScalars (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback W J) (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback (spaceRestrictScalars (Λ'' := Λ'') W) J'') := fun R => by
  show spanIn (restrictSubalgebra (Λ'' := Λ'') R) {f | ∃ R0 ∈ spaceRestrictScalars (Λ'' := Λ'') W, Dominates (restrictSubalgebra R) R0 ∧ f ∈ J'' R0} =
    spanIn R {f | ∃ R0 ∈ W, Dominates R R0 ∧ f ∈ J R0}
  rw [SpaceRestrictScalars.spanIn_restrictSubalgebra]
  congr 1
  ext f
  constructor
  · rintro ⟨_, ⟨R0, hR0, rfl⟩, hd, hf⟩
    rw [hJ R0] at hf
    exact ⟨R0, hR0, hd, hf⟩
  · rintro ⟨R0, hR0, hd, hf⟩
    exact ⟨restrictSubalgebra R0, ⟨R0, hR0, rfl⟩, hd, by rw [hJ R0]; exact hf⟩

theorem isIdealSheafRestrictScalars_divisorIdeal (Ds : Set (Subalgebra Λ K)) :
    IsIdealSheafRestrictScalars (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal Ds) (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal (restrictSubalgebra (Λ'' := Λ'') '' Ds)) := fun R => by
  ext f
  constructor
  · rintro ⟨hf, h⟩
    exact ⟨hf, fun O hO hRO => h (restrictSubalgebra O) ⟨O, hO, rfl⟩ hRO⟩
  · rintro ⟨hf, h⟩
    refine ⟨hf, ?_⟩
    rintro _ ⟨O, hO, rfl⟩ hRO
    exact h O hO hRO

theorem isIdealSheafRestrictScalars_allDivisorsIdeal {m : ℕ} (D : Fin m → Set (Subalgebra Λ K)) :
    IsIdealSheafRestrictScalars (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal D) (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal (divisorsRestrictScalars (Λ'' := Λ'') D)) := by
  have : (⋃ i, divisorsRestrictScalars (Λ'' := Λ'') D i) = restrictSubalgebra (Λ'' := Λ'') '' ⋃ i, D i := (Set.image_iUnion).symm
  unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal
  rw [this]
  exact isIdealSheafRestrictScalars_divisorIdeal _

theorem IsIdealSheafRestrictScalars.boundaryIdealWithDivisors {π : IdealSheaf Λ K} {π'' : IdealSheaf Λ'' K} (hπ : IsIdealSheafRestrictScalars π π'') {m : ℕ} (D : Fin m → Set (Subalgebra Λ K)) :
    IsIdealSheafRestrictScalars (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D) (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π'' (divisorsRestrictScalars (Λ'' := Λ'') D)) := hπ.idealMul (isIdealSheafRestrictScalars_allDivisorsIdeal D)

theorem isPrincipalAt_iff {J : IdealSheaf Λ K} {J'' : IdealSheaf Λ'' K} (hJ : IsIdealSheafRestrictScalars J J'') (R : Subalgebra Λ K) :
    IsPrincipalAt J R ↔ IsPrincipalAt J'' (restrictSubalgebra R) := by
  unfold IsPrincipalAt
  rw [hJ R]; exact Iff.rfl

theorem isSncAt_iff {π : IdealSheaf Λ K} {π'' : IdealSheaf Λ'' K} (hπ : IsIdealSheafRestrictScalars π π'') (R : Subalgebra Λ K) :
    IsSncAt π R ↔ IsSncAt π'' (restrictSubalgebra R) := by
  unfold IsSncAt
  rw [hπ R]
  exact ⟨fun ⟨C, hC⟩ => ⟨SpaceRestrictScalars.logCoordinatesRestrictScalars C, hC⟩, fun ⟨C, hC⟩ => ⟨SpaceRestrictScalars.logCoordinatesOfRestrictScalars C, hC⟩⟩

theorem isSncWithDivisors_iff {π : IdealSheaf Λ K} {π'' : IdealSheaf Λ'' K} (hπ : IsIdealSheafRestrictScalars π π'') {m : ℕ} (D : Fin m → Set (Subalgebra Λ K))
    (R : Subalgebra Λ K) : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors π D R ↔ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors π'' (divisorsRestrictScalars D) (restrictSubalgebra R) := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors
  refine and_congr (isSncAt_iff (hπ.boundaryIdealWithDivisors D) R) (forall_congr' fun i => ?_)
  constructor
  · rintro h _ ⟨⟨O, hO, rfl⟩, hRO⟩ _ ⟨⟨O', hO', rfl⟩, hRO'⟩
    rw [h ⟨hO, hRO⟩ ⟨hO', hRO'⟩]
  · rintro h O ⟨hO, hRO⟩ O' ⟨hO', hRO'⟩
    exact restrictSubalgebra_injective (Λ'' := Λ'') (h ⟨⟨O, hO, rfl⟩, hRO⟩ ⟨⟨O', hO', rfl⟩, hRO'⟩)

theorem isSncWithDivisorsPrincipal_iff {π : IdealSheaf Λ K} {π'' : IdealSheaf Λ'' K} (hπ : IsIdealSheafRestrictScalars π π'') {m : ℕ} (D : Fin m → Set (Subalgebra Λ K))
    (R : Subalgebra Λ K) : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisorsPrincipal π D R ↔ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisorsPrincipal π'' (divisorsRestrictScalars D) (restrictSubalgebra R) :=
  and_congr (isSncWithDivisors_iff hπ D R) (isPrincipalAt_iff hπ R)

theorem boundaryMonoid_restrictSubalgebra {π : IdealSheaf Λ K} {π'' : IdealSheaf Λ'' K} (hπ : IsIdealSheafRestrictScalars π π'') (R : Subalgebra Λ K) :
    boundaryMonoid π'' (restrictSubalgebra R) = boundaryMonoid π R := by
  unfold boundaryMonoid
  rw [hπ R]; rfl

theorem isMonomialIdealAt_iff {π J : IdealSheaf Λ K} {π'' J'' : IdealSheaf Λ'' K} (hπ : IsIdealSheafRestrictScalars π π'') (hJ : IsIdealSheafRestrictScalars J J'') (R : Subalgebra Λ K) :
    IsMonomialIdealAt π J R ↔ IsMonomialIdealAt π'' J'' (restrictSubalgebra R) := by
  unfold IsMonomialIdealAt
  rw [hJ R, boundaryMonoid_restrictSubalgebra hπ R]; exact Iff.rfl

theorem isMonomialAt_iff {π J : IdealSheaf Λ K} {π'' J'' : IdealSheaf Λ'' K} (hπ : IsIdealSheafRestrictScalars π π'') (hJ : IsIdealSheafRestrictScalars J J'') {m : ℕ}
    (D : Fin m → Set (Subalgebra Λ K)) (R : Subalgebra Λ K) :
    Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsMonomialAt π D J R ↔ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsMonomialAt π'' (divisorsRestrictScalars D) J'' (restrictSubalgebra R) :=
  isMonomialIdealAt_iff (hπ.boundaryIdealWithDivisors D) hJ R

theorem idealIntegralClosure_restrictSubalgebra (R : Subalgebra Λ K) (I : Set K) : idealIntegralClosure (restrictSubalgebra (Λ'' := Λ'') R) I = idealIntegralClosure R I := rfl

theorem isCosupportedIn_iff {J π : IdealSheaf Λ K} {J'' π'' : IdealSheaf Λ'' K} (hJ : IsIdealSheafRestrictScalars J J'') (hπ : IsIdealSheafRestrictScalars π π'') (W : PointSpace Λ K) :
    IsCosupportedIn W J π ↔ IsCosupportedIn (spaceRestrictScalars (Λ'' := Λ'') W) J'' π'' := by
  constructor
  · rintro h _ ⟨R, hR, rfl⟩
    rw [hJ R, hπ R]; exact h R hR
  · intro h R hR
    have := h (restrictSubalgebra R) ⟨R, hR, rfl⟩
    rwa [hJ R, hπ R] at this

end

section
variable {Λ Λ'' K : Type u} [CommRing Λ] [CommRing Λ''] [Field K] [Algebra Λ K] [Algebra Λ'' Λ] [Algebra Λ'' K]
  [IsScalarTower Λ'' Λ K]

theorem isOpenSubspace_iff (h : IsFiniteLocalBaseChange Λ Λ'' K) (V W : PointSpace Λ K) :
    IsOpenSubspace V W ↔ IsOpenSubspace (spaceRestrictScalars (Λ'' := Λ'') V) (spaceRestrictScalars W) := by
  obtain ⟨-, -, h3, h4, h5⟩ := chartsRestrictScalars Λ Λ'' K h
  exact SpaceRestrictScalars.isOpenSubspace_iff_spaceRestrictScalars h3 h4 h5 V W

theorem exists_isOpenSubspace_of_isOpenSubspace (h : IsFiniteLocalBaseChange Λ Λ'' K) {V'' : PointSpace Λ'' K} {W : PointSpace Λ K}
    (hV : IsOpenSubspace V'' (spaceRestrictScalars (Λ'' := Λ'') W)) : ∃ V : PointSpace Λ K, V'' = spaceRestrictScalars V ∧ IsOpenSubspace V W := by
  have hV'' : V'' = spaceRestrictScalars (Λ'' := Λ'') ((restrictSubalgebra (Λ'' := Λ'') : Subalgebra Λ K → Subalgebra Λ'' K) ⁻¹' V'') := by
    refine (Set.image_preimage_eq_of_subset fun R'' hR'' => ?_).symm
    obtain ⟨R, -, rfl⟩ := hV.1 hR''
    exact ⟨R, rfl⟩
  exact ⟨_, hV'', (isOpenSubspace_iff h _ W).2 (hV'' ▸ hV)⟩

theorem isCoherentIdeal_iff (h : IsFiniteLocalBaseChange Λ Λ'' K) {J : IdealSheaf Λ K} {J'' : IdealSheaf Λ'' K} (hJ : IsIdealSheafRestrictScalars J J'') (W : PointSpace Λ K) :
    IsCoherentIdeal W J ↔ IsCoherentIdeal (spaceRestrictScalars (Λ'' := Λ'') W) J'' := by
  obtain ⟨-, -, h3, h4, h5⟩ := chartsRestrictScalars Λ Λ'' K h
  constructor
  · intro hI A'' hA hAW
    obtain ⟨A, rfl⟩ := h5 A'' hA
    rw [h4] at hAW
    obtain ⟨S, hSf, hSA, hS0, hS⟩ := hI A ((h3 A).2 hA) ((Set.image_subset_image_iff restrictSubalgebra_injective).1 hAW)
    refine ⟨S, hSf, hSA, hS0, ?_⟩
    rw [h4]
    rintro _ ⟨R, hR, rfl⟩
    rw [hJ R]
    exact hS R hR
  · intro hI A hA hAW
    obtain ⟨S, hSf, hSA, hS0, hS⟩ := hI (restrictSubalgebra A) ((h3 A).1 hA) (by rw [h4]; exact Set.image_mono hAW)
    refine ⟨S, hSf, hSA, hS0, fun R hR => ?_⟩
    have := hS (restrictSubalgebra R) (by rw [h4]; exact ⟨R, hR, rfl⟩)
    rwa [hJ R] at this

theorem spaceRestrictScalars_normalizedBlowup {J : IdealSheaf Λ K} {J'' : IdealSheaf Λ'' K} (hJ : IsIdealSheafRestrictScalars J J'') (W : PointSpace Λ K) :
    spaceRestrictScalars (Λ'' := Λ'') (normalizedBlowup W J) = normalizedBlowup (spaceRestrictScalars W) J'' := by
  have h4 : ∀ A : Subalgebra Λ K, spec (restrictSubalgebra (Λ'' := Λ'') A) = restrictSubalgebra '' spec A := ChartRestrictScalars.spec_restrictSubalgebra
  ext R''
  constructor
  · rintro ⟨R', ⟨R, hR, j, hj, hj0, A, rfl, hRA, hd⟩, rfl⟩
    refine ⟨restrictSubalgebra R, ⟨R, hR, rfl⟩, j, by rw [hJ R]; exact hj, hj0, _, rfl, ?_, hd⟩
    rw [hJ R, SpaceRestrictScalars.normalization_adjoin_restrictSubalgebra, h4]
    exact ⟨R', hRA, rfl⟩
  · rintro ⟨_, ⟨R, hR, rfl⟩, j, hj, hj0, A, rfl, hRA, hd⟩
    rw [hJ R] at hj hRA
    rw [SpaceRestrictScalars.normalization_adjoin_restrictSubalgebra, h4] at hRA
    obtain ⟨R', hR', rfl⟩ := hRA
    exact ⟨R', ⟨R, hR, j, hj, hj0, _, rfl, hR', hd⟩, rfl⟩

theorem exists_isLogBlowup_of_isLogBlowup_spaceRestrictScalars (h : IsFiniteLocalBaseChange Λ Λ'' K) {π : IdealSheaf Λ K} {π'' : IdealSheaf Λ'' K} (hπ : IsIdealSheafRestrictScalars π π'') {m : ℕ}
    (D : Fin m → Set (Subalgebra Λ K)) (V : PointSpace Λ K) {V₁'' : PointSpace Λ'' K}
    (hV : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsLogBlowup π'' (divisorsRestrictScalars D) (spaceRestrictScalars (Λ'' := Λ'') V) V₁'') :
    ∃ V₁ : PointSpace Λ K, V₁'' = spaceRestrictScalars V₁ ∧ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsLogBlowup π D V V₁ := by
  obtain ⟨J'', hI, hM, hC, rfl⟩ := hV
  have hJ := isIdealSheafRestrictScalars_idealSheafDescent (Λ := Λ) J''
  exact ⟨normalizedBlowup V (idealSheafDescent J''), (spaceRestrictScalars_normalizedBlowup hJ V).symm, idealSheafDescent J'', (isCoherentIdeal_iff h hJ V).2 hI,
    fun R hR => (isMonomialAt_iff hπ hJ D R).2 (hM _ ⟨R, hR, rfl⟩), (isCosupportedIn_iff hJ hπ V).2 hC, rfl⟩

theorem isLogBlowup_iff (h : IsFiniteLocalBaseChange Λ Λ'' K) {π : IdealSheaf Λ K} {π'' : IdealSheaf Λ'' K} (hπ : IsIdealSheafRestrictScalars π π'') {m : ℕ}
    (D : Fin m → Set (Subalgebra Λ K)) (V V₁ : PointSpace Λ K) :
    Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsLogBlowup π D V V₁ ↔
      Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsLogBlowup π'' (divisorsRestrictScalars D) (spaceRestrictScalars (Λ'' := Λ'') V) (spaceRestrictScalars V₁) := by
  constructor
  · rintro ⟨J, hI, hM, hC, rfl⟩
    have hJ := isIdealSheafRestrictScalars_idealSheafBaseChange (Λ'' := Λ'') J
    refine ⟨idealSheafBaseChange J, (isCoherentIdeal_iff h hJ V).1 hI, ?_, (isCosupportedIn_iff hJ hπ V).1 hC, spaceRestrictScalars_normalizedBlowup hJ V⟩
    rintro _ ⟨R, hR, rfl⟩
    exact (isMonomialAt_iff hπ hJ D R).1 (hM R hR)
  · intro hV
    obtain ⟨V₂, h12, hV₂⟩ := exists_isLogBlowup_of_isLogBlowup_spaceRestrictScalars h hπ D V hV
    rwa [spaceRestrictScalars_injective h12]

end

section
variable {Λ Λ'' K : Type u} [CommRing Λ] [CommRing Λ''] [Field K] [Algebra Λ K] [Algebra Λ'' Λ] [Algebra Λ'' K]
  [IsScalarTower Λ'' Λ K]

def IsFrameRestrictScalars {j j'' : ℕ} (F : EquivariantBoundaryVariety Λ K j) (F'' : EquivariantBoundaryVariety Λ'' K j'') : Prop := F''.X = spaceRestrictScalars F.X ∧ IsIdealSheafRestrictScalars F.π F''.π

theorem isFrameRestrictScalars_of_eq {j j'' : ℕ} {F : EquivariantBoundaryVariety Λ K j} {F'' : EquivariantBoundaryVariety Λ'' K j''} (hX : F''.X = spaceRestrictScalars F.X)
    (hπ : F''.π = idealSheafBaseChange F.π) : IsFrameRestrictScalars F F'' := ⟨hX, hπ ▸ isIdealSheafRestrictScalars_idealSheafBaseChange F.π⟩

theorem IsFrameRestrictScalars.pullback_boundaryIdeal {j j'' : ℕ} {F : EquivariantBoundaryVariety Λ K j} {F'' : EquivariantBoundaryVariety Λ'' K j''} (hF : IsFrameRestrictScalars F F'') :
    IsIdealSheafRestrictScalars (pullback F.X F.π) (pullback F''.X F''.π) := by
  rw [hF.1]; exact hF.2.pullback F.X

theorem IsFrameRestrictScalars.pullback {j j'' : ℕ} {F : EquivariantBoundaryVariety Λ K j} {F'' : EquivariantBoundaryVariety Λ'' K j''} (hF : IsFrameRestrictScalars F F'') {J : IdealSheaf Λ K}
    {J'' : IdealSheaf Λ'' K} (hJ : IsIdealSheafRestrictScalars J J'') : IsIdealSheafRestrictScalars (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X J) (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F''.X J'') := by
  rw [hF.1]; exact hJ.pullback F.X

theorem isDivisorData_iff {j j'' : ℕ} {F : EquivariantBoundaryVariety Λ K j} {F'' : EquivariantBoundaryVariety Λ'' K j''} (hF : IsFrameRestrictScalars F F'') {m : ℕ}
    (D : Fin m → Set (Subalgebra Λ K)) : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDivisorData F D ↔ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDivisorData F'' (divisorsRestrictScalars D) := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDivisorData
  rw [hF.1]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ⟨(h1 i).1.image _, ?_⟩, ?_⟩
    · rintro _ ⟨O, hO, rfl⟩
      obtain ⟨a, b, c⟩ := (h1 i).2 O hO
      exact ⟨⟨O, a, rfl⟩, b, by rw [hF.2 O]; exact c⟩
    · rintro _ ⟨R, hR, rfl⟩ h1R
      rw [hF.2 R] at h1R
      exact (isSncWithDivisors_iff hF.2 D R).1 (h2 R hR h1R)
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ⟨(h1 i).1.of_finite_image (restrictSubalgebra_injective.injOn), fun O hO => ?_⟩, fun R hR h1R => ?_⟩
    · obtain ⟨a, b, c⟩ := (h1 i).2 (restrictSubalgebra O) ⟨O, hO, rfl⟩
      rw [hF.2 O] at c
      exact ⟨restrictSubalgebra_mem_spaceRestrictScalars_iff.1 a, b, c⟩
    · exact (isSncWithDivisors_iff hF.2 D R).2 (h2 (restrictSubalgebra R) ⟨R, hR, rfl⟩ (by rw [hF.2 R]; exact h1R))

theorem idealsCosupportedInBoundary_iff (h : IsFiniteLocalBaseChange Λ Λ'' K) {j j'' : ℕ} {F : EquivariantBoundaryVariety Λ K j} {F'' : EquivariantBoundaryVariety Λ'' K j''} (hF : IsFrameRestrictScalars F F'') {l : ℕ}
    {I : Fin l → IdealSheaf Λ K} {I'' : Fin l → IdealSheaf Λ'' K} (hI : ∀ i, IsIdealSheafRestrictScalars (I i) (I'' i)) :
    IdealsCosupportedInBoundary F I ↔ IdealsCosupportedInBoundary F'' I'' := by
  unfold IdealsCosupportedInBoundary
  rw [hF.1]
  exact forall_congr' fun i => and_congr (isCoherentIdeal_iff h (hI i) F.X) (isCosupportedIn_iff (hI i) hF.2 F.X)

theorem mem_piece_zero {k : Type u} [CommRing k] [Algebra k K] (G : TorusGrading k K 0) (x : K) : x ∈ G.pc 0 := by
  obtain ⟨a, ha, b, hb, -, rfl⟩ := G.frac x
  rw [FrameRestrictScalars.iSup_fin_zero_eq] at ha hb
  have := G.mul 0 (-0) a b⁻¹ ha (G.inv 0 b hb)
  simpa [div_eq_mul_inv] using this

theorem isAdmissibleIdeal_iff_isCoherentIdeal_isCosupportedIn {k : Type u} [CommRing k] [Algebra k K] (F : EquivariantBoundaryVariety k K 0) (W : PointSpace k K) (J : IdealSheaf k K) :
    F.IsAdmissibleIdeal W J ↔ IsCoherentIdeal W J ∧ IsCosupportedIn W J (ToricExtension.pullback F.X F.π) := by
  constructor
  · rintro ⟨a, -, c⟩; exact ⟨a, c⟩
  · rintro ⟨a, c⟩
    refine ⟨a, fun A hA _ hAW => ?_, c⟩
    obtain ⟨S, -, hSA, -, hS⟩ := a A hA hAW
    exact ⟨S, hSA, fun f _ => ⟨0, mem_piece_zero F.G f⟩, hS⟩

theorem isAdmissibleIdeal_iff (h : IsFiniteLocalBaseChange Λ Λ'' K) {F : EquivariantBoundaryVariety Λ K 0} {F'' : EquivariantBoundaryVariety Λ'' K 0} (hF : IsFrameRestrictScalars F F'') {J : IdealSheaf Λ K}
    {J'' : IdealSheaf Λ'' K} (hJ : IsIdealSheafRestrictScalars J J'') (W : PointSpace Λ K) : F.IsAdmissibleIdeal W J ↔ F''.IsAdmissibleIdeal (spaceRestrictScalars W) J'' := by
  rw [isAdmissibleIdeal_iff_isCoherentIdeal_isCosupportedIn, isAdmissibleIdeal_iff_isCoherentIdeal_isCosupportedIn]
  exact and_congr (isCoherentIdeal_iff h hJ W) (isCosupportedIn_iff hJ hF.pullback_boundaryIdeal W)

theorem exists_isBlowupModel_of_isBlowupModel (h : IsFiniteLocalBaseChange Λ Λ'' K) {F : EquivariantBoundaryVariety Λ K 0} {F'' : EquivariantBoundaryVariety Λ'' K 0} (hF : IsFrameRestrictScalars F F'') {W'' : PointSpace Λ'' K}
    (hW : F''.IsBlowupModel W'') : ∃ W : PointSpace Λ K, W'' = spaceRestrictScalars W ∧ F.IsBlowupModel W := by
  obtain ⟨J'', hQ, rfl⟩ := hW
  have hJ := isIdealSheafRestrictScalars_idealSheafDescent (Λ := Λ) J''
  rw [hF.1] at hQ ⊢
  exact ⟨normalizedBlowup F.X (idealSheafDescent J''), (spaceRestrictScalars_normalizedBlowup hJ F.X).symm, idealSheafDescent J'', (isAdmissibleIdeal_iff h hF hJ F.X).2 hQ, rfl⟩

theorem isBlowupModel_iff (h : IsFiniteLocalBaseChange Λ Λ'' K) {F : EquivariantBoundaryVariety Λ K 0} {F'' : EquivariantBoundaryVariety Λ'' K 0} (hF : IsFrameRestrictScalars F F'') (W : PointSpace Λ K) :
    F.IsBlowupModel W ↔ F''.IsBlowupModel (spaceRestrictScalars W) := by
  constructor
  · rintro ⟨J, hQ, rfl⟩
    have hJ := isIdealSheafRestrictScalars_idealSheafBaseChange (Λ'' := Λ'') J
    refine ⟨idealSheafBaseChange J, ?_, ?_⟩
    · rw [hF.1]; exact (isAdmissibleIdeal_iff h hF hJ F.X).1 hQ
    · rw [hF.1]; exact spaceRestrictScalars_normalizedBlowup hJ F.X
  · intro hW
    obtain ⟨W₂, h12, hW₂⟩ := exists_isBlowupModel_of_isBlowupModel h hF hW
    rwa [spaceRestrictScalars_injective h12]

end

section
variable {Λ Λ'' K : Type u} [CommRing Λ] [CommRing Λ''] [Field K] [Algebra Λ K] [Algebra Λ'' Λ] [Algebra Λ'' K]
  [IsScalarTower Λ'' Λ K]

theorem isAdmissibleIdeal_space_iff (h : IsFiniteLocalBaseChange Λ Λ'' K) {F : EquivariantBoundaryVariety Λ K 0} {F'' : EquivariantBoundaryVariety Λ'' K 0} (hF : IsFrameRestrictScalars F F'') {J : IdealSheaf Λ K}
    {J'' : IdealSheaf Λ'' K} (hJ : IsIdealSheafRestrictScalars J J'') : F.IsAdmissibleIdeal F.X J ↔ F''.IsAdmissibleIdeal F''.X J'' := by
  rw [hF.1]; exact isAdmissibleIdeal_iff h hF hJ F.X

theorem spaceRestrictScalars_normalizedBlowup_space {j j'' : ℕ} {F : EquivariantBoundaryVariety Λ K j} {F'' : EquivariantBoundaryVariety Λ'' K j''} (hF : IsFrameRestrictScalars F F'') {J : IdealSheaf Λ K}
    {J'' : IdealSheaf Λ'' K} (hJ : IsIdealSheafRestrictScalars J J'') : spaceRestrictScalars (Λ'' := Λ'') (normalizedBlowup F.X J) = normalizedBlowup F''.X J'' := by
  rw [hF.1]; exact spaceRestrictScalars_normalizedBlowup hJ F.X

theorem isLogResolutionIdealPrincipalBoundary_iff (h : IsFiniteLocalBaseChange Λ Λ'' K) {F : EquivariantBoundaryVariety Λ K 0} {F'' : EquivariantBoundaryVariety Λ'' K 0} (hF : IsFrameRestrictScalars F F'') {m : ℕ}
    (D : Fin m → Set (Subalgebra Λ K)) {l : ℕ} {I : Fin l → IdealSheaf Λ K} {I'' : Fin l → IdealSheaf Λ'' K}
    (hI : ∀ i, IsIdealSheafRestrictScalars (I i) (I'' i)) {J : IdealSheaf Λ K} {J'' : IdealSheaf Λ'' K} (hJ : IsIdealSheafRestrictScalars J J'') :
    IsLogResolutionIdealPrincipalBoundary F D I J ↔ IsLogResolutionIdealPrincipalBoundary F'' (divisorsRestrictScalars D) I'' J'' := by
  have key : ∀ R : Subalgebra Λ K,
      ((((1 : K) ∉ pullback F.X F.π R → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors (pullback F.X F.π) D R) ∧
        IsPrincipalAt (pullback F.X F.π) R ∧ ∀ i, IsPrincipalAt (pullback F.X (I i)) R) ↔
      (((1 : K) ∉ pullback F''.X F''.π (restrictSubalgebra R) → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors (pullback F''.X F''.π) (divisorsRestrictScalars D) (restrictSubalgebra R)) ∧
        IsPrincipalAt (pullback F''.X F''.π) (restrictSubalgebra R) ∧ ∀ i, IsPrincipalAt (pullback F''.X (I'' i)) (restrictSubalgebra R))) := fun R => by
    rw [hF.pullback_boundaryIdeal R]
    exact and_congr (imp_congr Iff.rfl (isSncWithDivisors_iff hF.pullback_boundaryIdeal D R))
      (and_congr (isPrincipalAt_iff hF.pullback_boundaryIdeal R) (forall_congr' fun i => isPrincipalAt_iff (hF.pullback (hI i)) R))
  unfold IsLogResolutionIdealPrincipalBoundary
  rw [← spaceRestrictScalars_normalizedBlowup_space hF hJ]
  refine and_congr (isAdmissibleIdeal_space_iff h hF hJ) ⟨fun H => ?_, fun H R hR => (key R).2 (H _ ⟨R, hR, rfl⟩)⟩
  rintro _ ⟨R, hR, rfl⟩
  exact (key R).1 (H R hR)

theorem exists_submodule_eq_boundaryIdeal {k : Type u} [CommRing k] [Algebra k K] {j : ℕ} (F : EquivariantBoundaryVariety k K j) {R : Subalgebra k K}
    (hR : R ∈ F.X) : ∃ N : Submodule R K, F.π R = (N : Set K) := by
  obtain ⟨⟨s, -, -, hsc, hX⟩, -⟩ := F.var
  have hR' : R ∈ ⋃ A ∈ s, spec A := hX ▸ hR
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨A, hA, hRA⟩ := hR'
  have hsub : spec A ⊆ F.X := by
    rw [hX]; exact Set.subset_biUnion_of_mem (u := fun A => spec A) hA
  obtain ⟨S, -, -, -, hS⟩ := F.idl A (hsc A hA) hsub
  exact ⟨Submodule.span R S, hS R hRA⟩

theorem boundaryContainsParameters_of_isFrameRestrictScalars {j j'' : ℕ} {F : EquivariantBoundaryVariety Λ K j} {F'' : EquivariantBoundaryVariety Λ'' K j''} (hF : IsFrameRestrictScalars F F'') {m m'' : ℕ} (t : Fin m → Λ)
    (t'' : Fin m'' → Λ'') (ht : ∀ i, algebraMap Λ'' Λ (t'' i) ∈ Ideal.span (insert ((F.p : ℕ) : Λ) (Set.range t)))
    (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F t) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F'' t'' := by
  intro R'' hR'' i
  rw [hF.1] at hR''
  obtain ⟨R, hR, rfl⟩ := hR''
  rw [hF.2 R, IsScalarTower.algebraMap_apply Λ'' Λ K]
  obtain ⟨N, hN⟩ := exists_submodule_eq_boundaryIdeal F hR
  rw [hN]
  have key : ∀ c ∈ Ideal.span (insert ((F.p : ℕ) : Λ) (Set.range t)), algebraMap Λ K c ∈ N := by
    intro c hc
    induction hc using Submodule.span_induction with
    | mem c hc =>
      have : algebraMap Λ K c ∈ F.π R := by
        rcases hc with rfl | ⟨i, rfl⟩
        · rw [map_natCast]; exact F.pπ R hR
        · exact h R hR i
      rw [hN] at this; exact this
    | zero => rw [map_zero]; exact N.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact N.add_mem hx hy
    | smul a x _ hx =>
      have : algebraMap Λ K (a • x) = (⟨algebraMap Λ K a, R.algebraMap_mem a⟩ : R) • algebraMap Λ K x := by
        rw [smul_eq_mul, map_mul]; rfl
      rw [this]; exact N.smul_mem _ hx
  exact key _ (ht i)

end

section
open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic

theorem isAdmissibleFrame_baseChange (p : CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (PowerSeriesBaseRing.{u} p))] {K : Type u} [Field K] [Algebra (PowerSeriesBaseRing.{u} p) K]
    (d : FiniteBaseChangeDatum p K) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (PowerSeriesBaseRing.{u} d.b))] (F : EquivariantBoundaryVariety (PowerSeriesBaseRing.{u} p) K 0) (hF : IsAdmissibleFrame p true F) :
    letI := d.baseAlgebra
    letI := d.fieldAlgebra
    haveI := d.isScalarTower
    ∃ F'' : EquivariantBoundaryVariety (PowerSeriesBaseRing.{u} d.b) K 0, F''.X = spaceRestrictScalars F.X ∧ F''.π = idealSheafBaseChange F.π ∧ IsAdmissibleFrame d.b true F'' := by
  letI := d.baseAlgebra
  letI := d.fieldAlgebra
  haveI := d.isScalarTower
  have h := d.isFiniteLocalBaseChange
  obtain ⟨F'', hX, hπ, hp⟩ := framesRestrictScalars_of_charts_of_spaceNotions chartsRestrictScalars (spaceNotionsRestrictScalars_of_chartsRestrictScalars chartsRestrictScalars) _ _ K h F
  refine ⟨F'', hX, hπ, ?_, ?_, fun _ => ?_, fun hh => by simp at hh⟩
  · rw [hp, hF.1, d.hp]
  · rw [hX]
    exact quasiProjectiveRestrictScalars_of_chartsRestrictScalars chartsRestrictScalars (spaceNotionsRestrictScalars_of_chartsRestrictScalars chartsRestrictScalars) _ _ K h F.X F.var hF.2.1
  · refine boundaryContainsParameters_of_isFrameRestrictScalars (isFrameRestrictScalars_of_eq hX hπ) p.parameters d.b.parameters (fun i => ?_) (hF.2.2.1 rfl)
    rw [hF.1, ← PowerSeriesBaseRing.maximalIdeal_eq_span_residueChar_parameters p]
    exact d.ht i

theorem monomialOfPrincipalOnLogBlowupBaseChange : MonomialOfPrincipalOnLogBlowupBaseChange.{u} := by
  intro hK p _ K _ _ F m D hOK hp hD W V hW hV hS J hJ hC hicl V₁ hV₁ hP R hR
  obtain ⟨d⟩ := nonempty_finiteBaseChangeDatum_of_natCast_ne_zero p K hp
  letI := d.baseAlgebra
  letI := d.fieldAlgebra
  haveI := d.isScalarTower
  haveI := d.faithfulSMul
  haveI : Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (PowerSeriesBaseRing.{u} d.b)) := ⟨Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.toricAdicChart_properties _⟩
  have h := d.isFiniteLocalBaseChange
  obtain ⟨F'', hX, hπ, hOK''⟩ := isAdmissibleFrame_baseChange p d F hOK
  have hF : IsFrameRestrictScalars F F'' := isFrameRestrictScalars_of_eq hX hπ
  have hJ'' := isIdealSheafRestrictScalars_idealSheafBaseChange (Λ'' := PowerSeriesBaseRing.{u} d.b) J
  refine (isMonomialAt_iff hF.pullback_boundaryIdeal hJ'' D R).2 (hK d.b K F'' (divisorsRestrictScalars D) hOK'' ((isDivisorData_iff hF D).1 hD) (spaceRestrictScalars W) (spaceRestrictScalars V)
    ((isBlowupModel_iff h hF W).1 hW) ((isOpenSubspace_iff h V W).1 hV) ?_ (idealSheafBaseChange J) ((isCoherentIdeal_iff h hJ'' V).1 hJ)
    ((isCosupportedIn_iff hJ'' hF.pullback_boundaryIdeal V).1 hC) ?_ (spaceRestrictScalars V₁) ((isLogBlowup_iff h hF.pullback_boundaryIdeal D V V₁).1 hV₁) ?_ (restrictSubalgebra R) ⟨R, hR, rfl⟩)
  · rintro _ ⟨R, hR, rfl⟩
    exact (isSncWithDivisorsPrincipal_iff hF.pullback_boundaryIdeal D R).1 (hS R hR)
  · rintro _ ⟨R, hR, rfl⟩
    rw [hJ'' R]; exact hicl R hR
  · rintro _ ⟨R₁, hR₁, rfl⟩
    exact (isPrincipalAt_iff (hJ''.pullback V) R₁).1 (hP R₁ hR₁)

end

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.FiniteBaseChange
