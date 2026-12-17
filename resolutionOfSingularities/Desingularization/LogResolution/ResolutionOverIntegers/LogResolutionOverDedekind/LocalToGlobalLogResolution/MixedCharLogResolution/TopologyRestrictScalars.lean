import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.LocalSeminormsRestrictScalars
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.LogBlowupRestrictScalars
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LogResolutionExistence
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.FiniteBaseChange

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

section
variable {Λ Λ'' K : Type u} [CommRing Λ] [CommRing Λ''] [Field K] [Algebra Λ K] [Algebra Λ'' Λ] [Algebra Λ'' K]
  [IsScalarTower Λ'' Λ K]

def localSeminormRestrictScalars (w : LocalSeminorm Λ K) : LocalSeminorm Λ'' K where
  R := restrictSubalgebra w.R
  v := w.v
  junk := fun x hx => w.junk x hx
  nonneg := w.nonneg
  one := w.one
  mul := fun x hx y hy => w.mul x hx y hy
  add := fun x hx y hy => w.add x hx y hy
  triv := fun c => by
    rw [IsScalarTower.algebraMap_apply Λ'' Λ K]
    exact w.triv _
  supp := fun x hx => w.supp x hx

theorem localSeminormRestrictScalars_point (w : LocalSeminorm Λ K) : (localSeminormRestrictScalars (Λ'' := Λ'') w).R = restrictSubalgebra w.R := rfl

theorem localSeminormRestrictScalars_toFun (w : LocalSeminorm Λ K) : (localSeminormRestrictScalars (Λ'' := Λ'') w).v = w.v := rfl

theorem exists_localSeminormRestrictScalars_eq_of_point_eq (h : IsFiniteLocalBaseChange Λ Λ'' K) (w'' : LocalSeminorm Λ'' K) (R : Subalgebra Λ K) (hR : w''.R = restrictSubalgebra R) :
    ∃ w : LocalSeminorm Λ K, localSeminormRestrictScalars w = w'' ∧ w.R = R := by
  have ht : ∀ c : Λ, w''.v (algebraMap Λ K c) ≤ 1 := fun c =>
    PointValuation.v_le_one_of_isIntegral w'' (by rw [hR]; exact R.algebraMap_mem c) (isIntegral_algebraMap h c)
  obtain ⟨R'', v, h1, h2, h3, h4, h5, h6, h7⟩ := w''
  simp only at hR ht
  subst hR
  exact ⟨⟨R, v, h1, h2, h3, h4, h5, ht, h7⟩, rfl, rfl⟩

theorem idealNorm_localSeminormRestrictScalars {J : IdealSheaf Λ K} {J'' : IdealSheaf Λ'' K} (hJ : IsIdealSheafRestrictScalars J J'') (W : PointSpace Λ K) (w : LocalSeminorm Λ K) :
    idealNorm W J w = idealNorm (spaceRestrictScalars W) J'' (localSeminormRestrictScalars w) := by
  unfold idealNorm
  congr 1
  ext t
  constructor
  · rintro ⟨R, hR, hc, f, hf, rfl⟩
    exact ⟨restrictSubalgebra R, ⟨R, hR, rfl⟩, hc, f, by rw [hJ R]; exact hf, rfl⟩
  · rintro ⟨_, ⟨R, hR, rfl⟩, hc, f, hf, rfl⟩
    rw [hJ R] at hf
    exact ⟨R, hR, hc, f, hf, rfl⟩

end

section
variable {Λ Λ'' K : Type u} [CommRing Λ] [CommRing Λ''] [Field K] [Algebra Λ K] [Algebra Λ'' Λ] [Algebra Λ'' K]
  [IsScalarTower Λ'' Λ K] {j j'' : ℕ} {F : EquivariantBoundaryVariety Λ K j} {F'' : EquivariantBoundaryVariety Λ'' K j''}

theorem mem_tube_iff (hF : IsFrameRestrictScalars F F'') (A : PointSpace Λ K) (w : LocalSeminorm Λ K) :
    w ∈ F.tube A ↔ localSeminormRestrictScalars w ∈ F''.tube (spaceRestrictScalars A) := by
  show (w.R ∈ F.X ∧ (1 : K) ∈ F.π w.R ∧ ∃ R ∈ A, w.IsCentredAt R) ↔
    (restrictSubalgebra w.R ∈ F''.X ∧ (1 : K) ∈ F''.π (restrictSubalgebra w.R) ∧ ∃ R ∈ spaceRestrictScalars A, (localSeminormRestrictScalars w).IsCentredAt R)
  rw [hF.1, hF.2 w.R, restrictSubalgebra_mem_spaceRestrictScalars_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨R, hR, hc⟩
    exact ⟨restrictSubalgebra R, ⟨R, hR, rfl⟩, hc⟩
  · rintro ⟨_, ⟨R, hR, rfl⟩, hc⟩
    exact ⟨R, hR, hc⟩

theorem mem_normSphere_iff (hF : IsFrameRestrictScalars F F'') (w : LocalSeminorm Λ K) : w ∈ F.normSphere ↔ localSeminormRestrictScalars w ∈ F''.normSphere := by
  show (w ∈ F.tube F.X ∧ idealNorm F.X F.π w = Real.exp (-1)) ↔
    (localSeminormRestrictScalars w ∈ F''.tube F''.X ∧ idealNorm F''.X F''.π (localSeminormRestrictScalars w) = Real.exp (-1))
  rw [mem_tube_iff hF F.X w, idealNorm_localSeminormRestrictScalars hF.2 F.X w, ← hF.1]

theorem exists_localSeminormRestrictScalars_eq_of_mem_normSphere (h : IsFiniteLocalBaseChange Λ Λ'' K) (hF : IsFrameRestrictScalars F F'') (w'' : LocalSeminorm Λ'' K) (hw : w'' ∈ F''.normSphere) :
    ∃ w ∈ F.normSphere, localSeminormRestrictScalars w = w'' := by
  have h1 : w''.R ∈ F''.X := hw.1.1
  rw [hF.1] at h1
  obtain ⟨R, -, hR⟩ := h1
  obtain ⟨w, rfl, -⟩ := exists_localSeminormRestrictScalars_eq_of_point_eq h w'' R hR.symm
  exact ⟨w, (mem_normSphere_iff hF w).2 hw, rfl⟩

theorem mem_sublevelSet_iff (hF : IsFrameRestrictScalars F F'') {a b : IdealSheaf Λ K} {a'' b'' : IdealSheaf Λ'' K} (ha : IsIdealSheafRestrictScalars a a'') (hb : IsIdealSheafRestrictScalars b b'') (x : ℝ)
    (w : LocalSeminorm Λ K) : w ∈ sublevelSet F a b x ↔ localSeminormRestrictScalars w ∈ sublevelSet F'' a'' b'' x := by
  show (w ∈ F.normSphere ∧ idealNorm F.X a w ≤ x * idealNorm F.X b w) ↔
    (localSeminormRestrictScalars w ∈ F''.normSphere ∧ idealNorm F''.X a'' (localSeminormRestrictScalars w) ≤ x * idealNorm F''.X b'' (localSeminormRestrictScalars w))
  rw [mem_normSphere_iff hF w, idealNorm_localSeminormRestrictScalars ha F.X w, idealNorm_localSeminormRestrictScalars hb F.X w, ← hF.1]

theorem image_sublevelSet (h : IsFiniteLocalBaseChange Λ Λ'' K) (hF : IsFrameRestrictScalars F F'') {a b : IdealSheaf Λ K} {a'' b'' : IdealSheaf Λ'' K} (ha : IsIdealSheafRestrictScalars a a'')
    (hb : IsIdealSheafRestrictScalars b b'') (x : ℝ) : localSeminormRestrictScalars '' sublevelSet F a b x = sublevelSet F'' a'' b'' x := by
  ext w''
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (mem_sublevelSet_iff hF ha hb x w).1 hw
  · intro hw
    obtain ⟨w, -, rfl⟩ := exists_localSeminormRestrictScalars_eq_of_mem_normSphere h hF w'' hw.1
    exact ⟨w, (mem_sublevelSet_iff hF ha hb x w).2 hw, rfl⟩

theorem topology_eq_induced (h : IsFiniteLocalBaseChange Λ Λ'' K) (hF : IsFrameRestrictScalars F F'') : F.topology = TopologicalSpace.induced localSeminormRestrictScalars F''.topology := by
  unfold EquivariantBoundaryVariety.topology
  rw [induced_iInf]
  simp only [induced_compose]
  apply le_antisymm
  · refine le_iInf fun J => ?_
    obtain ⟨J, hJ1, hJ2⟩ := J
    rw [hF.1] at hJ1 hJ2
    have hJ := isIdealSheafRestrictScalars_idealSheafDescent (Λ := Λ) J
    refine iInf_le_of_le ⟨idealSheafDescent J, (isCoherentIdeal_iff h hJ F.X).2 hJ1, (isCosupportedIn_iff hJ hF.2 F.X).2 hJ2⟩ ?_
    have he : idealNorm F''.X J ∘ localSeminormRestrictScalars = idealNorm F.X (idealSheafDescent J) := by
      funext w
      rw [hF.1]
      exact (idealNorm_localSeminormRestrictScalars hJ F.X w).symm
    show TopologicalSpace.induced (idealNorm F.X (idealSheafDescent J)) _ ≤ TopologicalSpace.induced (idealNorm F''.X J ∘ localSeminormRestrictScalars) _
    rw [he]
  · refine le_iInf fun J => ?_
    obtain ⟨J, hJ1, hJ2⟩ := J
    have hJ := isIdealSheafRestrictScalars_idealSheafBaseChange (Λ'' := Λ'') J
    refine iInf_le_of_le ⟨idealSheafBaseChange J, by rw [hF.1]; exact (isCoherentIdeal_iff h hJ F.X).1 hJ1,
      by rw [hF.1]; exact (isCosupportedIn_iff hJ hF.2 F.X).1 hJ2⟩ ?_
    have he : idealNorm F''.X (idealSheafBaseChange J) ∘ localSeminormRestrictScalars = idealNorm F.X J := by
      funext w
      rw [hF.1]
      exact (idealNorm_localSeminormRestrictScalars hJ F.X w).symm
    show TopologicalSpace.induced (idealNorm F''.X (idealSheafBaseChange J) ∘ localSeminormRestrictScalars) _ ≤ TopologicalSpace.induced (idealNorm F.X J) _
    rw [he]

theorem isTubeNeighborhood_iff (h : IsFiniteLocalBaseChange Λ Λ'' K) (hF : IsFrameRestrictScalars F F'') (V : PointSpace Λ K) (C : Set (LocalSeminorm Λ K)) :
    IsTubeNeighborhood F V C ↔ IsTubeNeighborhood F'' (spaceRestrictScalars V) (localSeminormRestrictScalars '' C) := by
  constructor
  · rintro ⟨hC, O, hO, hCO, hOV⟩
    rw [topology_eq_induced h hF] at hO
    obtain ⟨O'', hO'', rfl⟩ := (isOpen_induced_iff (t := F''.topology)).1 hO
    refine ⟨?_, O'', hO'', ?_, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact (mem_normSphere_iff hF w).1 (hC hw)
    · rintro _ ⟨w, hw, rfl⟩
      exact hCO hw
    · rintro w'' ⟨hw1, hw2⟩
      obtain ⟨w, hw, rfl⟩ := exists_localSeminormRestrictScalars_eq_of_mem_normSphere h hF w'' hw2
      exact (mem_tube_iff hF V w).1 (hOV ⟨hw1, hw⟩)
  · rintro ⟨hC, O'', hO'', hCO, hOV⟩
    refine ⟨fun w hw => (mem_normSphere_iff hF w).2 (hC ⟨w, hw, rfl⟩), localSeminormRestrictScalars ⁻¹' O'', ?_, fun w hw => hCO ⟨w, hw, rfl⟩, ?_⟩
    · rw [topology_eq_induced h hF]
      exact (isOpen_induced_iff (t := F''.topology)).2 ⟨O'', hO'', rfl⟩
    · rintro w ⟨hw1, hw2⟩
      exact (mem_tube_iff hF V w).2 (hOV ⟨hw1, (mem_normSphere_iff hF w).1 hw2⟩)

end

section
variable {Λ Λ'' K : Type u} [CommRing Λ] [CommRing Λ''] [Field K] [Algebra Λ K] [Algebra Λ'' Λ] [Algebra Λ'' K]
  [IsScalarTower Λ'' Λ K] {F : EquivariantBoundaryVariety Λ K 0} {F'' : EquivariantBoundaryVariety Λ'' K 0}

theorem isSncStructureNear_iff_restrictScalars (h : IsFiniteLocalBaseChange Λ Λ'' K) (hF : IsFrameRestrictScalars F F'') {m : ℕ} (D : Fin m → Set (Subalgebra Λ K)) (C : Set (LocalSeminorm Λ K))
    (Ws Vs : PointSpace Λ K) :
    IsSncStructureNear F D C Ws Vs ↔ IsSncStructureNear F'' (divisorsRestrictScalars D) (localSeminormRestrictScalars '' C) (spaceRestrictScalars Ws) (spaceRestrictScalars Vs) := by
  unfold IsSncStructureNear
  refine and_congr (isBlowupModel_iff h hF Ws) (and_congr (isOpenSubspace_iff h Vs Ws) (and_congr ?_ (and_congr ?_
    (isTubeNeighborhood_iff h hF Vs C))))
  · constructor
    · rintro H _ ⟨R, hR, rfl⟩ h1
      rw [hF.pullback_boundaryIdeal R] at h1
      exact (isSncWithDivisors_iff hF.pullback_boundaryIdeal D R).1 (H R hR h1)
    · intro H R hR h1
      rw [← hF.pullback_boundaryIdeal R] at h1
      exact (isSncWithDivisors_iff hF.pullback_boundaryIdeal D R).2 (H (restrictSubalgebra R) ⟨R, hR, rfl⟩ h1)
  · constructor
    · rintro H _ ⟨R, hR, rfl⟩
      exact (isPrincipalAt_iff hF.pullback_boundaryIdeal R).1 (H R hR)
    · intro H R hR
      exact (isPrincipalAt_iff hF.pullback_boundaryIdeal R).2 (H (restrictSubalgebra R) ⟨R, hR, rfl⟩)

theorem extendsSncStructureNear_iff_restrictScalars (h : IsFiniteLocalBaseChange Λ Λ'' K) (hF : IsFrameRestrictScalars F F'') {m : ℕ} (D : Fin m → Set (Subalgebra Λ K)) (W Vs : PointSpace Λ K)
    (C : Set (LocalSeminorm Λ K)) :
    ExtendsSncStructureNear F D W Vs C ↔ ExtendsSncStructureNear F'' (divisorsRestrictScalars D) (spaceRestrictScalars W) (spaceRestrictScalars Vs) (localSeminormRestrictScalars '' C) := by
  constructor
  · rintro ⟨Vs', V₀, h1, h2, h3, h4⟩
    exact ⟨spaceRestrictScalars Vs', spaceRestrictScalars V₀, (isLogBlowup_iff h hF.pullback_boundaryIdeal D Vs Vs').1 h1, (isOpenSubspace_iff h V₀ Vs').1 h2,
      (isOpenSubspace_iff h V₀ W).1 h3, (isTubeNeighborhood_iff h hF V₀ C).1 h4⟩
  · rintro ⟨Vs'', V₀'', h1, h2, h3, h4⟩
    obtain ⟨Vs', rfl, h1'⟩ := exists_isLogBlowup_of_isLogBlowup_spaceRestrictScalars h hF.pullback_boundaryIdeal D Vs h1
    obtain ⟨V₀, rfl, h3'⟩ := exists_isOpenSubspace_of_isOpenSubspace h h3
    exact ⟨Vs', V₀, h1', (isOpenSubspace_iff h V₀ Vs').2 h2, h3', (isTubeNeighborhood_iff h hF V₀ C).2 h4⟩

theorem isSncStructureNear_sublevelSet_iff (h : IsFiniteLocalBaseChange Λ Λ'' K) (hF : IsFrameRestrictScalars F F'') {m : ℕ} (D : Fin m → Set (Subalgebra Λ K))
    {a b : IdealSheaf Λ K} {a'' b'' : IdealSheaf Λ'' K} (ha : IsIdealSheafRestrictScalars a a'') (hb : IsIdealSheafRestrictScalars b b'') (x : ℝ) (Ws Vs : PointSpace Λ K) :
    IsSncStructureNear F D (sublevelSet F a b x) Ws Vs ↔
      IsSncStructureNear F'' (divisorsRestrictScalars D) (sublevelSet F'' a'' b'' x) (spaceRestrictScalars Ws) (spaceRestrictScalars Vs) := by
  rw [isSncStructureNear_iff_restrictScalars h hF, image_sublevelSet h hF ha hb]

theorem extendsSncStructureNear_sublevelSet_iff (h : IsFiniteLocalBaseChange Λ Λ'' K) (hF : IsFrameRestrictScalars F F'') {m : ℕ} (D : Fin m → Set (Subalgebra Λ K))
    {a b J : IdealSheaf Λ K} {a'' b'' J'' : IdealSheaf Λ'' K} (ha : IsIdealSheafRestrictScalars a a'') (hb : IsIdealSheafRestrictScalars b b'') (hJ : IsIdealSheafRestrictScalars J J'') (x : ℝ) (Vs : PointSpace Λ K) :
    ExtendsSncStructureNear F D (normalizedBlowup F.X J) Vs (sublevelSet F a b x) ↔
      ExtendsSncStructureNear F'' (divisorsRestrictScalars D) (normalizedBlowup F''.X J'') (spaceRestrictScalars Vs) (sublevelSet F'' a'' b'' x) := by
  rw [extendsSncStructureNear_iff_restrictScalars h hF, image_sublevelSet h hF ha hb, hF.1, spaceRestrictScalars_normalizedBlowup hJ]

end

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.FiniteBaseChange
