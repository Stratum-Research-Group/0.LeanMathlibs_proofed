import Desingularization.FunctorialResolution.FormalTubes.TubeChartPoints.BasePoints
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

namespace Desingularization.FunctorialResolution.FormalTubes.TubeChartPoints

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution

noncomputable section

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

def zValues (R : Type u) [CommRing R] : S.FrameVariables → R :=
  Sum.elim (fun ij => if ij.1 = ij.2 then 1 else 0) (Sum.elim (fun _ => 1) (fun _ => 0))

theorem eval_determinant_zValues {R R' : Type u} [CommRing R] [CommRing R'] (β : R →+* R') :
    MvPolynomial.eval₂Hom β (zValues S R') (S.frameDeterminant R) = 1 := by
  rw [JetSetup.frameDeterminant, map_mul, RingHom.map_det, MvPolynomial.eval₂Hom_X']
  convert (one_mul (1 : R')) using 2
  · convert (Matrix.det_one : (1 : Matrix (Fin S.jetData.rank) (Fin S.jetData.rank) R').det = 1) using 2
    ext i j
    simp [zValues, Matrix.one_apply]
  · simp [zValues]

def localizedEval {R R' : Type u} [CommRing R] [CommRing R'] (β : R →+* R') : Localization.Away (S.frameDeterminant R) →+* R' :=
  IsLocalization.Away.lift (S.frameDeterminant R) (g := MvPolynomial.eval₂Hom β (zValues S R'))
    (by rw [eval_determinant_zValues]; exact isUnit_one)

theorem localizedEval_algebraMap {R R' : Type u} [CommRing R] [CommRing R'] (β : R →+* R') (p : MvPolynomial S.FrameVariables R) :
    localizedEval S β (algebraMap (MvPolynomial S.FrameVariables R) (Localization.Away (S.frameDeterminant R)) p) = MvPolynomial.eval₂Hom β (zValues S R') p := by
  unfold localizedEval
  exact IsLocalization.lift_eq _ _

theorem localizedEval_C {R R' : Type u} [CommRing R] [CommRing R'] (β : R →+* R') (b : R) :
    localizedEval S β (algebraMap (MvPolynomial S.FrameVariables R) (Localization.Away (S.frameDeterminant R)) (MvPolynomial.C b)) = β b := by
  rw [localizedEval_algebraMap, MvPolynomial.eval₂Hom_C]

theorem localizedEval_X {R R' : Type u} [CommRing R] [CommRing R'] (β : R →+* R') (z : S.FrameVariables) :
    localizedEval S β (algebraMap (MvPolynomial S.FrameVariables R) (Localization.Away (S.frameDeterminant R)) (MvPolynomial.X z)) = zValues S R' z := by
  rw [localizedEval_algebraMap, MvPolynomial.eval₂Hom_X']

section

variable {E0 B₁ A₁ : Type u} [CommRing E0] [Algebra k E0] [CommRing B₁] [Algebra E0 B₁] [CommRing A₁]
  {κ : Type u} [Field κ] [Algebra k κ]

def pointOfRingHom (β : B₁ →+* A₁) (η : A₁ →+* HahnRing κ)
    (hη : ∀ c : k, η (β (algebraMap E0 B₁ (algebraMap k E0 c))) = algebraMap k (HahnRing κ) c) :
    letI : Algebra k B₁ := ((algebraMap E0 B₁).comp (algebraMap k E0)).toAlgebra
    letI : Algebra k (Localization.Away (S.frameDeterminant B₁)) :=
      ((algebraMap (MvPolynomial S.FrameVariables B₁) (Localization.Away (S.frameDeterminant B₁))).comp
        (MvPolynomial.C.comp (algebraMap k B₁))).toAlgebra
    Localization.Away (S.frameDeterminant B₁) →ₐ[k] HahnRing κ :=
  letI : Algebra k B₁ := ((algebraMap E0 B₁).comp (algebraMap k E0)).toAlgebra
  letI : Algebra k (Localization.Away (S.frameDeterminant B₁)) :=
    ((algebraMap (MvPolynomial S.FrameVariables B₁) (Localization.Away (S.frameDeterminant B₁))).comp
      (MvPolynomial.C.comp (algebraMap k B₁))).toAlgebra
  { η.comp (localizedEval S β) with
    commutes' := fun c => by
      show η (localizedEval S β (algebraMap (MvPolynomial S.FrameVariables B₁) (Localization.Away (S.frameDeterminant B₁))
        (MvPolynomial.C (algebraMap E0 B₁ (algebraMap k E0 c))))) = _
      rw [localizedEval_C]; exact hη c }

theorem pointOfRingHom_apply (β : B₁ →+* A₁) (η : A₁ →+* HahnRing κ)
    (hη : ∀ c : k, η (β (algebraMap E0 B₁ (algebraMap k E0 c))) = algebraMap k (HahnRing κ) c) (x) :
    pointOfRingHom S β η hη x = η (localizedEval S β x) := rfl

end

attribute [irreducible] localizedEval

private theorem setNorm_span_eq_aux {R : Type u} [CommRing R] [Algebra k R] {κ : Type u} [Field κ] [Algebra k κ]
    (z : R →ₐ[k] HahnRing κ) (T : Set R) :
    setNorm z (Ideal.span T : Set R) = setNorm z T := by
  have hbdd : ∀ U : Set R, BddAbove ((fun a => hahnNorm (z a)) '' U) := fun U =>
    ⟨1, by rintro _ ⟨a, -, rfl⟩; exact HahnNorm.hahnNorm_le_one _⟩
  have hnn : ∀ U : Set R, 0 ≤ setNorm z U := fun U =>
    Real.sSup_nonneg (by rintro _ ⟨a, -, rfl⟩; exact HahnNorm.hahnNorm_nonneg _)
  apply le_antisymm
  · show sSup ((fun a => hahnNorm (z a)) '' (Ideal.span T : Set R)) ≤ setNorm z T
    refine csSup_le ⟨_, ⟨0, (Ideal.span T).zero_mem, rfl⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx' : x ∈ Submodule.span R T := hx
    refine Submodule.span_induction (p := fun x _ => hahnNorm (z x) ≤ setNorm z T) ?_ ?_ ?_ ?_ hx'
    · intro x hx
      exact le_csSup (hbdd T) ⟨x, hx, rfl⟩
    · show hahnNorm (z 0) ≤ _
      rw [map_zero, HahnNorm.hahnNorm_zero]
      exact hnn T
    · intro x y _ _ hx hy
      show hahnNorm (z (x + y)) ≤ _
      rw [map_add]
      exact (HahnNorm.hahnNorm_add_le_max _ _).trans (max_le hx hy)
    · intro a x _ hx
      show hahnNorm (z (a • x)) ≤ _
      rw [smul_eq_mul, map_mul, HahnNorm.hahnNorm_mul]
      exact (mul_le_of_le_one_left (HahnNorm.hahnNorm_nonneg _) (HahnNorm.hahnNorm_le_one _)).trans hx
  · rcases T.eq_empty_or_nonempty with hT | hT
    · subst hT
      have : setNorm z (∅ : Set R) = 0 := by
        simp only [setNorm, Set.image_empty, Real.sSup_empty]
      rw [this]
      exact hnn _
    · show sSup ((fun a => hahnNorm (z a)) '' T) ≤ sSup ((fun a => hahnNorm (z a)) '' (Ideal.span T : Set R))
      exact csSup_le_csSup (hbdd _) (hT.image _) (Set.image_mono Ideal.subset_span)

theorem exists_point_lift_abstract {E0 B₁ C0 A₁ : Type u} [CommRing E0] [Algebra k E0] [Algebra (ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) E0]
    [CommRing B₁] [Algebra E0 B₁] [CommRing C0] [CommRing A₁] [Algebra k A₁]
    (φ : E0 →+* C0) (ρ₁ : C0 →+* A₁) (ρS0 : Q.bigradedAlgebra →+* C0) (ρA0 : A →+* C0) (TE : E0) (tC : C0)
    (β : B₁ →+* A₁) (hβ : ∀ x, β (algebraMap E0 B₁ x) = ρ₁ (φ x)) (hφT : φ TE = tC)
    (hφC : ∀ c, φ (algebraMap (ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) E0 (MvPolynomial.C c)) = ρA0 (S.jetLift c))
    (hφX : ∀ l, φ (algebraMap (ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) E0 (MvPolynomial.X (some l))) = ρS0 (Q.generator (S.isJetOf.1 l)))
    (hρ : ∀ a, ρS0 (algebraMap A Q.bigradedAlgebra a) = ρA0 a)
    (hk0 : ∀ c : k, algebraMap k E0 c =
      algebraMap (ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) E0 (MvPolynomial.C (algebraMap k (powerSubalgebra k Q.baseIdeal q) c)))
    (hAk : ∀ c : k, ρ₁ (ρA0 (algebraMap k A c)) = algebraMap k A₁ c)
    {ι : Type} (Ach : ι → Subalgebra k S.AmbientFunctionField) (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (k₀ d : ℕ)
    (h12 :
          letI : Algebra k B₁ := ((algebraMap (E0) B₁).comp (algebraMap k (E0))).toAlgebra
          letI : Algebra k (Localization.Away (S.frameDeterminant B₁)) :=
            ((algebraMap (MvPolynomial S.FrameVariables B₁) (Localization.Away (S.frameDeterminant B₁))).comp
              (MvPolynomial.C.comp (algebraMap k B₁))).toAlgebra
          let toB2 : E0 →+* Localization.Away (S.frameDeterminant B₁) :=
            (algebraMap (MvPolynomial S.FrameVariables B₁) (Localization.Away (S.frameDeterminant B₁))).comp
              (MvPolynomial.C.comp (algebraMap (E0) B₁))
          let vZ : S.FrameVariables → Localization.Away (S.frameDeterminant B₁) := fun z =>
            algebraMap (MvPolynomial S.FrameVariables B₁) (Localization.Away (S.frameDeterminant B₁)) (MvPolynomial.X z)
          ∃ JB : Ideal (Localization.Away (S.frameDeterminant B₁)),
            toB2 TE ^ (k₀ * d) ∈ JB ∧ RegularOverParameter JB (toB2 TE) ∧
            ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
              ∀ (ξ : Localization.Away (S.frameDeterminant B₁) →ₐ[k] HahnRing κ), 0 < hahnNorm (ξ (toB2 TE)) →
                hahnNorm (ξ (toB2 TE)) < 1 →
                ∀ ξ₁ : S.ParameterRing →ₐ[k] HahnRing κ,
                  (∀ c : powerSubalgebra k Q.baseIdeal q, S.baseMap ξ₁ c =
                    ξ (toB2 (algebraMap (ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (E0) (MvPolynomial.C c)))) →
                  (∀ i' j', S.groupMatrix ξ₁ i' j' = ξ (vZ (Sum.inl (i', j')))) →
                  S.frameParameterValue ξ₁ = ξ (vZ (Sum.inr (Sum.inl ()))) →
                  (∀ l, S.aValues ξ₁ l = ξ (vZ (Sum.inr (Sum.inr l)))) →
                  S.tValue ξ₁ = ξ (toB2 TE) →
                  S.xValues ξ₁ = Matrix.vecMul
                    (fun l => ξ (toB2 (algebraMap (ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (E0) (MvPolynomial.X (some l)))))
                    (S.groupMatrix ξ₁) →
                  ∃ (i₀ : ι) (y : Ach i₀ →ₐ[k] HahnRing κ),
                    (∀ v (hv : S.ambientCoordinate v ∈ Ach i₀), y ⟨_, hv⟩ = S.pointValues ξ₁ v) ∧
                    setNorm ξ (↑JB : Set (Localization.Away (S.frameDeterminant B₁))) =
                      setNorm y {a : Ach i₀ | (a : S.AmbientFunctionField) ∈ Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i₀)} ^ d) :
          ∃ JS : Ideal A₁, (ρ₁ tC) ^ (k₀ * d) ∈ JS ∧
            ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
              ∀ (η : A₁ →ₐ[k] HahnRing κ), 0 < hahnNorm (η (ρ₁ tC)) →
                hahnNorm (η (ρ₁ tC)) < 1 →
                ∀ P : Q.FibrePoint (HahnRing κ),
                  (∀ s : Q.bigradedAlgebra, P.eval s = η (ρ₁ (ρS0 s))) →
                  ∃ (i₀ : ι) (y : Ach i₀ →ₐ[k] HahnRing κ),
                    (∀ v (hv : S.ambientCoordinate v ∈ Ach i₀),
                      y ⟨_, hv⟩ = S.basePointCoordinates P (η (ρ₁ tC)) v) ∧
                    setNorm η (↑JS : Set A₁) = setNorm y {a : Ach i₀ | (a : S.AmbientFunctionField) ∈ Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i₀)} ^ d := by
  obtain ⟨JB, hJBmem, -, hJB⟩ := h12
  have hT : localizedEval S β (((algebraMap (MvPolynomial S.FrameVariables B₁) (Localization.Away (S.frameDeterminant B₁))).comp
      (MvPolynomial.C.comp (algebraMap E0 B₁))) TE) = ρ₁ tC := by
    simp only [RingHom.comp_apply]
    rw [localizedEval_C, hβ, hφT]
  refine ⟨Ideal.span (localizedEval S β '' (JB : Set (Localization.Away (S.frameDeterminant B₁)))), ?_, ?_⟩
  · rw [← hT, ← map_pow]
    exact Ideal.subset_span ⟨_, hJBmem, rfl⟩
  · intro κ _ _ hκ η h0 h1 P hP
    have hsec : ∀ c, S.sectionAt P c = η (ρ₁ (ρA0 (S.jetLift c))) := by
      intro c
      simp only [JetSetup.sectionAt, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
      rw [hP, hρ]
    have hf : IsUnit (S.sectionAt P S.f) := by
      rw [hsec]
      exact ((S.isUnit_jetLift_f.map ρA0).map ρ₁).map η
    have hk : ∀ c : k, S.sectionAt P (algebraMap k (powerSubalgebra k Q.baseIdeal q) c) = algebraMap k (HahnRing κ) c := by
      intro c
      rw [hsec, AlgHom.commutes, hAk, AlgHom.commutes]
    have hη : ∀ c : k, η.toRingHom (β (algebraMap E0 B₁ (algebraMap k E0 c))) = algebraMap k (HahnRing κ) c := by
      intro c
      show η (β (algebraMap E0 B₁ (algebraMap k E0 c))) = _
      rw [hβ, hk0, hφC, AlgHom.commutes, hAk, AlgHom.commutes]
    have hξ : ∀ x, pointOfRingHom S β η.toRingHom hη x = η (localizedEval S β x) := fun x =>
      pointOfRingHom_apply S β η.toRingHom hη x
    have hξT : pointOfRingHom S β η.toRingHom hη (((algebraMap (MvPolynomial S.FrameVariables B₁) (Localization.Away (S.frameDeterminant B₁))).comp
        (MvPolynomial.C.comp (algebraMap E0 B₁))) TE) = η (ρ₁ tC) := by
      rw [hξ, hT]
    obtain ⟨i₀, y, hy, hnorm⟩ := hJB κ hκ (pointOfRingHom S β η.toRingHom hη)
      (by rw [hξT]; exact h0) (by rw [hξT]; exact h1)
      (basePoint S (S.sectionAt P) hf hk (η (ρ₁ tC)) (S.jetVectorAt P))
      (fun c => by
        rw [baseMap_basePoint, hξ]
        simp only [RingHom.comp_apply]
        rw [localizedEval_C, hβ, hφC, hsec])
      (fun i' j' => by
        dsimp only
        rw [groupMatrix_basePoint, hξ, localizedEval_X]
        simp only [zValues, Sum.elim_inl, Matrix.one_apply]
        split_ifs <;> simp)
      (by
        dsimp only
        rw [lValue_basePoint, hξ, localizedEval_X]
        simp [zValues])
      (fun l => by
        dsimp only
        rw [aValues_basePoint, hξ, localizedEval_X]
        simp [zValues])
      (by rw [tValue_basePoint, hξT])
      (by
        rw [xValues_basePoint, groupMatrix_basePoint, Matrix.vecMul_one]
        funext l
        rw [hξ]
        simp only [RingHom.comp_apply]
        rw [localizedEval_C, hβ, hφX, ← hP]
        rfl)
    refine ⟨i₀, y, fun v hv => ?_, ?_⟩
    · rw [hy v hv, pointValues_basePoint, JetSetup.basePointCoordinates]
      rfl
    · rw [← hnorm, setNorm_span_eq_aux]
      simp only [setNorm, Set.image_image, hξ]

end

end Desingularization.FunctorialResolution.FormalTubes.TubeChartPoints
