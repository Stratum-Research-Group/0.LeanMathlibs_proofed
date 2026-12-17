import Desingularization.FunctorialResolution.JetTubes.JetSetup.FormalPoints
import Desingularization.FunctorialResolution.JetTubes.SaturatedDescent.SmoothDescent
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

def universalFrameMatrix : Matrix (Fin S.jetData.rank) (Fin S.jetData.rank) S.ParameterRing :=
  Matrix.of fun i j => S.ofFraction (algebraMap (MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q))
    (MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f) (MvPolynomial.X (some (i, j))))

lemma isUnit_det_universalFrameMatrix : IsUnit S.universalFrameMatrix.det := by
  let M : Matrix (Fin S.jetData.rank) (Fin S.jetData.rank)
      (MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q)) :=
    Matrix.of fun i j => MvPolynomial.X (some (i, j))
  let φ : MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q) →+*
      S.ParameterRing :=
    (MvPolynomial.C).comp
      (algebraMap _ (MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f))
  have hM : S.universalFrameMatrix = φ.mapMatrix M := by
    ext i j
    rfl
  rw [hM, ← RingHom.map_det, RingHom.comp_apply]
  refine IsUnit.map MvPolynomial.C ?_
  have hu : IsUnit (algebraMap _ (MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f)
      (MvPolynomial.X none * M.det * MvPolynomial.C S.f)) :=
    IsLocalization.Away.algebraMap_isUnit _
  rw [map_mul, map_mul] at hu
  exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hu)

lemma matrix_map_inv_of_isUnit {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T) {n : Type*} [Fintype n]
    [DecidableEq n] (M : Matrix n n R) (h : IsUnit M.det) : (M.map f)⁻¹ = (M⁻¹).map f := by
  refine Matrix.inv_eq_left_inv ?_
  rw [← Matrix.map_mul, Matrix.nonsing_inv_mul M h, Matrix.map_one f (map_zero f) (map_one f)]

def universalScalar (c : powerSubalgebra k Q.baseIdeal q) : S.ParameterRing := S.ofFraction (algebraMap (powerSubalgebra k Q.baseIdeal q) (MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f) c)

def universalFrameCoordinate (j : Fin S.jetData.rank) : S.ParameterRing :=
  Matrix.vecMul (fun j => (MvPolynomial.X (some (Sum.inr j)) : S.ParameterRing)) S.universalFrameMatrix⁻¹ j

def fiberEquations : Set S.ParameterRing :=
  {e | e = MvPolynomial.X none ^ S.innerBound ∨ e = ∑ l, S.universalScalar (S.jetData.unitCoeff l) * S.universalFrameCoordinate l - 1 ∨
    (∃ i j, S.jetData.DegreesInRange i j ∧ e = S.universalFrameCoordinate i * S.universalFrameCoordinate j - ∑ l, S.universalScalar (S.jetData.mulCoeff i j l) * S.universalFrameCoordinate l) ∨
    (∃ i n n', S.jetData.degree i = (n, n' + 1) ∧
      e = ∑ l, S.universalScalar (S.jetData.levelMap i l) * S.universalFrameCoordinate l - MvPolynomial.X none * S.universalFrameCoordinate i)}

open Classical in
def chartUnitCandidate (p : Fin S.jetData.rank × Fin S.jetData.rank) : S.ParameterRing :=
  if (∃ n, S.jetData.degree p.1 = (n + 1, 0)) ∧ (∃ n', S.jetData.degree p.2 = (0, n' + 1)) then S.universalFrameCoordinate p.1 * S.universalFrameCoordinate p.2 else 0

variable {Λ : Type u} [CommRing Λ] [Algebra k Λ]

lemma frameCoordinates_eq_eval (ξ : S.ParameterRing →ₐ[k] Λ) (j : Fin S.jetData.rank) : S.uValues ξ j = ξ (S.universalFrameCoordinate j) := by
  have hG : S.groupMatrix ξ = S.universalFrameMatrix.map ξ.toRingHom := by
    ext i j
    rfl
  have hinv := matrix_map_inv_of_isUnit ξ.toRingHom S.universalFrameMatrix S.isUnit_det_universalFrameMatrix
  unfold uValues universalFrameCoordinate
  rw [hG, hinv]
  simp only [Matrix.vecMul, dotProduct, map_sum, map_mul, Matrix.map_apply, xValues]
  rfl

lemma fiberCondition_iff_equations [Nontrivial Λ] (ξ : S.ParameterRing →ₐ[k] Λ) :
    (S.tValue ξ ^ S.innerBound = 0 ∧ S.InFormalFiber (S.uValues ξ) (S.baseMap ξ).toRingHom (S.tValue ξ)) ↔
      ((∀ e ∈ S.fiberEquations, ξ e = 0) ∧ ∃ p, IsUnit (ξ (S.chartUnitCandidate p))) := by
  classical
  have hs : ∀ c, ξ (S.universalScalar c) = (S.baseMap ξ).toRingHom c := fun c => rfl
  have hu : ∀ j, ξ (S.universalFrameCoordinate j) = S.uValues ξ j :=
    fun j => (S.frameCoordinates_eq_eval ξ j).symm
  have ht : ξ (MvPolynomial.X none) = S.tValue ξ := rfl
  have hcand : ∀ p, ξ (S.chartUnitCandidate p) =
      if (∃ n, S.jetData.degree p.1 = (n + 1, 0)) ∧ (∃ n', S.jetData.degree p.2 = (0, n' + 1)) then
        S.uValues ξ p.1 * S.uValues ξ p.2 else 0 := by
    intro p
    unfold chartUnitCandidate
    split_ifs
    · rw [map_mul, hu, hu]
    · exact map_zero ξ
  have hE : (∀ e ∈ S.fiberEquations, ξ e = 0) ↔
      (S.tValue ξ ^ S.innerBound = 0 ∧
        ∑ l, (S.baseMap ξ).toRingHom (S.jetData.unitCoeff l) * S.uValues ξ l = 1 ∧
        (∀ i j, S.jetData.DegreesInRange i j → S.uValues ξ i * S.uValues ξ j =
          ∑ l, (S.baseMap ξ).toRingHom (S.jetData.mulCoeff i j l) * S.uValues ξ l) ∧
        (∀ i n n', S.jetData.degree i = (n, n' + 1) →
          ∑ l, (S.baseMap ξ).toRingHom (S.jetData.levelMap i l) * S.uValues ξ l = S.tValue ξ * S.uValues ξ i)) := by
    simp only [fiberEquations, Set.mem_ofPred_eq]
    constructor
    · intro H
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h0 := H _ (Or.inl rfl)
        rwa [map_pow, ht] at h0
      · have h0 := H _ (Or.inr (Or.inl rfl))
        simp only [map_sub, map_sum, map_mul, map_one, hs, hu] at h0
        exact sub_eq_zero.mp h0
      · intro i j hij
        have h0 := H _ (Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl⟩)))
        simp only [map_sub, map_sum, map_mul, hs, hu] at h0
        exact sub_eq_zero.mp h0
      · intro i n n' hd
        have h0 := H _ (Or.inr (Or.inr (Or.inr ⟨i, n, n', hd, rfl⟩)))
        simp only [map_sub, map_sum, map_mul, hs, hu, ht] at h0
        exact sub_eq_zero.mp h0
    · rintro ⟨h1, h2, h3, h4⟩ e he
      rcases he with rfl | rfl | ⟨i, j, hij, rfl⟩ | ⟨i, n, n', hd, rfl⟩
      · rw [map_pow, ht, h1]
      · simp only [map_sub, map_sum, map_mul, map_one, hs, hu]
        rw [h2, sub_self]
      · simp only [map_sub, map_sum, map_mul, hs, hu]
        rw [h3 i j hij, sub_self]
      · simp only [map_sub, map_sum, map_mul, hs, hu, ht]
        rw [h4 i n n' hd, sub_self]
  rw [hE]
  simp only [hcand]
  unfold InFormalFiber
  constructor
  · rintro ⟨h1, lam, hlam, hlev⟩
    refine ⟨⟨h1, ?_, ?_, hlev⟩, ?_⟩
    · rw [← hlam]
      exact lam.unit_relation
    · intro i j hij
      rw [← hlam]
      exact lam.mul_relation i j hij
    · obtain ⟨i, j, hi, hj, hij⟩ := lam.coords_spec
      refine ⟨(i, j), ?_⟩
      rw [if_pos ⟨hi, hj⟩, ← hlam]
      exact hij
  · rintro ⟨⟨h1, h2, h3, h4⟩, p, hp⟩
    split_ifs at hp with hc
    · exact ⟨h1, ⟨S.uValues ξ, h2, h3, ⟨p.1, p.2, hc.1, hc.2, hp⟩⟩, rfl, h4⟩
    · exact absurd hp not_isUnit_zero

variable (h : MvPolynomial (Fin S.L) k)

abbrev ChartLocalization : Type u := Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))

abbrev ChartPolynomialRing : Type u := MvPolynomial (Fin S.jetData.rank) (S.chartDilatation h)

def chartEquationIdeal : Ideal (S.ChartLocalization h) := (Ideal.span S.fiberEquations).map (algebraMap S.ParameterRing (S.ChartLocalization h))

def chartUnitCandidateLoc (p : Fin S.jetData.rank × Fin S.jetData.rank) : S.ChartLocalization h := algebraMap S.ParameterRing (S.ChartLocalization h) (S.chartUnitCandidate p)

lemma killsAndInverts_iff {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] [Algebra k Λ] (ξ : S.ParameterRing →ₐ[k] Λ)
    (η : S.ChartLocalization h →+* Λ) (hη : ∀ x, η (algebraMap S.ParameterRing (S.ChartLocalization h) x) = ξ x) :
    SaturatedDescent.KillsAndInverts (S.chartEquationIdeal h) (S.chartUnitCandidateLoc h) η ↔ (S.tValue ξ ^ S.innerBound = 0 ∧ S.InFormalFiber (S.uValues ξ) (S.baseMap ξ).toRingHom (S.tValue ξ)) := by
  rw [S.fiberCondition_iff_equations ξ]
  unfold SaturatedDescent.KillsAndInverts chartEquationIdeal chartUnitCandidateLoc
  simp only [hη]
  refine and_congr ?_ Iff.rfl
  rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
  constructor
  · intro H e he
    have h0 := H he
    simp only [SetLike.mem_coe, Ideal.mem_comap, RingHom.mem_ker, hη] at h0
    exact h0
  · intro H e he
    simp only [SetLike.mem_coe, Ideal.mem_comap, RingHom.mem_ker, hη]
    exact H e he

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
