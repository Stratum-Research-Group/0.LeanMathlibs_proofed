import Desingularization.FunctorialResolution.OrbitCongruences.PairPoints
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.OrbitCongruences

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.FormalTubes.HahnNorm Desingularization.FunctorialResolution.JetTubes

noncomputable section

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)
variable {κ : Type u} [Field κ] [Algebra k κ]

private def diagUnitsGL {R : Type u} [CommRing R] {r : ℕ} (d : Fin r → Rˣ) : GL (Fin r) R :=
  ⟨Matrix.diagonal (fun i => (d i : R)), Matrix.diagonal (fun i => (((d i)⁻¹ : Rˣ) : R)),
    by rw [Matrix.diagonal_mul_diagonal]; simp, by rw [Matrix.diagonal_mul_diagonal]; simp⟩

private theorem diagUnitsGL_val {R : Type u} [CommRing R] {r : ℕ} (d : Fin r → Rˣ) :
    ((diagUnitsGL d : GL (Fin r) R) : Matrix (Fin r) (Fin r) R) = Matrix.diagonal (fun i => (d i : R)) := rfl

private theorem diagUnitsGL_inv_val {R : Type u} [CommRing R] {r : ℕ} (d : Fin r → Rˣ) :
    (((diagUnitsGL d)⁻¹ : GL (Fin r) R) : Matrix (Fin r) (Fin r) R) =
      Matrix.diagonal (fun i => (((d i)⁻¹ : Rˣ) : R)) := rfl

theorem rescaled_point_mem_orbit : S.ScaledPointsSameOrbit (κ := κ) := by
  intro P P' t a b hP hA hQ hP'
  have hk := hP.1
  have hf : IsUnit ((S.sectionAt P) S.f) := hP.2.2.1
  
  have hsec : S.sectionAt P' = S.sectionAt P := by
    unfold JetSetup.sectionAt
    refine RingHom.ext fun c => ?_
    simp only [RingHom.comp_apply]
    exact hA _
  have hkap : S.kappaCoordinatesAt P' = S.kappaCoordinatesAt P := by
    unfold JetSetup.kappaCoordinatesAt
    rw [hsec]
  have hjet : ∀ j, S.jetVectorAt P' j =
      ↑a ^ (S.jetData.degree j).1 * ↑b ^ (S.jetData.degree j).2 * S.jetVectorAt P j := by
    intro j
    unfold JetSetup.jetVectorAt JetSetup.formalPointCoordinates
    simp only [Sum.elim_inl]
    exact hQ _ _ _
  set σ := pointAlgHom S P hk
  have hσf : IsUnit (σ S.f) := hf
  have hkap0 : S.kappaCoordinatesAt P = invariantEval S.κ S.N σ 1 :=
    firstCoordinates_eq_coordinateEval S P hk
  have hq := S.quotient
  unfold QuotientConditions at hq
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h10, h11, h12⟩ := hq
  
  let c : Fin S.jetData.rank → (HahnRing κ)ˣ := fun j => a ^ (S.jetData.degree j).1 * b ^ (S.jetData.degree j).2
  let u : (HahnRing κ)ˣ := a * b⁻¹
  let dc : GL (Fin S.jetData.rank) (HahnRing κ) := diagUnitsGL c
  let g₀ : GL (Fin S.jetData.rank) (HahnRing κ) := diagUnitsGL (fun j => (c j)⁻¹)
  let dA : GL (Fin S.jetData.rank) (HahnRing κ) :=
    diagUnitsGL (fun j => a ^ ((S.jetData.degree j).1 + (S.jetData.degree j).2))
  have hg₀inv : g₀⁻¹ = dc := by
    refine Units.ext ?_
    rw [diagUnitsGL_inv_val, diagUnitsGL_val]
    simp only [inv_inv]
  
  have hdet : IsUnit (dA : Matrix (Fin S.jetData.rank) (Fin S.jetData.rank) (HahnRing κ)).det :=
    Matrix.isUnits_det_units dA
  obtain ⟨x, hxr⟩ : ∃ x : FrameGroupoidRing k (↥(powerSubalgebra k Q.baseIdeal q)) S.jetData.rank →ₐ[k] HahnRing κ,
      x.toRingHom = mkPairPoint σ σ (dA : Matrix (Fin S.jetData.rank) (Fin S.jetData.rank) (HahnRing κ)) hdet :=
    ⟨pairPointAlgHom (mkPairPoint σ σ (dA : Matrix (Fin S.jetData.rank) (Fin S.jetData.rank) (HahnRing κ)) hdet) σ
      (source_mkPairPoint σ σ _ hdet), rfl⟩
  have hx : IsPointOf (separablePart k _ S.jetData.rank S.groupoidIdeal) x.toRingHom := by
    rw [hxr]
    refine S.hasTheta (HahnRing κ) a _ ?_ ?_
    · rw [source_mkPairPoint, target_mkPairPoint]
    · rw [matrix_mkPairPoint, diagUnitsGL_val]
      simp
  obtain ⟨lam, hlam⟩ := h10 (HahnRing κ) σ σ 1 dA x hσf hσf hx
    (by rw [hxr, source_mkPairPoint]) (by rw [hxr, target_mkPairPoint])
    (by rw [hxr, matrix_mkPairPoint, inv_one, mul_one])
  
  have hA' : (representationEval S.ρ g₀ 1 1).mulVec (invariantEval S.κ S.N σ 1) = invariantEval S.κ S.N σ dc := by
    rw [← h11 (HahnRing κ) σ 1 g₀ hσf, one_mul, hg₀inv]
  have hmat : (dA : Matrix _ _ (HahnRing κ)) =
      Matrix.diagonal (fun i => (u : HahnRing κ) ^ (fun i => (S.jetData.degree i).2) i) * (dc : Matrix _ _ _) := by
    rw [diagUnitsGL_val, diagUnitsGL_val, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    have hb : ((b⁻¹ : (HahnRing κ)ˣ) : HahnRing κ) * (b : HahnRing κ) = 1 := Units.inv_mul b
    simp only [u, c, Units.val_mul, Units.val_pow_eq_pow_val]
    calc (a : HahnRing κ) ^ ((S.jetData.degree i).1 + (S.jetData.degree i).2)
        = (a : HahnRing κ) ^ ((S.jetData.degree i).1 + (S.jetData.degree i).2) *
            (((b⁻¹ : (HahnRing κ)ˣ) : HahnRing κ) * (b : HahnRing κ)) ^ (S.jetData.degree i).2 := by
          rw [hb, one_pow, mul_one]
      _ = _ := by ring
  have hB := h12 (HahnRing κ) σ dc dA u hσf hmat
  refine ⟨g₀, u, u ^ S.n₀ * lam⁻¹, 0, 0, ?_⟩
  rw [action_initialPoint]
  unfold JetSetup.basePointCoordinates
  funext y
  rcases y with i | y | j
  · simp only [Sum.elim_inl, smul_zero, add_zero]
    rw [hkap, rep_eval_mulVec_split_v, rep_eval_mulVec_split_u, hkap0, hA']
    have hi := congrFun hB i
    have hl := congrFun hlam i
    simp only [Pi.smul_apply, smul_eq_mul]
    have hRl : ((u ^ S.n₀ : (HahnRing κ)ˣ) : HahnRing κ) *
        (representationEval S.ρ 1 u 1).mulVec (invariantEval S.κ S.N σ dc) i =
        (lam : HahnRing κ) * invariantEval S.κ S.N σ 1 i := hi.symm.trans hl
    rw [Units.val_mul]
    calc invariantEval S.κ S.N σ 1 i
        = ((lam⁻¹ : (HahnRing κ)ˣ) : HahnRing κ) * ((lam : HahnRing κ) * invariantEval S.κ S.N σ 1 i) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = ((lam⁻¹ : (HahnRing κ)ˣ) : HahnRing κ) * (((u ^ S.n₀ : (HahnRing κ)ˣ) : HahnRing κ) *
            (representationEval S.ρ 1 u 1).mulVec (invariantEval S.κ S.N σ dc) i) := by rw [hRl]
      _ = _ := by ring
  · rcases y with ⟨⟩
    simp only [Sum.elim_inr, Sum.elim_inl, u, Units.val_mul]
  · simp only [Sum.elim_inr, smul_zero, add_zero]
    rw [hjet j, hg₀inv, diagUnitsGL_val, Matrix.vecMul_diagonal]
    simp only [c, Units.val_mul, Units.val_pow_eq_pow_val]
    ring

end

end Desingularization.FunctorialResolution.OrbitCongruences
