import Desingularization.LogResolution.IsometricExtensions.JacobianConstantCoeff
import Desingularization.LogResolution.IsometricExtensions.ResidueFieldCardinalityIsometry
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.FiberSystems.GenericTaylorMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {k : Type u} [Field k] {p : ℕ}

theorem exists_polydiscAutomorphism_comp_eq_map_of_isFiberSystem (hV : FiberSystemBaseChangeAndVolume k p) (hH : FiberSystemHomogeneous k)
    {L P : Type u} [Field L] [Algebra k L] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {n j : ℕ} (hj : j ≤ n) (t' : Fin n → L)
    (hsep : IsRelativePBasis (⊥ : IntermediateField k L) t') (η : L →ₐ[k] P)
    (Φ : L →ₐ[k] MvPowerSeries (Fin n) P) (hfib : IsFiberSystem ⊥ t' η Φ) (hSm : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η))
    (b : Fin j → L) (β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hβ : ∀ m, Φ (b m) = rename (baseEmbedding hj) (β m))
    (hβb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m))
    (hlin : (Matrix.of fun m l : Fin j => coeff (Finsupp.single l 1) (β m)).det ≠ 0)
    (Q : Type u) [NormedField Q] [IsUltrametricDist Q] (hac : IsAlgClosed Q)
    (hsph : Desingularization.AbsorbingWords.SphericallyComplete Q) (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : Q, ‖a‖ = r)
    (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) (a : Fin j → Q) (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) :
    ∃ (g : Q ≃+* Q) (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q), (∀ x, ‖g x‖ = ‖x‖) ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ ∧
      (∀ m, constantCoeff (τ m) = a m) ∧
      (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (map i (β m)) = map (g : Q →+* Q) (map i (β m))) ∧
      ‖Desingularization.NonarchimedeanAnalysis.evalTsum a (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun m => map i (β m))‖ =
        ‖(Matrix.of fun m l : Fin j => coeff (Finsupp.single l 1) (β m)).det‖ := by
  classical
  haveI : CompleteSpace Q := completeSpace_of_sphericallyComplete hsph
  letI : Algebra k Q := (i.comp (algebraMap k P)).toAlgebra
  have hQ : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q := isLargeValuedField_of_isometry hP i hi hac hsph honto
  let iA : P →ₐ[k] Q := { i with commutes' := fun c => rfl }
  have hiA : IsIsometric (iA : P → Q) := hi
  obtain ⟨Ψ', hΨ'eq, hΨ'fib⟩ := (hV L P n ⊥ t' η Φ hP hsep hfib hSm).1 Q iA hiA
  obtain ⟨-, hpt⟩ := hH L Q n ⊥ t' (iA.comp η) Ψ' hQ hsep hΨ'fib
    (Desingularization.LogResolution.FiberSystems.ResidueFieldCardIsometry.cardLtResidueField_range_comp_of_isometry η iA hi hSm)
  set a' : Fin n → Q := fun l => if h : (l : ℕ) < j then a ⟨l, h⟩ else 0 with ha'
  have ha'D : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' := by
    intro l
    simp only [ha']
    split_ifs
    · exact ha _
    · simp
  obtain ⟨g, τ, Ψa, hg, -, hτ, hτc, hτΨ, -, -⟩ := hpt a' ha'D
  have hgiso : ∀ x, ‖g x‖ = ‖x‖ := norm_apply_of_trivialOnGraded hg
  set βQ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun m => map i (β m) with hβQ
  have hβQb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (βQ m) := by
    intro m
    obtain ⟨C, hC⟩ := hβb m
    refine ⟨C, fun I => ?_⟩
    simp only [hβQ, coeff_map, hi]
    exact hC I
  have hΨb : ∀ m, Ψ' (b m) = rename (baseEmbedding hj) (βQ m) := fun m => by
    rw [hΨ'eq, hβ, hβQ, rename_map]; rfl
  have hcmp : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (rename (baseEmbedding hj) (βQ m)) =
      rename (baseEmbedding hj) (map (g : Q →+* Q) (βQ m)) := fun m => by
    have := hτΨ (b m)
    rw [hΨb] at this
    rw [this]
    simp only [hβQ, rename_map]
  set τ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun l => killCompl (baseEmbedding hj) (τ (baseEmbedding hj l)) with hτ'
  have hτ'c : ∀ l, constantCoeff (τ' l) = a l := by
    intro l
    rw [hτ', constantCoeff_killCompl, hτc]
    simp only [ha']
    rw [dif_pos (show ((baseEmbedding hj l : Fin n) : ℕ) < j from l.2)]; rfl
  set T : Matrix (Fin n) (Fin n) Q := Matrix.of fun l c => coeff (Finsupp.single c 1) (τ l) with hT
  have hTint : ∀ l c, ‖T l c‖ ≤ 1 := fun l c => (hτ.1 l).1 _
  have hdT : ‖T.det‖ = 1 := by rw [hT, ← constantCoeff_jacobian]; exact hτ.2
  set Dβ : Matrix (Fin j) (Fin j) P := Matrix.of fun m l => coeff (Finsupp.single l 1) (β m) with hDβ
  set A : Matrix (Fin j) (Fin j) Q := Matrix.of fun m l => Desingularization.NonarchimedeanAnalysis.evalTsum a (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv l (βQ m)) with hA
  set B : Matrix (Fin j) (Fin j) Q := Matrix.of fun m l => g (coeff (Finsupp.single l 1) (βQ m)) with hB
  have hBdet : B.det = ((g : Q →+* Q).comp i) Dβ.det := by
    rw [RingHom.map_det]
    congr 1
    try (ext m l; simp [hB, hDβ, hβQ, coeff_map])
  have hBne : B.det ≠ 0 := by
    rw [hBdet]; exact (map_ne_zero _).2 hlin
  have hτint : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τ m) := fun m => (hτ.1 m).1
  have hτlt : ∀ m, ‖constantCoeff (τ m)‖ < 1 := fun m => (hτ.1 m).2
  have hca : (fun m => constantCoeff (τ (baseEmbedding hj m))) = a := by
    funext m
    rw [hτc]; simp only [ha']; rw [dif_pos (show ((baseEmbedding hj m : Fin n) : ℕ) < j from m.2)]; rfl
  have H : ∀ m (c : Fin n), ∑ l, A m l * T (baseEmbedding hj l) c =
      if h : (c : ℕ) < j then B m ⟨c, h⟩ else 0 := by
    intro m c
    have h1 := coeff_single_one_comp_rename hj τ hτint hτlt (hβQb m) c
    rw [hca, hcmp m, coeff_single_rename_baseEmbedding] at h1
    simp only [hA, hT, Matrix.of_apply]
    rw [← h1]
    simp only [hB, Matrix.of_apply]
    split_ifs <;> simp [coeff_map]
  obtain ⟨hu, hdet⟩ := det_mul_det_submatrix_eq_of_block_triangular hj A B T hTint hdT hBne H
  refine ⟨g.toRingEquiv, τ', hgiso, ⟨fun l => ⟨fun I => ?_, ?_⟩, ?_⟩, hτ'c, fun m => ?_, ?_⟩
  · rw [hτ', coeff_killCompl]; exact hτint _ _
  · rw [hτ'c]; exact ha l
  · rw [constantCoeff_jacobian]
    convert hu using 3
    ext a' b'
    simp only [Matrix.of_apply, Matrix.submatrix_apply, hT, hτ']
    exact coeff_single_killCompl_baseEmbedding hj _ _
  · have := congrArg (killCompl (baseEmbedding hj)) (hcmp m)
    rw [killCompl_comp_rename, killCompl_rename] at this
    exact this
  · rw [evalTsum_jacobian _ hβQb ha]
    have h2 : ‖A.det‖ * ‖(T.submatrix (baseEmbedding hj) (baseEmbedding hj)).det‖ = ‖B.det‖ := by rw [← norm_mul, hdet]
    rw [hu, mul_one] at h2
    show ‖A.det‖ = _
    rw [h2, hBdet, RingHom.comp_apply]
    erw [hgiso]
    rw [hi]

end
end Desingularization.LogResolution.FiberSystems.GenericTaylorMap
