import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.LargeIndexTransfer
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.FirstOrderDerivations
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

section
variable {k : Type u} [Field k] {p : ℕ}

theorem forall_of_forall_at (hV : fiberVolume k p) (hH : fiberHom k)
    {L P : Type u} [Field L] [Algebra k L] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (hP : LargeAction k P) {n j : ℕ} (hj : j ≤ n) (t' : Fin n → L)
    (hsep : IsRelativelySeparating (⊥ : IntermediateField k L) t') (η : L →ₐ[k] P)
    (Φ : L →ₐ[k] MvPowerSeries (Fin n) P) (hfib : IsFibration ⊥ t' η Φ)
    (b : Fin j → L) (β : Fin j → GlobalFrames.series j P) (hβ : ∀ m, Φ (b m) = rename (embedding hj) (β m))
    (hβb : ∀ m, IsBounded (β m))
    (hlin : (Matrix.of fun m l : Fin j => coeff (Finsupp.single l 1) (β m)).det ≠ 0)
    (Q : Type u) [NormedField Q] [IsUltrametricDist Q] (hac : IsAlgClosed Q)
    (hsph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete Q) (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : Q, ‖a‖ = r)
    (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) (a : Fin j → Q) (ha : GlobalFrames.IsInDomain a) :
    ∃ (g : Q ≃+* Q) (τ : Fin j → GlobalFrames.series j Q), (∀ x, ‖g x‖ = ‖x‖) ∧ GlobalFrames.IsAutomorphism τ ∧
      (∀ m, constantCoeff (τ m) = a m) ∧
      (∀ m, GlobalFrames.comparison τ (map i (β m)) = map (g : Q →+* Q) (map i (β m))) ∧
      ‖evalAt a (GlobalFrames.jacobian fun m => map i (β m))‖ =
        ‖(Matrix.of fun m l : Fin j => coeff (Finsupp.single l 1) (β m)).det‖ := by
  classical
  haveI : CompleteSpace Q := completeSpace_of_sphericallyComplete hsph
  letI : Algebra k Q := (i.comp (algebraMap k P)).toAlgebra
  have hQ : LargeAction k Q := transfer_of_large_index hP i hi hac hsph honto
  let iA : P →ₐ[k] Q := { i with commutes' := fun c => rfl }
  have hiA : iso (iA : P → Q) := hi
  obtain ⟨Ψ', hΨ'eq, hΨ'fib⟩ := (hV L P n ⊥ t' η Φ hP hsep hfib).1 Q iA hiA
  obtain ⟨-, hpt⟩ := hH L Q n ⊥ t' (iA.comp η) Ψ' hQ hsep hΨ'fib
  set a' : Fin n → Q := fun l => if h : (l : ℕ) < j then a ⟨l, h⟩ else 0 with ha'
  have ha'D : GlobalFrames.IsInDomain a' := by
    intro l
    simp only [ha']
    split_ifs
    · exact ha _
    · simp
  obtain ⟨g, τ, Ψa, hg, -, hτ, hτc, hτΨ, -, -⟩ := hpt a' ha'D
  have hgiso : ∀ x, ‖g x‖ = ‖x‖ := isometry_of_mem hg
  set βQ : Fin j → GlobalFrames.series j Q := fun m => map i (β m) with hβQ
  have hβQb : ∀ m, IsBounded (βQ m) := by
    intro m
    obtain ⟨C, hC⟩ := hβb m
    refine ⟨C, fun I => ?_⟩
    simp only [hβQ, coeff_map, hi]
    exact hC I
  have hΨb : ∀ m, Ψ' (b m) = rename (embedding hj) (βQ m) := fun m => by
    rw [hΨ'eq, hβ, hβQ, rename_map]; rfl
  have hcmp : ∀ m, GlobalFrames.comparison τ (rename (embedding hj) (βQ m)) =
      rename (embedding hj) (map (g : Q →+* Q) (βQ m)) := fun m => by
    have := hτΨ (b m)
    rw [hΨb] at this
    rw [this]
    simp only [hβQ, rename_map]
  set τ' : Fin j → GlobalFrames.series j Q := fun l => killCompl (embedding hj) (τ (embedding hj l)) with hτ'
  have hτ'c : ∀ l, constantCoeff (τ' l) = a l := by
    intro l
    rw [hτ', constantCoeff_evalSndZero, hτc]
    simp only [ha']
    rw [dif_pos (show ((embedding hj l : Fin n) : ℕ) < j from l.2)]; rfl
  set T : Matrix (Fin n) (Fin n) Q := Matrix.of fun l c => coeff (Finsupp.single c 1) (τ l) with hT
  have hTint : ∀ l c, ‖T l c‖ ≤ 1 := fun l c => (hτ.1 l).1 _
  have hdT : ‖T.det‖ = 1 := by rw [hT, ← constantCoeff_jacobian]; exact hτ.2
  set Dβ : Matrix (Fin j) (Fin j) P := Matrix.of fun m l => coeff (Finsupp.single l 1) (β m) with hDβ
  set A : Matrix (Fin j) (Fin j) Q := Matrix.of fun m l => evalAt a (pairing l (βQ m)) with hA
  set B : Matrix (Fin j) (Fin j) Q := Matrix.of fun m l => g (coeff (Finsupp.single l 1) (βQ m)) with hB
  have hBdet : B.det = ((g : Q →+* Q).comp i) Dβ.det := by
    rw [RingHom.map_det]
    congr 1
    try (ext m l; simp [hB, hDβ, hβQ, coeff_map])
  have hBne : B.det ≠ 0 := by
    rw [hBdet]; exact (map_ne_zero _).2 hlin
  have hτint : ∀ m, GlobalFrames.IsIntegral (τ m) := fun m => (hτ.1 m).1
  have hτlt : ∀ m, ‖constantCoeff (τ m)‖ < 1 := fun m => (hτ.1 m).2
  have hca : (fun m => constantCoeff (τ (embedding hj m))) = a := by
    funext m
    rw [hτc]; simp only [ha']; rw [dif_pos (show ((embedding hj m : Fin n) : ℕ) < j from m.2)]; rfl
  have H : ∀ m (c : Fin n), ∑ l, A m l * T (embedding hj l) c =
      if h : (c : ℕ) < j then B m ⟨c, h⟩ else 0 := by
    intro m c
    have h1 := coeff_one_comp_rename hj τ hτint hτlt (hβQb m) c
    rw [hca, hcmp m, coeff_single_rename] at h1
    simp only [hA, hT, Matrix.of_apply]
    rw [← h1]
    simp only [hB, Matrix.of_apply]
    split_ifs <;> simp [coeff_map]
  obtain ⟨hu, hdet⟩ := isBlockTriangular_jacobian hj A B T hTint hdT hBne H
  refine ⟨g.toRingEquiv, τ', hgiso, ⟨fun l => ⟨fun I => ?_, ?_⟩, ?_⟩, hτ'c, fun m => ?_, ?_⟩
  · rw [hτ', coeff_killCompl]; exact hτint _ _
  · rw [hτ'c]; exact ha l
  · rw [constantCoeff_jacobian]
    convert hu using 3
    ext a' b'
    simp only [Matrix.of_apply, Matrix.submatrix_apply, hT, hτ']
    exact coeff_single_evalSndZero hj _ _
  · have := congrArg (killCompl (embedding hj)) (hcmp m)
    rw [evalSndZero_comp_rename, evalSndZero_rename] at this
    exact this
  · rw [eval_jacobian _ hβQb ha]
    have h2 : ‖A.det‖ * ‖(T.submatrix (embedding hj) (embedding hj)).det‖ = ‖B.det‖ := by rw [← norm_mul, hdet]
    rw [hu, mul_one] at h2
    show ‖A.det‖ = _
    rw [h2, hBdet, RingHom.comp_apply]
    erw [hgiso]
    rw [hi]

end
end Desingularization.SemistableReduction.RegularModels.HullDynamics.FirstOrderDerivations
