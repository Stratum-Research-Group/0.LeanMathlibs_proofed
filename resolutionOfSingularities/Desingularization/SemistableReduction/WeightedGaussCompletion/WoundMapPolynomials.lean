import Desingularization.SemistableReduction.WeightedGaussCompletion.MapPolynomials
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.SubfieldImageRadius

variable {p : ℕ} [hp : Fact p.Prime]

theorem isWound_initialReductions_mapPolynomials (hAmalgOrthoBasis : AmalgamationPreservesOrthoPBasis.{u} p) (hWoundInvariance : IsWoundInvariance.{u} p)
    {E Kb M1 : Type u} [NormedField E] [IsUltrametricDist E] [CharP E p] [NormedField Kb]
    [IsUltrametricDist Kb] [CharP Kb p] [NormedField M1] [IsUltrametricDist M1] [CharP M1 p]
    (F : TriangularFrame p E) (T : E →+* Kb) (hT : ∀ x, ‖T x‖ = ‖x‖) (K1 : Subfield Kb) (f : K1 →+* M1)
    (hf : ∀ x, ‖f x‖ = ‖x‖) (hB1 : ∀ x ∈ F.B, T x ∈ K1) (hP1 : ∀ x ∈ F.P, T x ∈ K1)
    (e' : ℕ) (b : Fin e' → Kb) (hTu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim (fun a => T (F.u a)) b))
    (n : ℕ) (z1 : Fin n → K1) (hz1 : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z1) (hzKb : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun i => (z1 i : Kb)))
    (hzM : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun i => f (z1 i)))
    (Bm : Matrix (Fin F.m) (Fin F.m) M1) (hBd : ∀ a, Bm a a = f ⟨T (F.M a a), hP1 _ (F.diag a).1⟩)
    (hBt : ∀ a l, a < l → Bm a l = 0)
    (happ : ∀ r : ℝ, 1 < r → ∃ N : Matrix (Fin F.m) (Fin F.m) K1, (∀ a, N a a ≠ 0) ∧
      (∀ a l, a < l → N a l = 0) ∧ MatrixDistLe (N.map f) Bm r ∧ MatrixDistLe (N.map K1.subtype) (F.M.map T) r)
    (hwd : IsWound (initialReductions F.M F.I)) :
    IsWound (initialReductions Bm (mapPolynomials F (f.comp ((T.comp F.B.subtype).codRestrict K1 (fun x => hB1 x x.2))))) := by
  haveI : CharP K1 p := (RingHom.charP_iff K1.subtype K1.subtype_injective p).2 inferInstance
  obtain ⟨S, _, _, _, f', g', hf', hg', hcomm, hopbS⟩ :=
    hAmalgOrthoBasis K1 M1 Kb f K1.subtype n z1 (fun x => ⟨hf x, rfl⟩) hz1 hzM hzKb
  have hcz : ∀ x : K1, f' (f x) = g' (x : Kb) := fun x => RingHom.congr_fun hcomm x
  haveI : CharP S p := charP_of_injective_ringHom g'.injective p
  have hT0 : ∀ a, F.M a a ≠ 0 := fun a => (F.diag a).2
  have hTM0 : ∀ a, T (F.M a a) ≠ 0 := fun a => (map_ne_zero T).2 (hT0 a)
  have h1 := (hWoundInvariance.1 E Kb T F.j e' F.m F.u b F.M F.I hT F.opb hTu hT0 F.tri F.deg).1 hwd
  have hopbSg : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun i => g' (z1 i : Kb)) := by
    have : (fun i => f' (f (z1 i))) = fun i => g' (z1 i : Kb) := funext fun i => hcz _
    rw [← this]; exact hopbS
  have h2 := (hWoundInvariance.1 Kb S g' n 0 F.m (fun i => (z1 i : Kb)) Fin.elim0 (F.M.map T)
    (MvPolynomial.map T '' F.I) hg' hzKb (orthoPBasis_sum_elim_empty _ hopbSg) (fun a => by simpa using hTM0 a)
    (fun a l h => by simp [F.tri a l h]) (boundedTotalDegree_image_map F T)).1 h1
  have hIS : MvPolynomial.map g' '' (MvPolynomial.map T '' F.I) =
      MvPolynomial.map (g'.comp T) '' F.I := by
    rw [Set.image_image]; congr 1; funext G; rw [MvPolynomial.map_map]
  rw [hIS] at h2
  have hBm0 : ∀ a, Bm a a ≠ 0 := fun a => by
    rw [hBd]; exact (map_ne_zero f).2 fun h => hTM0 a (congrArg Subtype.val h)
  have hW : MatrixDistLe ((F.M.map T).map g') (Bm.map f') 1 := by
    refine matrixDistLe_one_of_forall_one_lt fun r hr => ?_
    have hr0 : 0 < r := by linarith
    have hr' : 1 < Real.sqrt r := by rw [Real.lt_sqrt (by norm_num)]; simpa using hr
    obtain ⟨N, hNd, hNt, hN1, hN2⟩ := happ (Real.sqrt r) hr'
    have uNf : IsUnit (N.map f).det := isUnit_det_map_of_triangular f N hNd hNt
    have uNs : IsUnit (N.map K1.subtype).det := isUnit_det_map_of_triangular K1.subtype N hNd hNt
    have uB : IsUnit Bm.det := isUnit_det_of_lowerTriangular Bm hBm0 hBt
    have uM : IsUnit (F.M.map T).det := isUnit_det_map_of_triangular T F.M hT0 F.tri
    have w1 := (matrixDistLe_map_iff f' hf' _ _ uNf uB _).2 hN1
    have w2 := (matrixDistLe_map_iff g' hg' _ _ uNs uM _).2 hN2
    have e : (N.map f).map f' = (N.map K1.subtype).map g' := by
      ext a l; simp [hcz]
    rw [e] at w1
    have uNg : IsUnit ((N.map K1.subtype).map g').det :=
      isUnit_det_of_lowerTriangular _ (fun a => by simpa using hNd a) (fun a l h => by simp [hNt a l h])
    have := matrixDistLe_trans (Real.sqrt_nonneg r) (Real.sqrt_nonneg r) uNg (matrixDistLe_symm w2) w1
    rwa [Real.mul_self_sqrt hr0.le] at this
  have hFr1 : IsLowerTriangularWithDiagIn ⊤ (fun a => g' (T (F.M a a))) ((F.M.map T).map g') :=
    ⟨fun a => rfl, fun a l h => by simp [F.tri a l h], fun _ _ => trivial⟩
  have hFr2 : IsLowerTriangularWithDiagIn ⊤ (fun a => g' (T (F.M a a))) (Bm.map f') :=
    ⟨fun a => by simp only [Matrix.map_apply]; rw [hBd, hcz], fun a l h => by simp [hBt a l h],
      fun _ _ => trivial⟩
  have h3 := (hWoundInvariance.2 S n F.m (fun i => f' (f (z1 i))) (fun a => g' (T (F.M a a))) ((F.M.map T).map g')
    (Bm.map f') (MvPolynomial.map (g'.comp T) '' F.I) hopbS
    (fun a => (map_ne_zero g').2 (hTM0 a)) hFr1 hFr2 hW (boundedTotalDegree_image_map F (g'.comp T))).1 h2
  set ψB : F.B →+* M1 := f.comp ((T.comp F.B.subtype).codRestrict K1 (fun x => hB1 x x.2))
  have hc : f'.comp ψB = (g'.comp T).comp F.B.subtype := by
    ext x; exact hcz _
  refine (hWoundInvariance.1 M1 S f' n 0 F.m (fun i => f (z1 i)) Fin.elim0 Bm (mapPolynomials F ψB) hf' hzM
    (orthoPBasis_sum_elim_empty _ hopbS) hBm0 hBt (boundedTotalDegree_mapPolynomials F ψB)).2 ?_
  rw [image_map_mapPolynomials F ψB f' (g'.comp T) hc]
  exact h3

end Desingularization.SemistableReduction.AdditivePolynomials.SubfieldImageRadius
