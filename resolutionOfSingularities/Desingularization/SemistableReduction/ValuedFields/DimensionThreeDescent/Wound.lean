import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.TranscendenceDegreeMap
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.OrthonormalBasisLattice

variable {p : ℕ} [hp : Fact p.Prime]

theorem isWound (hUpperTriangular : ExistsUpperTriangularFrame.{u} p) (hTraceOfWound : traceOfWound.{u} p)
    {E Kb M1 : Type u} [NormedField E] [IsUltrametricDist E] [CharP E p] [NormedField Kb]
    [IsUltrametricDist Kb] [CharP Kb p] [NormedField M1] [IsUltrametricDist M1] [CharP M1 p]
    (F : FramedDatum p E) (T : E →+* Kb) (hT : ∀ x, ‖T x‖ = ‖x‖) (K1 : Subfield Kb) (f : K1 →+* M1)
    (hf : ∀ x, ‖f x‖ = ‖x‖) (hB1 : ∀ x ∈ F.B, T x ∈ K1) (hP1 : ∀ x ∈ F.P, T x ∈ K1)
    (e' : ℕ) (b : Fin e' → Kb) (hTu : IsOrthogonalBasis p (Sum.elim (fun a => T (F.u a)) b))
    (n : ℕ) (z1 : Fin n → K1) (hz1 : IsOrthogonalBasis p z1) (hzKb : IsOrthogonalBasis p (fun i => (z1 i : Kb)))
    (hzM : IsOrthogonalBasis p (fun i => f (z1 i)))
    (Bm : Matrix (Fin F.m) (Fin F.m) M1) (hBd : ∀ a, Bm a a = f ⟨T (F.M a a), hP1 _ (F.diag a).1⟩)
    (hBt : ∀ a l, a < l → Bm a l = 0)
    (happ : ∀ r : ℝ, 1 < r → ∃ N : Matrix (Fin F.m) (Fin F.m) K1, (∀ a, N a a ≠ 0) ∧
      (∀ a l, a < l → N a l = 0) ∧ LiesWithin (N.map f) Bm r ∧ LiesWithin (N.map K1.subtype) (F.M.map T) r)
    (hwd : IsWound (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.reduction F.M F.I)) :
    IsWound (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.reduction Bm (primeIdeal F (f.comp ((T.comp F.B.subtype).codRestrict K1 (fun x => hB1 x x.2))))) := by
  haveI : CharP K1 p := (RingHom.charP_iff K1.subtype K1.subtype_injective p).2 inferInstance
  obtain ⟨S, _, _, _, f', g', hf', hg', hcomm, hopbS⟩ :=
    hUpperTriangular K1 M1 Kb f K1.subtype n z1 (fun x => ⟨hf x, rfl⟩) hz1 hzM hzKb
  have hcz : ∀ x : K1, f' (f x) = g' (x : Kb) := fun x => RingHom.congr_fun hcomm x
  haveI : CharP S p := charP_of_injective_ringHom g'.injective p
  have hT0 : ∀ a, F.M a a ≠ 0 := fun a => (F.diag a).2
  have hTM0 : ∀ a, T (F.M a a) ≠ 0 := fun a => (map_ne_zero T).2 (hT0 a)
  have h1 := (hTraceOfWound.1 E Kb T F.j e' F.m F.u b F.M F.I hT F.opb hTu hT0 F.tri F.deg).1 hwd
  have hopbSg : IsOrthogonalBasis p (fun i => g' (z1 i : Kb)) := by
    have : (fun i => f' (f (z1 i))) = fun i => g' (z1 i : Kb) := funext fun i => hcz _
    rw [← this]; exact hopbS
  have h2 := (hTraceOfWound.1 Kb S g' n 0 F.m (fun i => (z1 i : Kb)) Fin.elim0 (F.M.map T)
    (MvPolynomial.map T '' F.I) hg' hzKb (isOrthonormalBasis_of_isEmpty _ hopbSg) (fun a => by simpa using hTM0 a)
    (fun a l h => by simp [F.tri a l h]) (degree_image F T)).1 h1
  have hIS : MvPolynomial.map g' '' (MvPolynomial.map T '' F.I) =
      MvPolynomial.map (g'.comp T) '' F.I := by
    rw [Set.image_image]; congr 1; funext G; rw [MvPolynomial.map_map]
  rw [hIS] at h2
  have hBm0 : ∀ a, Bm a a ≠ 0 := fun a => by
    rw [hBd]; exact (map_ne_zero f).2 fun h => hTM0 a (congrArg Subtype.val h)
  have hW : LiesWithin ((F.M.map T).map g') (Bm.map f') 1 := by
    refine within_one fun r hr => ?_
    have hr0 : 0 < r := by linarith
    have hr' : 1 < Real.sqrt r := by rw [Real.lt_sqrt (by norm_num)]; simpa using hr
    obtain ⟨N, hNd, hNt, hN1, hN2⟩ := happ (Real.sqrt r) hr'
    have uNf : IsUnit (N.map f).det := isUnit_det_of_basis f N hNd hNt
    have uNs : IsUnit (N.map K1.subtype).det := isUnit_det_of_basis K1.subtype N hNd hNt
    have uB : IsUnit Bm.det := isUnit_det_of_triangular Bm hBm0 hBt
    have uM : IsUnit (F.M.map T).det := isUnit_det_of_basis T F.M hT0 F.tri
    have w1 := (within_map f' hf' _ _ uNf uB _).2 hN1
    have w2 := (within_map g' hg' _ _ uNs uM _).2 hN2
    have e : (N.map f).map f' = (N.map K1.subtype).map g' := by
      ext a l; simp [hcz]
    rw [e] at w1
    have uNg : IsUnit ((N.map K1.subtype).map g').det :=
      isUnit_det_of_triangular _ (fun a => by simpa using hNd a) (fun a l h => by simp [hNt a l h])
    have := within_trans (Real.sqrt_nonneg r) (Real.sqrt_nonneg r) uNg (within_symm w2) w1
    rwa [Real.mul_self_sqrt hr0.le] at this
  have hFr1 : IsFramedIn ⊤ (fun a => g' (T (F.M a a))) ((F.M.map T).map g') :=
    ⟨fun a => rfl, fun a l h => by simp [F.tri a l h], fun _ _ => trivial⟩
  have hFr2 : IsFramedIn ⊤ (fun a => g' (T (F.M a a))) (Bm.map f') :=
    ⟨fun a => by simp only [Matrix.map_apply]; rw [hBd, hcz], fun a l h => by simp [hBt a l h],
      fun _ _ => trivial⟩
  have h3 := (hTraceOfWound.2 S n F.m (fun i => f' (f (z1 i))) (fun a => g' (T (F.M a a))) ((F.M.map T).map g')
    (Bm.map f') (MvPolynomial.map (g'.comp T) '' F.I) hopbS
    (fun a => (map_ne_zero g').2 (hTM0 a)) hFr1 hFr2 hW (degree_image F (g'.comp T))).1 h2
  set ψB : F.B →+* M1 := f.comp ((T.comp F.B.subtype).codRestrict K1 (fun x => hB1 x x.2))
  have hc : f'.comp ψB = (g'.comp T).comp F.B.subtype := by
    ext x; exact hcz _
  refine (hTraceOfWound.1 M1 S f' n 0 F.m (fun i => f (z1 i)) Fin.elim0 Bm (primeIdeal F ψB) hf' hzM
    (isOrthonormalBasis_of_isEmpty _ hopbS) hBm0 hBt (natDegree_of_irreducible F ψB)).2 ?_
  rw [irreducible_map F ψB f' (g'.comp T) hc]
  exact h3

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.OrthonormalBasisLattice
