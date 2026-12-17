import Desingularization.SemistableReduction.WeightedGaussCompletion.RadiusBound
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.SubfieldImageRadius

variable {p : ℕ} [hp : Fact p.Prime]

theorem exists_frame_matrixDistLe_one (hMI : ExistsMaximalImmediateExtension.{u}) (hLimitFrame : ExistsLimitFrameOfSphComplete.{u}) (hAmalgOrthoBasis : AmalgamationPreservesOrthoPBasis.{u} p) (hWoundInvariance : IsWoundInvariance.{u} p)
    (hNW : AdditivePolynomialDistReduction.{u} p) (hD : FrameDescendsFromImmediateExtension.{u} p) (hPB : OrthonormalPBasisTransfer.{u} p)
    (E Kb : Type u) [NormedField E] [IsUltrametricDist E] [CharP E p] [NormedField Kb]
    [IsUltrametricDist Kb] [CompleteSpace Kb] (F : TriangularFrame p E) (T : E →+* Kb) (K'' Kc : Subfield Kb)
    (j e e' : ℕ) (u'' : Fin j → K'') (s : Fin e → Kb) (b : Fin e' → Kb) (θ : Kb) (g : Polynomial Kb)
    (hwd : IsWound (initialReductions F.M F.I)) (hT : ∀ x, ‖T x‖ = ‖x‖) (hsph : Desingularization.AbsorbingWords.SphericallyComplete K'')
    (hP : ∀ x ∈ F.P, T x ∈ K'') (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u'')
    (hus : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim (fun a => (u'' a : Kb)) s))
    (hTu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim (fun a => T (F.u a)) b))
    (hKc : (Kc : Set Kb) = closure ((K'' ⊔ Subfield.closure (Set.range s) : Subfield Kb) : Set Kb))
    (hmon : g.Monic)
    (hco : ∀ i, g.coeff i ∈ K'' ⊔ Subfield.closure (Set.range s) ∧ ‖g.coeff i‖ ≤ 1)
    (hev : g.eval θ = 0) (hder : ‖(Polynomial.derivative g).eval θ‖ = 1)
    (hcl1 : IsClosed ((Kc ⊔ Subfield.closure {θ} : Subfield Kb) : Set Kb))
    (hsep1 : ∀ x ∈ Kc ⊔ Subfield.closure {θ}, IsSeparable Kc x)
    (hB1 : ∀ x ∈ F.B, T x ∈ Kc ⊔ Subfield.closure {θ})
    (happ : ∀ ρ : ℝ, 1 < ρ → ∃ M', IsLowerTriangularWithDiagIn (Kc ⊔ Subfield.closure {θ}) (fun a => T (F.M a a)) M' ∧
      MatrixDistLe M' (F.M.map T) ρ) :
    ∃ M', IsLowerTriangularWithDiagIn (Kc ⊔ Subfield.closure {θ}) (fun a => T (F.M a a)) M' ∧ MatrixDistLe M' (F.M.map T) 1 := by
  haveI : CharP Kb p := charP_of_injective_ringHom T.injective p
  set K1 := Kc ⊔ Subfield.closure {θ} with hK1def
  have hvals := exists_norm_eq_with_pPowRoots F T hT K'' hP
  have hK''c : ∀ x ∈ K'', x ∈ Kc := fun x hx => by
    rw [← SetLike.mem_coe, hKc]; exact subset_closure ((le_sup_left : K'' ≤ K'' ⊔ Subfield.closure (Set.range s)) hx)
  have hsc : ∀ i, s i ∈ Kc := fun i => by
    rw [← SetLike.mem_coe, hKc]
    exact subset_closure ((le_sup_right : Subfield.closure (Set.range s) ≤ K'' ⊔ _) (Subfield.subset_closure ⟨i, rfl⟩))
  have hKc1 : Kc ≤ K1 := le_sup_left
  have hθ1 : θ ∈ K1 := (le_sup_right : Subfield.closure {θ} ≤ K1) (Subfield.subset_closure rfl)
  have hK''1 : K'' ≤ K1 := fun x hx => hKc1 (hK''c x hx)
  have hs1 : ∀ i, s i ∈ K1 := fun i => hKc1 (hsc i)
  have hP1 : ∀ x ∈ F.P, T x ∈ K1 := fun x hx => hK''1 (hP x hx)
  let zS : Fin j ⊕ Fin e → Kc := fun i => ⟨Sum.elim (fun a => (u'' a : Kb)) s i, by
    rcases i with a | a
    · exact hK''c _ (u'' a).2
    · exact hsc a⟩
  obtain ⟨hzS, hG⟩ := hPB.2.2.1 Kb K'' Kc j e u'' s zS hu hus hKc (fun i => rfl)
  let z : Fin (j + e) → Kc := zS ∘ finSumFinEquiv.symm
  have hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z := orthoPBasis_comp_equiv finSumFinEquiv.symm zS hzS
  have hzc : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun i => (z i : Kb)) :=
    orthoPBasis_comp_equiv finSumFinEquiv.symm (Sum.elim (fun a => (u'' a : Kb)) s) hus
  have hz1 := hPB.2.1 Kb Kc K1 (j + e) z hKc1 hz hzc hsep1
  let z1 : Fin (j + e) → K1 := fun i => ⟨z i, hKc1 (z i).2⟩
  have hzS1 : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (z1 ∘ finSumFinEquiv) := orthoPBasis_comp_equiv finSumFinEquiv z1 hz1
  haveI : CharP K1 p := (RingHom.charP_iff K1.subtype K1.subtype_injective p).2 inferInstance
  obtain ⟨M1, _, _, _, hsphM, himm⟩ := hMI K1
  let f : K1 →+* M1 := algebraMap K1 M1
  have hf : ∀ x, ‖f x‖ = ‖x‖ := fun x => norm_algebraMap' M1 x
  haveI : CharP M1 p := charP_of_injective_ringHom f.injective p
  haveI : CompleteSpace M1 := completeSpace_of_sphericallyComplete hsphM
  have hzM := hPB.2.2.2 K1 M1 f (Fin (j + e)) z1 hf hz1 hsphM himm
  have hzSM := hPB.2.2.2 K1 M1 f (Fin j ⊕ Fin e) (z1 ∘ finSumFinEquiv) hf hzS1 hsphM himm
  have hclo := isClosed_range_of_isometry hcl1 hf
  have himmR : ∀ x : M1, x ≠ 0 → ∃ c ∈ f.fieldRange, ‖x - c‖ < ‖x‖ := fun x hx => by
    obtain ⟨c, hc⟩ := himm x hx; exact ⟨f c, ⟨c, rfl⟩, hc⟩
  have hopb' : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim (fun a => f ⟨u'' a, hK''1 (u'' a).2⟩) (fun i => f ⟨s i, hs1 i⟩)) := by
    convert hzSM using 1
    funext i; rcases i with a | a
    · simp [z1, z, zS]
    · simp [z1, z, zS]
  have hK1clo : (K1 : Set Kb) =
      closure ((K'' ⊔ Subfield.closure (insert θ (Set.range s)) : Subfield Kb) : Set Kb) := by
    set X : Subfield Kb := K'' ⊔ Subfield.closure (insert θ (Set.range s))
    have hXK1 : X ≤ K1 := sup_le hK''1 (by
      rw [Subfield.closure_le]; rintro x (rfl | ⟨i, rfl⟩)
      · exact hθ1
      · exact hs1 i)
    apply le_antisymm
    · have : K1 ≤ X.topologicalClosure := by
        refine sup_le ?_ ?_
        · intro x hx
          have hx' : x ∈ closure ((K'' ⊔ Subfield.closure (Set.range s) : Subfield Kb) : Set Kb) := by
            rw [← hKc]; exact hx
          refine closure_mono ?_ hx'
          exact (sup_le_sup_left (Subfield.closure_mono (Set.subset_insert _ _)) K'' :
            K'' ⊔ Subfield.closure (Set.range s) ≤ X)
        · rw [Subfield.closure_le, Set.singleton_subset_iff]
          exact X.le_topologicalClosure ((le_sup_right : Subfield.closure _ ≤ X)
            (Subfield.subset_closure (Set.mem_insert _ _)))
      exact fun x hx => this hx
    · exact closure_minimal hXK1 hcl1
  have hNWin := additiveSystemApprox_fieldRange hNW K'' K1 f hf hclo j e u'' s θ g hK''1 hs1 hθ1 hsph hvals hu hG hopb'
    hmon hco hev hder hK1clo himmR
  choose Mn hMn using fun n : ℕ => happ (radius n) (one_lt_radius n)
  let Nn : ℕ → Matrix (Fin F.m) (Fin F.m) K1 := fun n a l => ⟨Mn n a l, (hMn n).1.2.2 a l⟩
  have hNmap : ∀ n, (Nn n).map K1.subtype = Mn n := fun n => by ext a l; rfl
  have hT0 : ∀ a, F.M a a ≠ 0 := fun a => (F.diag a).2
  have hTM0 : ∀ a, T (F.M a a) ≠ 0 := fun a => (map_ne_zero T).2 (hT0 a)
  have hNdiag : ∀ n a, Nn n a a = ⟨T (F.M a a), hP1 _ (F.diag a).1⟩ := fun n a =>
    Subtype.ext ((hMn n).1.1 a)
  have hNd : ∀ n a, Nn n a a ≠ 0 := fun n a h => hTM0 a (by rw [hNdiag] at h; exact congrArg Subtype.val h)
  have hNt : ∀ n a l, a < l → Nn n a l = 0 := fun n a l h => Subtype.ext ((hMn n).1.2.1 a l h)
  have uM : IsUnit (F.M.map T).det := isUnit_det_map_of_triangular T F.M hT0 F.tri
  have uN : ∀ n, IsUnit (Nn n).det := fun n => isUnit_det_of_lowerTriangular _ (hNd n) (hNt n)
  have uNs : ∀ n, IsUnit ((Nn n).map K1.subtype).det := fun n => isUnit_det_map_of_triangular _ _ (hNd n) (hNt n)
  have uNf : ∀ n, IsUnit ((Nn n).map f).det := fun n => isUnit_det_map_of_triangular _ _ (hNd n) (hNt n)
  let c : Fin F.m → M1 := fun a => f ⟨T (F.M a a), hP1 _ (F.diag a).1⟩
  have hc0 : ∀ a, c a ≠ 0 := fun a => (map_ne_zero f).2 fun h => hTM0 a (congrArg Subtype.val h)
  have hAfr : ∀ n, IsLowerTriangularWithDiagIn ⊤ c ((Nn n).map f) := fun n =>
    ⟨fun a => by simp only [Matrix.map_apply]; rw [hNdiag], fun a l h => by simp [hNt n a l h],
      fun _ _ => trivial⟩
  have hAW : ∀ n n', n ≤ n' → MatrixDistLe ((Nn n).map f) ((Nn n').map f) (radius n * radius n) := by
    intro n n' h
    have w := matrixDistLe_trans (le_of_lt (lt_trans one_pos (one_lt_radius n)))
      (le_of_lt (lt_trans one_pos (one_lt_radius n'))) uM (hMn n).2 (matrixDistLe_symm (hMn n').2)
    rw [← hNmap, ← hNmap] at w
    have w' := (matrixDistLe_map_iff K1.subtype (fun _ => rfl) _ _ (uN n) (uN n') _).1 w
    refine (matrixDistLe_map_iff f hf _ _ (uN n) (uN n') _).2 (matrixDistLe_mono w' ?_)
    exact mul_le_mul_of_nonneg_left (radius_antitone h) (le_of_lt (lt_trans one_pos (one_lt_radius n)))
  obtain ⟨Bm, hBm, hconv⟩ := hLimitFrame M1 F.m c (fun n => (Nn n).map f) (fun n => radius n * radius n) hsphM hc0
    hAfr (fun n n' h => mul_le_mul (radius_antitone h) (radius_antitone h) (le_of_lt (lt_trans one_pos (one_lt_radius _)))
      (le_of_lt (lt_trans one_pos (one_lt_radius _))))
    (fun n => one_le_mul_of_one_le_of_one_le (one_lt_radius n).le (one_lt_radius n).le) exists_radius_mul_self_le hAW
  have hBt : ∀ a l, a < l → Bm a l = 0 := hBm.2.1
  have hBm0 : ∀ a, Bm a a ≠ 0 := fun a => by rw [hBm.1 a]; exact hc0 a
  have uB : IsUnit Bm.det := isUnit_det_of_lowerTriangular Bm hBm0 hBt
  have hlarge : ∀ r : ℝ, 1 < r → ∃ n, MatrixDistLe ((Nn n).map f) Bm r ∧ radius n ≤ r := by
    intro r hr
    obtain ⟨n₀, hn₀⟩ := hconv r hr
    obtain ⟨n₁, hn₁⟩ := exists_radius_le r hr
    exact ⟨max n₀ n₁, hn₀ _ (le_max_left _ _), (radius_antitone (le_max_right _ _)).trans hn₁⟩
  have hwB := isWound_initialReductions_mapPolynomials hAmalgOrthoBasis hWoundInvariance F T hT K1 f hf hB1 hP1 e' b hTu (j + e) z1 hz1 hzc hzM Bm hBm.1 hBt
    (fun r hr => by
      obtain ⟨n, h1, h2⟩ := hlarge r hr
      refine ⟨Nn n, hNd n, hNt n, h1, ?_⟩
      rw [hNmap]; exact matrixDistLe_mono (hMn n).2 h2) hwd
  let ψP : F.P →+* M1 := f.comp ((T.comp F.P.subtype).codRestrict K1 (fun x => hP1 x x.2))
  let ψB : F.B →+* M1 := f.comp ((T.comp F.B.subtype).codRestrict K1 (fun x => hB1 x x.2))
  let F' : TriangularFrame p M1 :=
    { P := ψP.fieldRange
      perf := by
        rintro _ ⟨a, rfl⟩
        obtain ⟨y, hy, hyp⟩ := F.perf a a.2
        exact ⟨ψP ⟨y, hy⟩, RingHom.mem_fieldRange.2 ⟨_, rfl⟩, by
          rw [← map_pow]; congr 1; exact Subtype.ext hyp⟩
      onto := fun r hr => by
        obtain ⟨x, hx, hxr⟩ := F.onto r hr
        refine ⟨ψP ⟨x, hx⟩, RingHom.mem_fieldRange.2 ⟨_, rfl⟩, ?_⟩
        show ‖f _‖ = r
        rw [hf]; show ‖T x‖ = r; rw [hT, hxr]
      j := j + e
      u := fun i => f (z1 i)
      opb := hzM
      B := f.fieldRange
      m := F.m
      M := Bm
      diag := fun a => ⟨RingHom.mem_fieldRange.2 ⟨⟨F.M a a, (F.diag a).1⟩, (hBm.1 a).symm⟩, hBm0 a⟩
      tri := hBt
      I := mapPolynomials F ψB
      rat := fun G hG α => by
        obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.1 (coeff_mem_fieldRange_of_mem_mapPolynomials F ψB G hG α)
        exact RingHom.mem_fieldRange.2 ⟨_, hx⟩
      deg := boundedTotalDegree_mapPolynomials F ψB }
  let z1M : Fin (j + e) → f.fieldRange := fun i => f.rangeRestrictField (z1 i)
  have hz1M : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z1M :=
    isOrthonormalPBasis_map_of_surjective_isometry f.rangeRestrictField f.rangeRestrictField_bijective.2 (fun x => hf x) z1 hz1
  have hclR : IsClosed ((f.fieldRange : Subfield M1) : Set M1) := hclo
  obtain ⟨M'', hM''fr, hM''W⟩ := hD M1 F' f.fieldRange z1M hclR
    (by rintro _ ⟨x, rfl⟩; exact RingHom.mem_fieldRange.2 ⟨_, rfl⟩) le_rfl (fun i => rfl) hz1M himmR
    hNWin hwB (fun r hr => by
      obtain ⟨n, h1, -⟩ := hlarge r hr
      exact ⟨(Nn n).map f, ⟨fun a => ((hAfr n).1 a).trans (hBm.1 a).symm,
        fun a l h => (hAfr n).2.1 a l h, fun a l => RingHom.mem_fieldRange.2 ⟨_, rfl⟩⟩, h1⟩)
  have hent : ∀ a l, ∃ x : K1, f x = M'' a l := fun a l => RingHom.mem_fieldRange.1 (hM''fr.2.2 a l)
  obtain ⟨N'', hN''⟩ : ∃ N : Matrix (Fin F.m) (Fin F.m) K1, ∀ a l, f (N a l) = M'' a l :=
    ⟨fun a l => Classical.choose (hent a l), fun a l => Classical.choose_spec (hent a l)⟩
  have hN''map : N''.map f = M'' := by ext a l; simp [hN'']
  have hN''diag : ∀ a, N'' a a = ⟨T (F.M a a), hP1 _ (F.diag a).1⟩ := fun a =>
    f.injective (by rw [hN'', hM''fr.1 a]; exact hBm.1 a)
  have hN''t : ∀ a l, a < l → N'' a l = 0 := fun a l h =>
    f.injective (by rw [hN'', map_zero]; exact hM''fr.2.1 a l h)
  have hN''d : ∀ a, N'' a a ≠ 0 := fun a h => hTM0 a (by rw [hN''diag] at h; exact congrArg Subtype.val h)
  have uN'' : IsUnit N''.det := isUnit_det_of_lowerTriangular _ hN''d hN''t
  refine ⟨N''.map K1.subtype, ⟨fun a => by simp [hN''diag], fun a l h => by simp [hN''t a l h],
    fun a l => (N'' a l).2⟩, matrixDistLe_one_of_forall_one_lt fun r hr => ?_⟩
  have hr0 : 0 < r := by linarith
  have hr' : 1 < Real.sqrt r := by rw [Real.lt_sqrt (by norm_num)]; simpa using hr
  obtain ⟨n, h1, h2⟩ := hlarge (Real.sqrt r) hr'
  have w1 := matrixDistLe_trans zero_le_one (Real.sqrt_nonneg r) uB hM''W (matrixDistLe_symm h1)
  rw [← hN''map, one_mul] at w1
  have w2 := (matrixDistLe_map_iff f hf N'' (Nn n) uN'' (uN n) _).1 w1
  have w3 := (matrixDistLe_map_iff K1.subtype (fun _ => rfl) N'' (Nn n) uN'' (uN n) _).2 w2
  rw [hNmap] at w3
  have uMn : IsUnit (Mn n).det := by rw [← hNmap]; exact uNs n
  have w4 := matrixDistLe_trans (Real.sqrt_nonneg r) (Real.sqrt_nonneg r) uMn w3 (matrixDistLe_mono (hMn n).2 h2)
  rwa [Real.mul_self_sqrt hr0.le] at w4

end Desingularization.SemistableReduction.AdditivePolynomials.SubfieldImageRadius
