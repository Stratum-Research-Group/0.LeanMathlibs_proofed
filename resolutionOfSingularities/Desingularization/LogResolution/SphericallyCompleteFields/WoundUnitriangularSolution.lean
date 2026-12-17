import Desingularization.LogResolution.SphericallyCompleteFields.FrameReductionUnitriangular
open scoped Topology
open MvPolynomial Filter

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.LiftedCoefficientDescent
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AdditivePolynomials.PivotBasis

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M] (K1 : Subfield M) {m : ℕ}

theorem exists_isLowerUnitriangular_mul_eq_one_of_isWound (himm : ∀ x : M, x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖) (p : ℕ) [Fact p.Prime]
    [CharP M p] (hCone : RescaledUltralimitExists.{u}) (hPairInvariance : ApproxOfEmbeddingPairInvariant.{u} p) (hNW : DistLtOneOfAdditiveSystem p K1) (hUnitriangularTowers : UnipotentTowerIntegralBasisProperties.{u})
    (hCharVanishingOnStabilizer : ExistsIntegralCharacterVanishingOnStabilizer.{u}) (hExistsCharacterSplitting : CharacterSplitsAnisotropically.{u} p)
    {j : ℕ} (z : Fin j → K1) (hz1 : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z)
    (hz2 : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun s => (z s : M)))
    (P0 : Subfield M) (perf : ∀ x ∈ P0, ∃ y ∈ P0, y ^ p = x)
    (onto : ∀ ρ : ℝ, 0 ≤ ρ → ∃ x ∈ P0, ‖x‖ = ρ)
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} (htpos : ∀ n, 0 < t n) (ht0 : Tendsto t U (𝓝 0))
    (hUc : ∀ K : ℕ, {n | K ≤ n} ∈ U)
    {KM : Type u} [NormedField KM] [IsUltrametricDist KM] {RM : Subring (ℕ → M)} {πM : RM →+* KM}
    (hcM : ScaledUltralimitData (fun _ => M) t U KM RM πM) [Algebra (Desingularization.NonarchimedeanAnalysis.NormResidueField M) KM]
    (halgM : ∀ k, algebraMap (Desingularization.NonarchimedeanAnalysis.NormResidueField M) KM k = residueFieldHom hcM (fun _ => RingHom.id M) (fun _ _ => rfl) k)
    (Mx : Matrix (Fin m) (Fin m) M) (hMt : IsLowerTriangular Mx) (hMd : ∀ a, Mx a a ≠ 0)
    (hMK : ∀ a, Mx a a ∈ K1)
    (I : Set (MvPolynomial (Fin m) M)) (hIK : ∀ P ∈ I, ∀ α, P.coeff α ∈ K1) (hIb : TotalDegreeBounded I)
    (happ : ∀ ρ : ℝ, 1 < ρ → ∃ M' : Matrix (Fin m) (Fin m) M, (∀ a l, M' a l ∈ K1) ∧
      M'.det ≠ 0 ∧ ∀ a l, ‖(M' * Mx⁻¹) a l‖ ≤ ρ ∧ ‖(Mx * M'⁻¹) a l‖ ≤ ρ)
    (Ms : ℕ → Matrix (Fin m) (Fin m) M) (hMsK : ∀ n a l, Ms n a l ∈ K1)
    (hMsd : ∀ n, (Ms n).det ≠ 0)
    (A : Matrix (Fin m) (Fin m) RM) (hA : ∀ n, A.map (evalRingHom RM n) = Mx * (Ms n)⁻¹)
    (hW : IsWound (frameReduction Mx I)) :
    ∀ (nT : ℕ) (T : UnipotentCoordinateTower (Desingularization.NonarchimedeanAnalysis.NormResidueField M) m nT) (h : Matrix (Fin m) (Fin m) KM), IsLowerUnitriangular h →
      EntriesMemSubring (limitSubringOfSubfield K1 RM πM) h → A.map πM * h ∈ T.points KM →
      ∃ h' : Matrix (Fin m) (Fin m) KM, IsLowerUnitriangular h' ∧ EntriesMemSubring (limitSubringOfSubfield K1 RM πM) h' ∧ A.map πM * h' = 1 := by
  haveI := charP_normResidueField (E := M) p
  obtain ⟨mo, hmo⟩ := hUnitriangularTowers.1 m
  have hJb := totalDegreeBounded_frameReduction Mx hMt hMd I hIb
  have hk : ∀ k, algebraMap (Desingularization.NonarchimedeanAnalysis.NormResidueField M) KM k ∈ limitSubringOfSubfield K1 RM πM := fun k => by
    rw [halgM]; exact residueFieldHom_id_mem_limitSubringOfSubfield K1 hcM himm k
  intro nT
  induction nT using Nat.strong_induction_on with
  | _ nT ih =>
  intro T h hUT hS ha'
  rcases Nat.eq_zero_or_pos nT with h0 | hpos
  · subst h0
    exact ⟨h, hUT, hS, eq_one_of_mem_points_of_zero_coords T ha'⟩
  obtain ⟨c, hcc, hcne, hstab, -⟩ := hCharVanishingOnStabilizer (Desingularization.NonarchimedeanAnalysis.NormResidueField M) m nT T (frameReduction Mx I) mo hmo hpos hJb hW
  obtain ⟨r, e, T', d, α, hr, hre, hAn, hchars, hIm⟩ := hExistsCharacterSplitting (Desingularization.NonarchimedeanAnalysis.NormResidueField M) m nT T c hcc hcne
  let χ : Fin r → MvPolynomial (Fin m × Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField M) := fun l => T'.ξ (Fin.castAdd e l)
  have hsplit : ∀ (R : Type u) [CommRing R] [Algebra (Desingularization.NonarchimedeanAnalysis.NormResidueField M) R], ∀ g ∈ T.points R,
      aeval (entries g) c = evalAdditivePolynomial p d α fun l => aeval (entries g) (χ l) :=
    fun R _ _ g hg => (hIm R).2 g hg
  have hxi := aeval_character_mem_limitSubringOfSubfield K1 himm p hCone hPairInvariance hNW z hz1 hz2 P0 perf onto htpos ht0 hUc hcM halgM Mx
    hMt hMd hMK I hIK hIb happ Ms hMsK hMsd A hA T c χ d α hAn hchars hstab hsplit h hS ha'
  set a' := A.map πM * h with ha'def
  let x : Fin (r + e) → KM := Fin.append (fun l => aeval (entries a') (χ l)) (fun _ => 0)
  have hx : ∀ i, x i ∈ limitSubringOfSubfield K1 RM πM := by
    intro i
    induction i using Fin.addCases with
    | left l => simp only [x, Fin.append_left]; exact hxi l
    | right k => simp only [x, Fin.append_right]; exact (limitSubringOfSubfield K1 RM πM).zero_mem
  let s := T'.S.map (aeval x)
  have hsT' : s ∈ T'.points KM := ⟨x, rfl⟩
  have hsUT : IsLowerUnitriangular s := isLowerUnitriangular_matrix_map_aeval T' x
  have hsS : EntriesMemSubring (limitSubringOfSubfield K1 RM πM) s := fun a l => aeval_mem_subring _ hk x hx _
  have hχs : ∀ l, aeval (entries s) (χ l) = aeval (entries a') (χ l) := fun l => by
    simp only [s, χ]; rw [coord_aeval_entries_matrix_map]; simp only [x, Fin.append_left]; rfl
  obtain ⟨g', hg'T', hsg'⟩ := exists_mul_eq_one_of_mem_points T' hsT'
  have hg'inv : g' = s⁻¹ := (Matrix.inv_eq_right_inv hsg').symm
  have ha'T' : a' ∈ T'.points KM := by rw [(hIm KM).1]; exact ha'
  have ha''T' : a' * s⁻¹ ∈ T'.points KM := by rw [← hg'inv]; exact mul_mem_points T' ha'T' hg'T'
  have hsu : IsUnit s.det := by rw [det_eq_one_of_isLowerUnitriangular hsUT]; exact isUnit_one
  have ha'eq : a' = a' * s⁻¹ * s := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hsu, Matrix.mul_one]
  have hχ0 : ∀ l, aeval (entries (a' * s⁻¹)) (χ l) = 0 := fun l => by
    have h1 : a' * s⁻¹ ∈ T.points KM := by rw [← (hIm KM).1]; exact ha''T'
    have h2 : s ∈ T.points KM := by rw [← (hIm KM).1]; exact hsT'
    have := hchars l KM (a' * s⁻¹) h1 s h2
    rw [← ha'eq, hχs l] at this
    linear_combination -this
  obtain ⟨T'', hT''⟩ := hUnitriangularTowers.2.2.1 (Desingularization.NonarchimedeanAnalysis.NormResidueField M) m r e T'
  have ha''T'' : a' * s⁻¹ ∈ T''.points KM := by rw [hT'' KM]; exact ⟨ha''T', hχ0⟩
  have hlt : e < nT := by omega
  refine ih e hlt T'' (h * s⁻¹) (isLowerUnitriangular_mul hUT (isLowerUnitriangular_inv hsUT)) (entriesMemSubring_mul hS (entriesMemSubring_inv hsUT hsS)) ?_
  rw [← Matrix.mul_assoc]; exact ha''T''

end
end Desingularization.LogResolution.AdditivePolynomials.LiftedCoefficientDescent
