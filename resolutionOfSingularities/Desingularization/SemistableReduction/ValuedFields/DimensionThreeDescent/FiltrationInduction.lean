import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.MatrixFiltration
open scoped Topology
open MvPolynomial Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.DefectDescent
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.ReducedBasisExtension

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M] (K1 : Subfield M) {m : ℕ}

theorem filtration_induction (himm : ∀ x : M, x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖) (p : ℕ) [Fact p.Prime]
    [CharP M p] (hCone : cone.{u}) (hPairInvariant : IsPairInvariant.{u} p) (hNW : numWindows p K1) (hBasicTower : basicTower.{u})
    (hCharacterExtension : characterExtension.{u}) (hSplitCharacter : splitCharacter.{u} p)
    {j : ℕ} (z : Fin j → K1) (hz1 : IsOrthogonalBasis p z)
    (hz2 : IsOrthogonalBasis p (fun s => (z s : M)))
    (P0 : Subfield M) (perf : ∀ x ∈ P0, ∃ y ∈ P0, y ^ p = x)
    (onto : ∀ ρ : ℝ, 0 ≤ ρ → ∃ x ∈ P0, ‖x‖ = ρ)
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} (htpos : ∀ n, 0 < t n) (ht0 : Tendsto t U (𝓝 0))
    (hUc : ∀ K : ℕ, {n | K ≤ n} ∈ U)
    {KM : Type u} [NormedField KM] [IsUltrametricDist KM] {RM : Subring (ℕ → M)} {πM : RM →+* KM}
    (hcM : CauchyData (fun _ => M) t U KM RM πM) [Algebra (residue M) KM]
    (halgM : ∀ k, algebraMap (residue M) KM k = forwardMap hcM (fun _ => RingHom.id M) (fun _ _ => rfl) k)
    (Mx : Matrix (Fin m) (Fin m) M) (hMt : IsLowerTriangular Mx) (hMd : ∀ a, Mx a a ≠ 0)
    (hMK : ∀ a, Mx a a ∈ K1)
    (I : Set (MvPolynomial (Fin m) M)) (hIK : ∀ P ∈ I, ∀ α, P.coeff α ∈ K1) (hIb : BoundedDegree I)
    (happ : ∀ ρ : ℝ, 1 < ρ → ∃ M' : Matrix (Fin m) (Fin m) M, (∀ a l, M' a l ∈ K1) ∧
      M'.det ≠ 0 ∧ ∀ a l, ‖(M' * Mx⁻¹) a l‖ ≤ ρ ∧ ‖(Mx * M'⁻¹) a l‖ ≤ ρ)
    (Ms : ℕ → Matrix (Fin m) (Fin m) M) (hMsK : ∀ n a l, Ms n a l ∈ K1)
    (hMsd : ∀ n, (Ms n).det ≠ 0)
    (A : Matrix (Fin m) (Fin m) RM) (hA : ∀ n, A.map (evaluation RM n) = Mx * (Ms n)⁻¹)
    (hW : IsWound (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.reduction Mx I)) :
    ∀ (nT : ℕ) (T : Tower (residue M) m nT) (h : Matrix (Fin m) (Fin m) KM), IsUpperTriangular h →
      MemScalarSet (coefficientMap K1 RM πM) h → A.map πM * h ∈ T.image KM →
      ∃ h' : Matrix (Fin m) (Fin m) KM, IsUpperTriangular h' ∧ MemScalarSet (coefficientMap K1 RM πM) h' ∧ A.map πM * h' = 1 := by
  haveI := charP_residueField (E := M) p
  obtain ⟨mo, hmo⟩ := hBasicTower.1 m
  have hJb := bounded_reduction Mx hMt hMd I hIb
  have hk : ∀ k, algebraMap (residue M) KM k ∈ coefficientMap K1 RM πM := fun k => by
    rw [halgM]; exact liftHom_mem_unitBall K1 hcM himm k
  intro nT
  induction nT using Nat.strong_induction_on with
  | _ nT ih =>
  intro T h hUT hS ha'
  rcases Nat.eq_zero_or_pos nT with h0 | hpos
  · subst h0
    exact ⟨h, hUT, hS, filtration_zero_eq_one T ha'⟩
  obtain ⟨c, hcc, hcne, hstab, -⟩ := hCharacterExtension (residue M) m nT T (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.reduction Mx I) mo hmo hpos hJb hW
  obtain ⟨r, e, T', d, α, hr, hre, hAn, hchars, hIm⟩ := hSplitCharacter (residue M) m nT T c hcc hcne
  let χ : Fin r → MvPolynomial (Fin m × Fin m) (residue M) := fun l => T'.ξ (Fin.castAdd e l)
  have hsplit : ∀ (R : Type u) [CommRing R] [Algebra (residue M) R], ∀ g ∈ T.image R,
      aeval (entry g) c = addOne p d α fun l => aeval (entry g) (χ l) :=
    fun R _ _ g hg => (hIm R).2 g hg
  have hxi := generator_mem K1 himm p hCone hPairInvariant hNW z hz1 hz2 P0 perf onto htpos ht0 hUc hcM halgM Mx
    hMt hMd hMK I hIK hIb happ Ms hMsK hMsd A hA T c χ d α hAn hchars hstab hsplit h hS ha'
  set a' := A.map πM * h with ha'def
  let x : Fin (r + e) → KM := Fin.append (fun l => aeval (entry a') (χ l)) (fun _ => 0)
  have hx : ∀ i, x i ∈ coefficientMap K1 RM πM := by
    intro i
    induction i using Fin.addCases with
    | left l => simp only [x, Fin.append_left]; exact hxi l
    | right k => simp only [x, Fin.append_right]; exact (coefficientMap K1 RM πM).zero_mem
  let s := T'.S.map (aeval x)
  have hsT' : s ∈ T'.image KM := ⟨x, rfl⟩
  have hsUT : IsUpperTriangular s := upperTriangular_of_mem_filtration T' x
  have hsS : MemScalarSet (coefficientMap K1 RM πM) s := fun a l => aeval_mem _ hk x hx _
  have hχs : ∀ l, aeval (entry s) (χ l) = aeval (entry a') (χ l) := fun l => by
    simp only [s, χ]; rw [mem_filtration_iff]; simp only [x, Fin.append_left]; rfl
  obtain ⟨g', hg'T', hsg'⟩ := filtration_inv_mem T' hsT'
  have hg'inv : g' = s⁻¹ := (Matrix.inv_eq_right_inv hsg').symm
  have ha'T' : a' ∈ T'.image KM := by rw [(hIm KM).1]; exact ha'
  have ha''T' : a' * s⁻¹ ∈ T'.image KM := by rw [← hg'inv]; exact filtration_mul_mem T' ha'T' hg'T'
  have hsu : IsUnit s.det := by rw [upperTriangular_det hsUT]; exact isUnit_one
  have ha'eq : a' = a' * s⁻¹ * s := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hsu, Matrix.mul_one]
  have hχ0 : ∀ l, aeval (entry (a' * s⁻¹)) (χ l) = 0 := fun l => by
    have h1 : a' * s⁻¹ ∈ T.image KM := by rw [← (hIm KM).1]; exact ha''T'
    have h2 : s ∈ T.image KM := by rw [← (hIm KM).1]; exact hsT'
    have := hchars l KM (a' * s⁻¹) h1 s h2
    rw [← ha'eq, hχs l] at this
    linear_combination -this
  obtain ⟨T'', hT''⟩ := hBasicTower.2.2.1 (residue M) m r e T'
  have ha''T'' : a' * s⁻¹ ∈ T''.image KM := by rw [hT'' KM]; exact ⟨ha''T', hχ0⟩
  have hlt : e < nT := by omega
  refine ih e hlt T'' (h * s⁻¹) (upperTriangular_mul hUT (upperTriangular_inv hsUT)) (mul_mem hS (inv_mem hsUT hsS)) ?_
  rw [← Matrix.mul_assoc]; exact ha''T''

end
end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.DefectDescent
