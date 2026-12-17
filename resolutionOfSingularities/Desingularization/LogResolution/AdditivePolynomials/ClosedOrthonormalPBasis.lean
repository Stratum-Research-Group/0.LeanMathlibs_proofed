import Desingularization.LogResolution.AdditivePolynomials.NormedSubfield
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.DeckExistence
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K P : Type u} [Field K] [Algebra k K]
  [NormedField P] [IsUltrametricDist P] [Algebra k P] [CompleteSpace P] [CharP P p]
  {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} (Y : DescentLevel p η t j hj .top)
  (hT1 : ∀ (h : Y.S.M) (x : Y.KKj), (x : P) = η h → Y.tayj x = Y.S.Φ h)
  (hT2 : ∀ h : Y.S.M, η h ∈ Y.KKj)
  (hT3 : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (Y.tayj x))
include hT1 hT2 hT3

lemma map_extendBaseByZero (g : P ≃+* P) (a : Fin j → P) :
    (fun i => g (extendBaseByZero hj a i)) = extendBaseByZero hj fun m => g (a m) := by
  funext i; unfold extendBaseByZero; split_ifs <;> simp

theorem exists_closed_intermediateField_isOrthonormalPBasis (hFB : Desingularization.NonarchimedeanAnalysis.OrthoPBasisPreservedBySeparableAdjoin.{u} p) (hUE : FiberSystems.IsometryExtends.{u}) (hFZ : Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u})
    (hFiberPreserving : IsometriesPermuteFibers Y.S hj) (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (baseMap Y.S hj)))
    (hontoKj : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ Y.Kj, ‖x‖ = r)
    {a' : Fin j → P} (hsb : SameBlock Y.S hj 0 a') :
    ∃ H : IntermediateField Y.KKj P, IsClosed (H : Set P) ∧ (∀ m, a' m ∈ H) ∧
      Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p fun m => algebraMap Y.KKj H (Y.εj m) := by
  classical
  have hbig := Y.T.big
  have : IsAlgClosed P := hbig.ac
  set E := Y.KKj with hEdef
  have hEc : IsClosed (E : Set P) := Y.KKj_closed
  have honto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ E, ‖x‖ = r := fun r hr => by
    obtain ⟨x, hx, hx'⟩ := hontoKj r hr; exact ⟨x, Y.Kj_le hx, hx'⟩
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.infinite_residueField_of_isLargeValuedField hbig
  have hcoef : ∀ h I, coeff I (Y.S.Φ h) ∈ E := coeff_seriesMap_mem_completedField Y
  have hβb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (baseMap Y.S hj m) := fun m => hasBoundedCoeffs_fiberCoeff_seriesMap Y.S hj _ 0
  have ha' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' := hsb.1.2.1
  have hsep : ∀ m, IsSeparable E (a' m) := isSeparable_of_evalTsum_eq_evalTsum_zero hFZ hbig.onto E hEc honto (baseMap Y.S hj) hβb
    (fun m I => hcoef _ _) hJ ha' (fun m => (hsb.1.2.2 m).symm)
  set L := IntermediateField.adjoin E (Set.range a') with hLdef
  have hLfd : FiniteDimensional E L := IntermediateField.finiteDimensional_adjoin
    (by rintro _ ⟨m, rfl⟩; exact (hsep m).isIntegral)
  have hLc : IsClosed (L : Set P) := by
    have : CompleteSpace E := hEc.completeSpace_coe
    let _ := nontriviallyNormedFieldSubfield E honto
    let _ := normedAlgebraSubfield E
    exact isClosed_of_finiteDimensional L
  have hLsep : ∀ x ∈ L, IsSeparable E x := by
    have : Algebra.IsSeparable E L :=
      (IntermediateField.isSeparable_adjoin_iff_isSeparable E P).2 (by rintro _ ⟨m, rfl⟩; exact hsep m)
    exact fun x hx => mem_separableClosure_iff.1 (le_separableClosure E P L hx)
  have haL : ∀ m, a' m ∈ L := fun m => IntermediateField.subset_adjoin _ _ ⟨m, rfl⟩
  have hEL : ∀ x ∈ E, x ∈ L := fun x hx => L.algebraMap_mem ⟨x, hx⟩
  obtain ⟨d, h', A, γ, hγ1, hX, hY1⟩ := exists_frame_of_coeffField_norm_surjective Y hT1 hT2 hT3 hontoKj
  set zz : (Fin j → P) → Fin d → P :=
    fun a b => ∑ l, (A b l : P) * Desingularization.NonarchimedeanAnalysis.evalTsum (extendBaseByZero hj a) (Y.S.Φ (h' l)) with hzzdef
  have hcoordL : ∀ i, extendBaseByZero hj a' i ∈ L := fun i => by
    unfold extendBaseByZero; split_ifs
    · exact haL _
    · exact zero_mem L
  have hzzL : ∀ b, zz a' b ∈ L := fun b =>
    sum_mem fun l _ => mul_mem (hEL _ (Y.Kj_le (A b l).2))
      (evalTsum_mem_of_isClosed L hLc hcoordL fun I => hEL _ (hcoef _ I))
  have hzz1 : ∀ b, ‖zz a' b‖ ≤ 1 := fun b => by
    obtain ⟨e, Ψ, hO, hΨ⟩ := Y.Hj_over
    refine (norm_sum_evalTsum_le_supNorm_of_sameBlock Y.S hj hsb (fun l => (A b l : P)) h').trans ?_
    rw [supNorm_sum_smul_restrictToFiber_eq_expansion Y.S Y.Hj e Ψ hO hΨ]
    exact hY1 b
  obtain ⟨lam, hlamE, hlam⟩ := honto (max ‖a'‖ (1 / 2)) (le_max_of_le_right (by norm_num))
  have hlam0 : lam ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hlam
    have : (1 / 2 : ℝ) ≤ max ‖a'‖ (1 / 2) := le_max_right _ _
    linarith
  have hlamL : lam ∈ L := hEL _ hlamE
  set z : Fin (d + j) → P := Fin.append (zz a') (fun m => a' m / lam) with hzdef
  have hzsep : ∀ i, IsSeparable E (z i) ∧ ‖z i‖ ≤ 1 := by
    intro i
    refine Fin.addCases (fun b => ?_) (fun m => ?_) i
    · rw [hzdef, Fin.append_left]; exact ⟨hLsep _ (hzzL b), hzz1 b⟩
    · rw [hzdef, Fin.append_right]
      refine ⟨hLsep _ (div_mem (haL m) hlamL), ?_⟩
      rw [norm_div, hlam, div_le_one (lt_of_lt_of_le (by norm_num) (le_max_right _ _))]
      exact (norm_le_pi_norm a' m).trans (le_max_left _ _)
  have hsmall : Cardinal.mk E < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P) := by
    have hle : (E : Set P) ⊆ (Y.T.KK : Set P) := by
      intro x hx; rw [Y.KK_eq]; exact (le_sup_left : E ≤ E ⊔ η.fieldRange.toSubfield) hx
    exact lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hle) Y.T.small.1
  have hg : ∀ g : P ≃ₐ[E] P, (∀ i, ‖g (z i) - z i‖ < 1) → ∀ i, g (z i) = z i := by
    intro g hgz
    obtain ⟨g', hg'iso, hg'L⟩ := exists_isometric_ringEquiv_eq_on_finiteDimensional hUE ⟨hbig.ac, hbig.sph, hbig.onto⟩ E hEc honto hsmall
      Y.T.small.2 L g
    have hfixE : ∀ x ∈ E, g' x = x := fun x hx => by
      rw [hg'L x (hEL x hx)]; exact g.commutes ⟨x, hx⟩
    have hfix : ∀ h I, g' (coeff I (Y.S.Φ h)) = coeff I (Y.S.Φ h) := fun h I => hfixE _ (hcoef h I)
    set a'' : Fin j → P := fun i => g' (a' i) with ha''
    have hsb'' := sameBlock_zero_map Y.S hj g' hg'iso hfix hsb
    have hmapΦ : ∀ h, map (g' : P →+* P) (Y.S.Φ h) = Y.S.Φ h := fun h => by
      ext I; rw [coeff_map]; exact hfix h I
    have hzz'' : ∀ b, g (zz a' b) = zz a'' b := fun b => by
      rw [← hg'L _ (hzzL b), hzzdef]
      simp only [map_sum, map_mul, hfixE _ (Y.Kj_le (A _ _).2)]
      refine Finset.sum_congr rfl fun l _ => ?_
      congr 1
      have := PointwiseOrthonormalFrame.evalTsum_map (g' : P →+* P) hg'iso (norm_extendBaseByZero_lt_one hj ha') (hasBoundedCoeffs_seriesMap Y.S (h' l))
      rw [hmapΦ] at this
      refine this.symm.trans ?_
      congr 1
      exact map_extendBaseByZero Y hT1 hT2 hT3 g' a'
    have hclose : ∀ b, ‖zz a'' b - zz a' b‖ < 1 := fun b => by
      rw [← hzz'' b]
      have := hgz (Fin.castAdd j b)
      rwa [hzdef, Fin.append_left] at this
    have heq : a' = a'' := sameBlock_partner_eq_of_frame_values_close Y hbig hFiberPreserving h' A γ hγ1 hX hsb hsb'' hclose
    intro i
    refine Fin.addCases (fun b => ?_) (fun m => ?_) i
    · rw [hzdef, Fin.append_left, hzz'' b, ← heq]
    · rw [hzdef, Fin.append_right, ← hg'L _ (div_mem (haL m) hlamL), map_div₀, hfixE lam hlamE]
      congr 1
      exact (congrFun heq m).symm
  have : CompleteSpace E := hEc.completeSpace_coe
  let _ := normedAlgebraSubfield E
  have hOrthonormalPBasis := hFB E P n (d + j) Y.εj z Y.opbKj hzsep hg
  have hHfd : FiniteDimensional E (IntermediateField.adjoin E (Set.range z)) :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact (hzsep i).1.isIntegral)
  have hHc : IsClosed ((IntermediateField.adjoin E (Set.range z) : IntermediateField E P) : Set P) := by
    let _ := nontriviallyNormedFieldSubfield E honto
    exact isClosed_of_finiteDimensional _
  refine ⟨IntermediateField.adjoin E (Set.range z), hHc, fun m => ?_, hOrthonormalPBasis⟩
  have h1 : a' m / lam ∈ IntermediateField.adjoin E (Set.range z) :=
    IntermediateField.subset_adjoin _ _ ⟨Fin.natAdd d m, by rw [hzdef, Fin.append_right]⟩
  have h2 : lam ∈ IntermediateField.adjoin E (Set.range z) :=
    (IntermediateField.adjoin E (Set.range z)).algebraMap_mem ⟨lam, hlamE⟩
  have := mul_mem h2 h1
  rwa [mul_div_cancel₀ _ hlam0] at this

end
end Desingularization.LogResolution.AnalyticFrames.DeckExistence
