import Desingularization.SemistableReduction.WeightedGaussCompletion.LowerTriangularApproximation
open scoped Topology
open MvPolynomial Filter

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AdditivePolynomials.PivotBasis Desingularization.SemistableReduction.AdditivePolynomials.DescentToLimitSubring

theorem frameDescendsFromImmediateExtension_of_pairInvariance {p : ℕ} [Fact p.Prime] (hUnitriangularTowers : UnitriangularTowersAndMonicTriangularBases.{u}) (hCharVanishingOnStabilizer : ExistsCharacterVanishingOnStabilizer.{u})
    (hExistsCharacterSplitting : ExistsCharacterSplitting.{u} p) (hPairInvariance : ApproxOfEmbeddingPairInvariance.{u} p) : FrameDescendsFromImmediateExtension.{u} p := by
  intro M _ _ _ _ F K1 z hK1c hPK hBK hzu hz himm hNW hW happ
  classical
  have hMt : IsLowerTriangular F.M := F.tri
  have hMd : ∀ a, F.M a a ≠ 0 := fun a => (F.diag a).2
  have hMK : ∀ a, F.M a a ∈ K1 := fun a => hPK (F.diag a).1
  have hIK : ∀ P ∈ F.I, ∀ α, P.coeff α ∈ K1 := fun P hP α => hBK (F.rat P hP α)
  have hz2 : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun s => (z s : M)) := by
    have : (fun s => (z s : M)) = F.u := funext hzu
    rw [this]; exact F.opb
  have happ' : ∀ ρ : ℝ, 1 < ρ → ∃ M' : Matrix (Fin F.m) (Fin F.m) M, (∀ a l, M' a l ∈ K1) ∧
      M'.det ≠ 0 ∧ ∀ a l, ‖(M' * F.M⁻¹) a l‖ ≤ ρ ∧ ‖(F.M * M'⁻¹) a l‖ ≤ ρ := by
    intro ρ hρ
    obtain ⟨M', ⟨hd, htri, hK⟩, hW'⟩ := happ ρ hρ
    exact ⟨M', hK, det_ne_zero_of_isLowerTriangular htri (fun a => by rw [hd]; exact hMd a), hW'⟩
  let t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have htpos : ∀ n, 0 < t n := fun n => by positivity
  let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have ht0 : Tendsto t U (𝓝 0) := tendsto_hyperfilter_zero_of_le_inv_succ (fun n => (htpos n).le) (fun n => le_rfl)
  have hUc : ∀ K : ℕ, {n | K ≤ n} ∈ U := fun K =>
    (Filter.hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le) (Filter.mem_atTop K)
  obtain ⟨KM, nfM, umM, RM, πM, hsurj, hmem, hlim⟩ := existsRescaledUltralimit (fun _ : ℕ => M) t U htpos
  let hcM : IsGrowthUltralimit (fun _ => M) t U KM RM πM := ⟨hmem, hlim, htpos, ht0, hsurj⟩
  letI : Algebra (Desingularization.NonarchimedeanAnalysis.NormResidueField M) KM := (residueFieldLift hcM (fun _ => RingHom.id M) (fun _ _ => rfl)).toAlgebra
  have halgM : ∀ k, algebraMap (Desingularization.NonarchimedeanAnalysis.NormResidueField M) KM k =
      residueFieldLift hcM (fun _ => RingHom.id M) (fun _ _ => rfl) k := fun k => rfl
  choose Ms hMs using fun n => happ (Real.exp (t n))
    (lt_of_eq_of_lt Real.exp_zero.symm (Real.exp_lt_exp.2 (htpos n)))
  have hMsK : ∀ n a l, Ms n a l ∈ K1 := fun n => (hMs n).1.2.2
  have hMsd' : ∀ n a, Ms n a a ≠ 0 := fun n a => by rw [(hMs n).1.1]; exact hMd a
  have hMsd : ∀ n, (Ms n).det ≠ 0 := fun n => det_ne_zero_of_isLowerTriangular (hMs n).1.2.1 (hMsd' n)
  have hAb : ∀ a l n, ‖(F.M * (Ms n)⁻¹) a l‖ ≤ Real.exp (1 * t n) := fun a l n => by
    rw [one_mul]; exact ((hMs n).2 a l).2
  let A : Matrix (Fin F.m) (Fin F.m) RM := fun a l =>
    ofExpBound hcM (fun n => (F.M * (Ms n)⁻¹) a l) 1 (hAb a l)
  have hA : ∀ n, A.map (evalRingHom RM n) = F.M * (Ms n)⁻¹ := fun n => by ext a l; rfl
  have hAUT : ∀ n, IsUnitriangular (F.M * (Ms n)⁻¹) := fun n =>
    isUnitriangular_mul_inv_of_diag_eq hMt (hMs n).1.2.1 (fun a => ((hMs n).1.1 a).symm) (hMsd' n)
  have haUT : IsUnitriangular (A.map πM) := by
    refine ⟨fun a => ?_, fun a l hal => ?_⟩
    · have : A a a = 1 := ext_of_evalRingHom_eq fun n => (hAUT n).1 a
      simp [Matrix.map_apply, this]
    · have : A a l = 0 := ext_of_evalRingHom_eq fun n => (hAUT n).2 a l hal
      simp [Matrix.map_apply, this]
  obtain ⟨nT, T0, hT0⟩ := hUnitriangularTowers.2.1 (Desingularization.NonarchimedeanAnalysis.NormResidueField M) F.m
  have ha0 : A.map πM * 1 ∈ T0.points KM := by rw [Matrix.mul_one, hT0]; exact haUT
  obtain ⟨h', hUT', hS', hinv⟩ := exists_unitriangular_mul_eq_one_of_mem_points K1 himm p existsRescaledUltralimit hPairInvariance hNW hUnitriangularTowers hCharVanishingOnStabilizer hExistsCharacterSplitting z hz hz2
    F.P F.perf F.onto htpos ht0 hUc hcM halgM F.M hMt hMd hMK F.I hIK F.deg happ' Ms hMsK hMsd
    A hA hW nT T0 1 isUnitriangular_one (entriesMem_one _) ha0
  have hS'' := fun a l => (Subring.mem_map).1 (hS' a l)
  choose y hy hyπ using hS''
  let hsR : Matrix (Fin F.m) (Fin F.m) RM := fun a l =>
    if a = l then 1 else if a < l then 0 else y a l
  have hsRe : ∀ a l, hsR a l = if a = l then 1 else if a < l then 0 else y a l := fun a l => rfl
  have hh' : hsR.map πM = h' := by
    ext a l
    rw [Matrix.map_apply, hsRe]
    split_ifs with h1 h2
    · subst h1; rw [map_one, hUT'.1]
    · rw [map_zero, hUT'.2 a l h2]
    · exact hyπ a l
  have hprod : (A * hsR - 1).map πM = 0 := by
    have := map_sub πM.mapMatrix (A * hsR) 1
    rw [map_one, map_mul] at this
    simp only [RingHom.mapMatrix_apply] at this
    rw [this, hh', hinv, sub_self]
  have hev : ∀ a l, ∀ᶠ n in (U : Filter ℕ), ‖(((A * hsR - 1) a l : RM) : ℕ → M) n‖ < 1 := by
    intro a l
    have h0 : πM ((A * hsR - 1) a l) = 0 := congrFun (congrFun hprod a) l
    have hl := hcM.lim ((A * hsR - 1) a l)
    rw [h0, norm_zero] at hl
    filter_upwards [(tendsto_order.1 hl).2 1 one_pos] with n hn
    by_contra hge
    rw [not_lt] at hge
    have := Real.one_le_rpow hge (by have := htpos n; positivity : (0 : ℝ) ≤ 1 / t n)
    linarith
  obtain ⟨n, hn⟩ := (Filter.eventually_all.2 fun a => Filter.eventually_all.2 (hev a)).exists
  let hs : Matrix (Fin F.m) (Fin F.m) M := hsR.map (evalRingHom RM n)
  have hmap : (A * hsR - 1).map (evalRingHom RM n) = F.M * (Ms n)⁻¹ * hs - 1 := by
    have := map_sub (evalRingHom RM n).mapMatrix (A * hsR) 1
    rw [map_one, map_mul] at this
    simp only [RingHom.mapMatrix_apply] at this
    rw [this, hA n]
  have hclose : ∀ a l, ‖(F.M * (Ms n)⁻¹ * hs - 1) a l‖ < 1 := fun a l => by
    rw [← hmap]; exact hn a l
  have hhsUT : IsUnitriangular hs := by
    refine ⟨fun a => ?_, fun a l hal => ?_⟩
    · show evalRingHom RM n (hsR a a) = 1
      rw [hsRe, if_pos rfl, map_one]
    · show evalRingHom RM n (hsR a l) = 0
      rw [hsRe, if_neg hal.ne, if_pos hal, map_zero]
  have hhsK : ∀ a l, hs a l ∈ K1 := fun a l => by
    show evalRingHom RM n (hsR a l) ∈ K1
    rw [hsRe]
    split_ifs
    · rw [map_one]; exact K1.one_mem
    · rw [map_zero]; exact K1.zero_mem
    · exact hy a l n
  exact exists_isLowerTriangularWithDiagIn_matrixDistLe_one K1 F.M (Ms n) hs hMt hMd (hMs n).1 hhsUT hhsK hclose

end Desingularization.SemistableReduction.AdditivePolynomials
