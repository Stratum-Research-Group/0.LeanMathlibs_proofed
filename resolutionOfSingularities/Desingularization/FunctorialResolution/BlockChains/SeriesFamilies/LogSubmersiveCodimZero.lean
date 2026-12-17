import Desingularization.SemistableReduction.SeriesFamilies.LogSubmersiveCodimZero
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.CodimensionConditions
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.StableBlowupCodimConditions
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.LogSubmersive
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.LogSubmersive.codimLEAt_zero_of_isLogSubmersive (hB : SubalgebraSpectrumProperties k) (hSA : CoeffSpanProperties k) (hDeformationExtension : DeformationExtensionProperties k) (hMonoidMonomialsAreMonomial : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonoidMonomialsAreMonomial k) {j : ℕ}
    {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V) (z : Subalgebra k K) (l : List (LocalPresentation k K))
    (hl : c.IsPresentationWordAt z l) (hpt : IsPoint z) (hπ : Desingularization.LogRegularModels.pullback F.X F.π z ⊆ z) (hkeep : PreservesCoeffs (composeList l).τ (z : Set K))
    (hsc : ∀ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) z, MapsToUnitMultiple (z : Set K) (composeList l).τ m)
    (hsub : IsLogSubmersive (Desingularization.LogRegularModels.pullback F.X F.π) z (composeList l)) : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CodimLEAt c z 0 := by
  classical
  haveI := (composeList l).fin
  obtain ⟨L0, a, hdet⟩ := hsub
  obtain ⟨τ, hτ, -⟩ := hSA.word_hom l
  have hmul : ∀ x y, (composeList l).τ (x * y) = (composeList l).τ x * (composeList l).τ y := by
    intro x y; rw [← hτ, ← hτ, ← hτ, map_mul]
  have hone : (composeList l).τ 1 = 1 := by rw [← hτ, map_one]
  have hzloc : IsLocalSubalgebra z := (hB.pt hpt).1
  have hb : ∀ i : Fin L0.r, ∃ b ∈ L0.Q, b + Pi.single i 1 ∈ L0.Q := fun i =>
    exists_add_mem_of_mem_closure L0.Q _ (by rw [L0.gen]; exact AddSubgroup.mem_top _)
  choose b hbQ hbQ' using hb
  have hmonoQ := hMonoidMonomialsAreMonomial K (Desingularization.LogRegularModels.pullback F.X F.π) z hpt hπ L0
  have hscal : ∀ e ∈ L0.Q, HasCoeffsIn (z : Set K) (C (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial L0.e e)⁻¹ * (composeList l).τ (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial L0.e e)) ∧
      constantCoeff (C (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial L0.e e)⁻¹ * (composeList l).τ (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial L0.e e)) = 1 := by
    intro e he
    obtain ⟨w, hw, hw1, hτm⟩ := hsc _ (hmonoQ e he).1
    have hne : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial L0.e e ≠ 0 := (hmonoQ e he).1.2.1
    rw [hτm, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul]
    exact ⟨hw, hw1⟩
  let Gs0 : (Fin L0.r ⊕ Fin L0.c ⊕ Fin L0.d) → MvPowerSeries (composeList l).σ K :=
    Sum.elim (fun i => C (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial L0.e (b i))⁻¹ * (composeList l).τ (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial L0.e (b i))) (fun _ => 1)
  let H0 : (Fin L0.r ⊕ Fin L0.c ⊕ Fin L0.d) → MvPowerSeries (composeList l).σ K :=
    Sum.elim (fun i => C ((L0.e i : K)⁻¹) * (composeList l).τ (L0.e i))
      (Sum.elim (fun i => (composeList l).τ (L0.y i)) (fun i => (composeList l).τ (L0.W i)))
  have hGs0 : ∀ t, HasCoeffsIn (z : Set K) (Gs0 t) ∧ constantCoeff (Gs0 t) = 1 := by
    intro t
    rcases t with t | t
    · exact hscal _ (hbQ t)
    · exact ⟨hasCoeffsIn_one z, map_one _⟩
  have hyz : ∀ i, L0.y i ∈ z := by
    intro i
    have : L0.y i ∈ Desingularization.LogRegularModels.nonUnits z := by
      rw [L0.maxl]; exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)
    exact this.1
  have hWz : ∀ i, L0.W i ∈ z := fun i => by
    have := L0.res.1 (MvPolynomial.X i) (MvPolynomial.X_ne_zero i)
    rw [MvPolynomial.aeval_X] at this
    exact this.1
  have hGH : ∀ i : Fin L0.r, Gs0 (Sum.inl i) * H0 (Sum.inl i) =
      C (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial L0.e (b i + Pi.single i 1))⁻¹ * (composeList l).τ (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial L0.e (b i + Pi.single i 1)) := by
    intro i
    simp only [Gs0, H0, Sum.elim_inl]
    rw [laurentMonomial_add_single, hmul, mul_inv, map_mul]
    ring
  have hH0 : ∀ t, HasCoeffsIn (z : Set K) (H0 t) := by
    intro t
    rcases t with t | t | t
    · obtain ⟨hinv, hGG⟩ := hSA.coefIn_inv (R := z) (hGs0 (Sum.inl t)).1 (by
        rw [(hGs0 (Sum.inl t)).2]; exact ⟨z.one_mem, one_ne_zero, by simpa using z.one_mem⟩)
      have : H0 (Sum.inl t) = (Gs0 (Sum.inl t))⁻¹ * (Gs0 (Sum.inl t) * H0 (Sum.inl t)) := by
        rw [← mul_assoc, mul_comm ((Gs0 (Sum.inl t))⁻¹), hGG, one_mul]
      rw [this, hGH]
      exact hasCoeffsIn_mul z hinv (hscal _ (hbQ' t)).1
    · exact hkeep _ (hyz t)
    · exact hkeep _ (hWz t)
  let M0 : Matrix (Fin L0.r ⊕ Fin L0.c ⊕ Fin L0.d) (Fin L0.r ⊕ Fin L0.c ⊕ Fin L0.d) K :=
    Matrix.of fun i l' => coeff (Finsupp.single (a l') 1) (H0 i)
  have hdet0 : Desingularization.LogRegularModels.IsUnitIn z M0.det := hdet
  have hrow := exists_isUnitIn_row_of_isUnitIn_det hB z hzloc M0 (fun i l' => hH0 i _) hdet0
  let E : Fin (L0.r + L0.c + L0.d) ≃ (Fin L0.r ⊕ Fin L0.c ⊕ Fin L0.d) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _))
  let n0 : (Fin L0.r ⊕ Fin L0.c ⊕ Fin L0.d) → K :=
    Sum.elim (fun i => Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial L0.e (b i + Pi.single i 1)) (fun _ => 1)
  let u0 : (Fin L0.r ⊕ Fin L0.c ⊕ Fin L0.d) → K := Sum.elim (fun _ => 1) (Sum.elim L0.y L0.W)
  let n0' : (Fin L0.r ⊕ Fin L0.c ⊕ Fin L0.d) → K := Sum.elim (fun i => Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial L0.e (b i)) (fun _ => 1)
  have U1 : HasUnitCoeff z ((composeList l).τ 1) := by rw [hone]; exact hasUnitCoeff_of_constantCoeff_eq_one z (map_one _)
  refine ⟨l, hl, L0.r + L0.c + L0.d, fun i => n0 (E i), fun i => u0 (E i), fun i => n0' (E i), fun _ => 1, ?_, ?_, ?_⟩
  · rw [L0.dim]; simp
  · intro i
    beta_reduce
    generalize E i = t
    rcases t with t | t | t
    · exact ⟨(hmonoQ _ (hbQ' t)).1, (hmonoQ _ (hbQ t)).1, z.one_mem, z.one_mem, U1, U1⟩
    · obtain ⟨l', hl'⟩ := hrow (Sum.inr (Sum.inl t))
      exact ⟨one_mem_mono _ z hπ, one_mem_mono _ z hπ, hyz t, z.one_mem, ⟨_, hl'⟩, U1⟩
    · obtain ⟨l', hl'⟩ := hrow (Sum.inr (Sum.inr t))
      exact ⟨one_mem_mono _ z hπ, one_mem_mono _ z hπ, hWz t, z.one_mem, ⟨_, hl'⟩, U1⟩
  · have hF : (fun i => C (n0 (E i))⁻¹ * (composeList l).τ (n0 (E i) * u0 (E i))) = fun i => Gs0 (E i) * H0 (E i) := by
      funext i
      generalize E i = t
      rcases t with t | t | t
      · rw [hGH]; simp [n0, u0]
      · simp [n0, u0, Gs0, H0]
      · simp [n0, u0, Gs0, H0]
    have hGe : (fun i => C (n0' (E i))⁻¹ * (composeList l).τ (n0' (E i) * 1)) = fun i => Gs0 (E i) := by
      funext i
      generalize E i = t
      rcases t with t | t
      · simp [n0', Gs0]
      · simp [n0', Gs0, hone]
    rw [hF, hGe]
    refine ⟨fun i => ⟨hasCoeffsIn_mul z (hGs0 _).1 (hH0 _), (hGs0 _).1, hasUnitCoeff_of_constantCoeff_eq_one z (hGs0 _).2⟩, ?_⟩
    intro D q hq hu hD
    have hdetE : Desingularization.LogRegularModels.IsUnitIn z (Matrix.det (Matrix.of fun i l' => coeff (Finsupp.single (a (E l')) 1) (H0 (E i)))) := by
      have : (Matrix.of fun i l' => coeff (Finsupp.single (a (E l')) 1) (H0 (E i))) = M0.submatrix E E := rfl
      rw [this, Matrix.det_submatrix_equiv_self]
      exact hdet0
    exact hasUnitCoeff_homogeneousForm_of_isUnitIn_det hB hDeformationExtension z hzloc (fun i => Gs0 (E i)) (fun i => H0 (E i)) (fun i => a (E i))
      (fun i => (hGs0 _).1) (fun i => (hGs0 _).2) (fun i => hH0 _) hdetE D q hq hu hD

end Desingularization.SemistableReduction.BallFamilies.LogSubmersive
