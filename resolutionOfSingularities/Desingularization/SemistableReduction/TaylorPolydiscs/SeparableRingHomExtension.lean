import Desingularization.SemistableReduction.TaylorPolydiscs.NewtonSimpleRootLifting
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.BoundedAtRadius

theorem exists_extend_ringHom_mvPowerSeries_of_isSeparable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {j : ℕ}
    (K : Subfield H) (hK : IsClosed (K : Set H)) (hK1 : ∃ c ∈ K, 0 < ‖c‖ ∧ ‖c‖ < 1)
    (F : IntermediateField K H) [FiniteDimensional K F] [Algebra.IsSeparable K F]
    (φ₀ : K →+* MvPowerSeries (Fin j) H) (hφ₀ : ∀ y, constantCoeff (φ₀ y) = (y : H))
    (hc₀ : ∀ J, Continuous fun y => coeff J (φ₀ y)) :
    ∃ φ : F →+* MvPowerSeries (Fin j) H, (∀ y : K, φ (algebraMap K F y) = φ₀ y) ∧
      (∀ y : F, constantCoeff (φ y) = (y : H)) ∧ ∀ J, Continuous fun y : F => coeff J (φ y) := by
  let _ : Algebra K (MvPowerSeries (Fin j) H) := φ₀.toAlgebra
  have hal : algebraMap K (MvPowerSeries (Fin j) H) = φ₀ := rfl
  let pb : PowerBasis K F := Field.powerBasisOfFiniteOfSeparable K F
  set g := minpoly K pb.gen with hg
  have hsep : g.Separable := Algebra.IsSeparable.isSeparable K pb.gen
  have hcc : (constantCoeff (σ := Fin j) (R := H)).comp φ₀ = K.subtype := by
    ext y; simp [hφ₀]
  have hgH : Polynomial.aeval (pb.gen : H) g = 0 := by
    have := Polynomial.aeval_algHom_apply (IntermediateField.val F) pb.gen g
    rw [minpoly.aeval, map_zero] at this; exact this
  have hgH' : Polynomial.aeval (pb.gen : H) (Polynomial.derivative g) ≠ 0 := by
    have h := hsep.aeval_derivative_ne_zero (minpoly.aeval K pb.gen)
    have := Polynomial.aeval_algHom_apply (IntermediateField.val F) pb.gen (Polynomial.derivative g)
    intro h0; apply h
    rw [show F.val pb.gen = (pb.gen : H) from rfl, h0] at this
    exact (map_eq_zero_iff _ (IntermediateField.val F).injective).mp this.symm
  obtain ⟨Y, hY0, hY⟩ := exists_eval_eq_zero_of_simple_root (g.map φ₀) (pb.gen : H)
    (by rw [Polynomial.map_map, hcc, Polynomial.eval_map]; exact hgH)
    (by rw [Polynomial.derivative_map, Polynomial.map_map, hcc, Polynomial.eval_map]; exact hgH')
  have hYa : Polynomial.aeval Y (minpoly K pb.gen) = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hal]; exact hY
  let φA := pb.lift Y hYa
  refine ⟨φA.toRingHom, fun y => φA.commutes y, ?_, ?_⟩
  · let ψ : F →ₐ[K] H :=
      { (constantCoeff (σ := Fin j) (R := H)).comp φA.toRingHom with
        commutes' := fun c => by
          show constantCoeff (φA (algebraMap K F c)) = _
          rw [φA.commutes, hal, hφ₀]; rfl }
    have hψ : ψ = F.val := pb.algHom_ext (by
      show constantCoeff (φA pb.gen) = _
      rw [pb.lift_gen]; exact hY0)
    intro y; exact DFunLike.congr_fun hψ y
  · intro J
    obtain ⟨c, hcK, hc0, hc1⟩ := hK1
    let _ : NontriviallyNormedField K := NontriviallyNormedField.ofNormNeOne
      ⟨⟨c, hcK⟩, fun h => by simp [Subtype.ext_iff] at h; simp [h] at hc0, ne_of_lt hc1⟩
    have : CompleteSpace K := IsClosed.completeSpace_coe (hs := hK)
    have : ContinuousSMul K F := by
      constructor
      apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
      show Continuous fun p : K × F => ((p.1 : H) * (p.2 : H))
      exact ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp continuous_snd))
    have hcont : ∀ i, Continuous fun y : F => pb.basis.repr y i := fun i =>
      LinearMap.continuous_of_finiteDimensional (pb.basis.coord i)
    have key : ∀ y : F, φA y = ∑ i, φ₀ (pb.basis.repr y i) * Y ^ (i : ℕ) := by
      intro y
      conv_lhs => rw [← pb.basis.sum_repr y]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, map_mul, φA.commutes, hal, pb.basis_eq_pow, map_pow, pb.lift_gen]
    show Continuous fun y : F => coeff J (φA y)
    simp_rw [key, map_sum, coeff_mul]
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun p _ => ?_
    exact ((hc₀ p.1).comp (hcont i)).mul continuous_const

end Desingularization.SemistableReduction.UniversalPolydiscs.BoundedAtRadius
