import Desingularization.SemistableReduction.LevelSubgroups.BasisChangeNontrivial
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.DerivationMatrixKernel

open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition MvPolynomial

lemma charP_residueField {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [Fact p.Prime] [CharP P p]
    (K' : Subfield P) : CharP (Desingularization.NonarchimedeanAnalysis.NormResidueField K') p := by
  refine (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 ?_
  have h : (p : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers K') = 0 := by
    apply Subtype.ext; apply Subtype.ext
    simp
  rw [← map_natCast (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers K')) p, h, map_zero]

section
variable {κ : Type u} [Field κ] {M m : ℕ}

noncomputable def genericMatrix (M : ℕ) (κ : Type u) [Field κ] : Matrix (Fin M) (Fin M) (MvPolynomial (Fin M × Fin M) κ) :=
  Matrix.of fun a b => X (a, b)

lemma aeval_coeffPairing_genericMatrix (ψ : Matrix (Fin M) (Fin M) (PowerSeries κ)) (l : (Fin M →₀ ℕ) →₀ κ)
    (G : MvPolynomial (Fin M) κ) :
    aeval (R := κ) (fun z : Fin M × Fin M => ψ z.1 z.2)
      (coeffPairing (C (σ := Fin M × Fin M)) l (UnipotentFrames.linearSubst (genericMatrix M κ) (map (C (σ := Fin M × Fin M)) G))) =
      coeffPairing PowerSeries.C l (UnipotentFrames.linearSubst ψ (map PowerSeries.C G)) := by
  set f : MvPolynomial (Fin M × Fin M) κ →+* PowerSeries κ :=
    (aeval (R := κ) (fun z : Fin M × Fin M => ψ z.1 z.2)).toRingHom
  have hfC : f.comp (C (σ := Fin M × Fin M)) = PowerSeries.C := RingHom.ext fun c => by
    simp [f, PowerSeries.algebraMap_eq]
  have hXg : (genericMatrix M κ).map f = ψ := by ext a b; simp [f, genericMatrix]
  have hG : map f (UnipotentFrames.linearSubst (genericMatrix M κ) (map (C (σ := Fin M × Fin M)) G)) = UnipotentFrames.linearSubst ψ (map PowerSeries.C G) := by
    rw [map_linearSubst, map_map, hfC, hXg]
  show f (coeffPairing C l _) = _
  rw [coeffPairing, coeffPairing, map_finsuppSum, ← hG]
  refine Finsupp.sum_congr fun β _ => ?_
  rw [map_mul, coeff_map, ← hfC, RingHom.comp_apply]

end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : FrameSetting k p η j} (B : FormalGaFlow U)

lemma not_isWound_boundedRelations (hR : TriangularSubstActsOnEchelonBasis.{u}) (N : ℕ)
    (hN : ∀ (m : ℕ) (σ : Matrix (Fin m) (Fin m) (MvPolynomial (Fin U.M × Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')))
      (J : Set (MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K'))),
      let s : Matrix (Fin m) (Fin m) (PowerSeries (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')) :=
        σ.map (aeval fun z => reducedDerivationMatrix B z.1 z.2)
      UnipotentFrames.BoundedTotalDegree J → UnipotentFrames.StabilizesSpan (PowerSeries.C : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K' →+* PowerSeries (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')) J s →
        s.map (PowerSeries.coeff 0) = 1 → s ≠ 1 →
        (∀ a l n, PowerSeries.coeff n (s a l) ≠ 0 → p ^ N ∣ n) → ¬ UnipotentFrames.IsWound J)
    (hι : ∀ o : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K', ∃ y ∈ kernelSubring B N, ‖integersSubtype U.K' o - y‖ < 1)
    (F : WeightEchelonBasis U.I (reducedKernelSubalgebra B N hι)) : ¬ UnipotentFrames.IsWound F.boundedRelations := by
  obtain ⟨l, hl⟩ := hR (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') U.M U.I (reducedKernelSubalgebra B N hι) F (mem_reducedKernelSubalgebra_of_mem_residueIdeal B N hι)
  obtain ⟨hTri, hdiag, hmem, hstab⟩ := hl (PowerSeries (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')) PowerSeries.C PowerSeries.C (reducedDerivationMatrix B)
    (fun a b h => (isUnitriangular_reducedDerivationMatrix B).2 a b h) (fun G hG => linearSubst_mem_map_residueIdeal B G hG)
    (fun i => linearSubst_mem_span_reducedKernelSubalgebra B N hι (F.y i) (F.mem i))
  set Θ : Matrix (Fin F.m) (Fin F.m) (PowerSeries (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')) :=
    Matrix.of fun i i' => coeffPairing PowerSeries.C (l i') (UnipotentFrames.linearSubst (reducedDerivationMatrix B) (map PowerSeries.C (F.y i)))
  let σ : Matrix (Fin F.m) (Fin F.m) (MvPolynomial (Fin U.M × Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')) :=
    Matrix.of fun i i' => coeffPairing C (l i') (UnipotentFrames.linearSubst (genericMatrix U.M (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')) (map C (F.y i)))
  have hs : σ.map (aeval fun z => reducedDerivationMatrix B z.1 z.2) = Θ := by
    refine Matrix.ext fun i i' => ?_
    simp only [σ, Θ, Matrix.map_apply, Matrix.of_apply]
    exact aeval_coeffPairing_genericMatrix (reducedDerivationMatrix B) (l i') (F.y i)
  have h := hN F.m σ F.boundedRelations
  simp only at h
  rw [hs] at h
  have hUT : UnipotentFrames.IsUnitriangular Θ := by
    refine ⟨fun i => ?_, fun a b hab => hTri a b hab⟩
    rw [hdiag i]
    exact Finset.prod_eq_one fun a _ => by rw [(isUnitriangular_reducedDerivationMatrix B).1 a, one_pow]
  exact h ⟨F.N₂, fun Q hQ => hQ.1⟩ ⟨hUT, hstab⟩ (basisChangeMatrix_map_coeff_zero B N hι F Θ hmem)
    (basisChangeMatrix_ne_one B N hι F Θ hmem) (fun a b n hn => prime_pow_dvd_of_coeff_basisChangeMatrix_ne_zero B N hι F Θ hmem a b n hn)

end

end Desingularization.SemistableReduction.AnalyticFrames.DerivationMatrixKernel
