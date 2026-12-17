import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.TwistedCoefficientApproximation
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CorrectionMatrix

open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition MvPolynomial

lemma charP_residueField {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [Fact p.Prime] [CharP P p]
    (K' : Subfield P) : CharP (residue K') p := by
  refine (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 ?_
  have h : (p : stalk K') = 0 := by
    apply Subtype.ext; apply Subtype.ext
    simp
  rw [← map_natCast (IsLocalRing.residue (stalk K')) p, h, map_zero]

section
variable {κ : Type u} [Field κ] {M m : ℕ}

noncomputable def seriesGenerator (M : ℕ) (κ : Type u) [Field κ] : Matrix (Fin M) (Fin M) (MvPolynomial (Fin M × Fin M) κ) :=
  Matrix.of fun a b => X (a, b)

lemma aeval_pair (ψ : Matrix (Fin M) (Fin M) (PowerSeries κ)) (l : (Fin M →₀ ℕ) →₀ κ)
    (G : MvPolynomial (Fin M) κ) :
    aeval (R := κ) (fun z : Fin M × Fin M => ψ z.1 z.2)
      (pairing (C (σ := Fin M × Fin M)) l (DimensionThree.substitution (seriesGenerator M κ) (map (C (σ := Fin M × Fin M)) G))) =
      pairing PowerSeries.C l (DimensionThree.substitution ψ (map PowerSeries.C G)) := by
  set f : MvPolynomial (Fin M × Fin M) κ →+* PowerSeries κ :=
    (aeval (R := κ) (fun z : Fin M × Fin M => ψ z.1 z.2)).toRingHom
  have hfC : f.comp (C (σ := Fin M × Fin M)) = PowerSeries.C := RingHom.ext fun c => by
    simp [f, PowerSeries.algebraMap_eq]
  have hXg : (seriesGenerator M κ).map f = ψ := by ext a b; simp [f, seriesGenerator]
  have hG : map f (DimensionThree.substitution (seriesGenerator M κ) (map (C (σ := Fin M × Fin M)) G)) = DimensionThree.substitution ψ (map PowerSeries.C G) := by
    rw [map_substitution, map_map, hfC, hXg]
  show f (pairing C l _) = _
  rw [pairing, pairing, map_finsuppSum, ← hG]
  refine Finsupp.sum_congr fun β _ => ?_
  rw [map_mul, coeff_map, ← hfC, RingHom.comp_apply]

end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : UnitData k p η j} (B : EquivariantData U)

lemma not_isWound (hR : CoordinateRepresentation.{u}) (N : ℕ)
    (hN : ∀ (m : ℕ) (σ : Matrix (Fin m) (Fin m) (MvPolynomial (Fin U.M × Fin U.M) (residue U.K')))
      (J : Set (MvPolynomial (Fin m) (residue U.K'))),
      let s : Matrix (Fin m) (Fin m) (PowerSeries (residue U.K')) :=
        σ.map (aeval fun z => residueSubstitution B z.1 z.2)
      DimensionThree.BoundedDegree J → DimensionThree.Stabilizer (PowerSeries.C : residue U.K' →+* PowerSeries (residue U.K')) J s →
        s.map (PowerSeries.coeff 0) = 1 → s ≠ 1 →
        (∀ a l n, PowerSeries.coeff n (s a l) ≠ 0 → p ^ N ∣ n) → ¬ DimensionThree.IsWound J)
    (hι : ∀ o : stalk U.K', ∃ y ∈ coefficientSeries B N, ‖stalkInclusion U.K' o - y‖ < 1)
    (F : CoordinateFrame U.I (coefficientBounds B N hι)) : ¬ DimensionThree.IsWound F.ideal := by
  obtain ⟨l, hl⟩ := hR (residue U.K') U.M U.I (coefficientBounds B N hι) F (ideal_le_closure B N hι)
  obtain ⟨hTri, hdiag, hmem, hstab⟩ := hl (PowerSeries (residue U.K')) PowerSeries.C PowerSeries.C (residueSubstitution B)
    (fun a b h => (seriesMap_isUpperTriangular B).2 a b h) (fun G hG => substitution_mem_map_ideal B G hG)
    (fun i => substitution_mem_span B N hι (F.y i) (F.mem i))
  set Θ : Matrix (Fin F.m) (Fin F.m) (PowerSeries (residue U.K')) :=
    Matrix.of fun i i' => pairing PowerSeries.C (l i') (DimensionThree.substitution (residueSubstitution B) (map PowerSeries.C (F.y i)))
  let σ : Matrix (Fin F.m) (Fin F.m) (MvPolynomial (Fin U.M × Fin U.M) (residue U.K')) :=
    Matrix.of fun i i' => pairing C (l i') (DimensionThree.substitution (seriesGenerator U.M (residue U.K')) (map C (F.y i)))
  have hs : σ.map (aeval fun z => residueSubstitution B z.1 z.2) = Θ := by
    refine Matrix.ext fun i i' => ?_
    simp only [σ, Θ, Matrix.map_apply, Matrix.of_apply]
    exact aeval_pair (residueSubstitution B) (l i') (F.y i)
  have h := hN F.m σ F.ideal
  simp only at h
  rw [hs] at h
  have hUT : DimensionThree.IsUpperTriangular Θ := by
    refine ⟨fun i => ?_, fun a b hab => hTri a b hab⟩
    rw [hdiag i]
    exact Finset.prod_eq_one fun a _ => by rw [(seriesMap_isUpperTriangular B).1 a, one_pow]
  exact h ⟨F.N₂, fun Q hQ => hQ.1⟩ ⟨hUT, hstab⟩ (twist_zero B N hι F Θ hmem)
    (twist_ne_one B N hι F Θ hmem) (fun a b n hn => twist_dvd B N hι F Θ hmem a b n hn)

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CorrectionMatrix
