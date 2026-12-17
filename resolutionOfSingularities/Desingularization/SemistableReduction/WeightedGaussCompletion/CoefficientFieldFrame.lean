import Desingularization.SemistableReduction.WeightedGaussCompletion.ImageField
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.ConstantFieldClosure

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ}
variable (T : AffinoidFrames.TangentSetting p η n 0 j) (F : AffinoidFrames.OrthonormalFlagFrame T) (Δ : AffinoidFrames.FramedDatum F) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p n P) (G' : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)
  (tay' : T.K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (htl : ∀ x I, ‖coeff I (tay' x)‖ ≤ ‖x‖)
  (hte : ∀ x : T.K', T.taylor ⟨x, T.le₂ x.2⟩ = subst T.st (tay' x))
  (htc : ∀ x, constantCoeff (tay' x) = x) (htu : ∀ m, tay' (T.u m) = C (T.u m : P) + X m)
  (hbig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P)

include hte htu hbig in
lemma isOrthonormalPBasis_thetaCoeffField_pBasis : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun i => thetaCoeffField T G G' tay' htl (Δ.Fr.u i)) := by
  haveI := hbig.ac
  have h := orthogonalPBasis_comp_equiv (finCongr Δ.ej) (orthonormalPBasis_thetaCoeffField_baseCoords T G G' tay' htl htu
    (fun x => IsAlgClosed.exists_pow_nat_eq x hp.out.pos))
  convert h using 2 with i
  rw [Δ.u_eq, finCongr_apply]

noncomputable def thetaFrame : UnipotentFrames.TriangularFrame p (extensionHomRange T G G') where
  P := constField T G G'
  perf := exists_pow_eq_of_mem_constField T G G' (fun x => by haveI := hbig.ac; exact IsAlgClosed.exists_pow_nat_eq x hp.out.pos)
  onto := exists_mem_constField_norm_eq T G G' hbig.onto
  j := Δ.Fr.j
  u := fun i => thetaCoeffField T G G' tay' htl (Δ.Fr.u i)
  opb := isOrthonormalPBasis_thetaCoeffField_pBasis T F Δ G G' tay' htl hte htu hbig
  B := Δ.Fr.B.map (thetaCoeffField T G G' tay' htl)
  m := Δ.Fr.m
  M := Δ.Fr.M.map (thetaCoeffField T G G' tay' htl)
  diag := fun a => by
    obtain ⟨h1, h2⟩ := Δ.Fr.diag a
    refine ⟨?_, ?_⟩
    · rw [Matrix.map_apply, thetaCoeffField_of_mem_perfectField T G G' tay' htl hte htc _ ((Δ.P_eq _).1 h1)]
      exact constMap_mem_constField T G G' _
    · rw [Matrix.map_apply]
      exact fun h => h2 (thetaCoeffField_injective T G G' tay' htl hte (by rw [h, map_zero]))
  tri := fun a l hal => by rw [Matrix.map_apply, Δ.Fr.tri a l hal, map_zero]
  I := MvPolynomial.map (thetaCoeffField T G G' tay' htl) '' Δ.Fr.I
  rat := by
    rintro _ ⟨G₀, hG₀, rfl⟩ α
    rw [MvPolynomial.coeff_map]
    exact ⟨_, Δ.Fr.rat G₀ hG₀ α, rfl⟩
  deg := by
    obtain ⟨N, hN⟩ := Δ.Fr.deg
    exact ⟨N, by rintro _ ⟨G₀, hG₀, rfl⟩; exact (totalDegree_map_le _ _).trans (hN G₀ hG₀)⟩
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ}
variable (T : AffinoidFrames.TangentSetting p η n 0 j) (F : AffinoidFrames.OrthonormalFlagFrame T) (Δ : AffinoidFrames.FramedDatum F) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p n P) (G' : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)
  (tay' : T.K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (htl : ∀ x I, ‖coeff I (tay' x)‖ ≤ ‖x‖)
  (hte : ∀ x : T.K', T.taylor ⟨x, T.le₂ x.2⟩ = subst T.st (tay' x))
  (htc : ∀ x, constantCoeff (tay' x) = x) (htu : ∀ m, tay' (T.u m) = C (T.u m : P) + X m)
  (hbig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (z : Fin j → T.K') (hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z) (hz1 : ∀ m, ‖1 + (z m : P)‖ = 1)
  (d : SeparableTranscendenceData T F Δ z) (hO : T.OrthonormalPreserved) (hBA : AlgClosedValuedFields.ExistsBestApproximation.{u}) (tt : Fin j → K)
  (hform : ∀ m, ((thetaDiffQuotient T G G' tay' htl z m : extensionHomRange T G G') : G.E) =
    G.ψ ⟨T.Φ (tt m), (G.O_eq _).2 (isBounded_tangent T (tt m))⟩ / G.ψ (algebraMap P G.O (η (tt m))) - 1)

noncomputable def thetaReductionSetup : ReductionSetup p G.E where
  K' := extensionHomRange T G G'
  L := thetaImageField T G
  cpl := isComplete_extensionHomRange T G G'
  F := thetaFrame T F Δ G G' tay' htl hte htc htu hbig
  sph := sphericallyComplete_constField T G G' hbig.sph
  ac := by haveI := hbig.ac; exact isAlgClosed_constField T G G'
  h := thetaGen T F Δ G
  h_mem := thetaGen_mem_thetaImageField T F Δ G
  x_le := norm_sum_map_matrix_mul_thetaGen_le_one T F Δ G G' tay' htl hte
  orth := norm_le_norm_sum_mul_matrix_thetaGen T F Δ G G' tay' htl hte hO hbig
  N := F.N
  I_eq := fun G₁ => ⟨totalDegree_le_and_eval₂_eq_zero_of_mem_span T F Δ G G' tay' htl hte G₁,
    fun h => mem_span_of_totalDegree_le_of_eval₂_eq_zero T F Δ G G' tay' htl hte hO hbig hBA G₁ h.1 h.2⟩
  e := j
  s := thetaDiffQuotient T G G' tay' htl z
  opb := orthogonalPBasis_thetaDiffQuotient T G G' tay' htl hte z hz htu
    (fun x => by haveI := hbig.ac; exact IsAlgClosed.exists_pow_nat_eq x hp.out.pos) hz1
  s_mem := fun m => by
    rw [hform m]
    refine Subfield.sub_mem _ (Subfield.div_mem _ ?_ ?_) (Subfield.one_mem _)
    · exact (le_sup_right : thetaImageField T G ≤ constFieldMap T G G' ⊔ thetaImageField T G) ((mem_thetaImageField_iff T G _).2 ⟨tt m, rfl⟩)
    · exact (le_sup_left : constFieldMap T G G' ≤ constFieldMap T G G' ⊔ thetaImageField T G) ((mem_constFieldMap_iff T G G' _).2 ⟨_, rfl⟩)
  Kc := closureConstAdjoinDiffQuotient T G G' tay' htl z
  Kc_eq := rfl
  θ₀ := thetaCoeffField T G G' tay' htl d.θ₀
  sep := isSeparable_map_of_isSeparable _ (closurePerfectAdjoin T z) (closureConstAdjoinDiffQuotient T G G' tay' htl z)
    (fun x hx => thetaCoeffField_mem_closureConstAdjoinDiffQuotient T G G' tay' htl hte htc z hz1 x hx) d.θ₀ d.sep
  B_le := map_coeffField_le_sup_closure T F Δ G G' tay' htl hte htc z hz1 d.θ₀ d.B_le
  i := d.i
  τ := fun l => taylorEmbedding T G ⟨d.τ l, d.τ_mem l⟩
  alg := fun y hy => isAlgebraic_of_mem_thetaImageField T G G' tay' htl hte htc z hz1 d.τ d.τ_mem d.alg y hy
  Y := fun l => MvPolynomial.map (thetaCoeffField T G G' tay' htl) (d.Y l)
  Y_le := fun l β => by
    have e : ((MvPolynomial.map (thetaCoeffField T G G' tay' htl) (d.Y l) :
        MvPolynomial (Fin Δ.Fr.m) (extensionHomRange T G G')).coeff β) = thetaCoeffField T G G' tay' htl ((d.Y l).coeff β) :=
      MvPolynomial.coeff_map _ _ _
    change ‖(MvPolynomial.map (thetaCoeffField T G G' tay' htl) (d.Y l) :
        MvPolynomial (Fin Δ.Fr.m) (extensionHomRange T G G')).coeff β‖ ≤ 1
    rw [e, norm_thetaCoeffField T G G' tay' htl hte]; exact d.Y_le l β
  Y_ind := norm_coeff_le_norm_eval₂_polynomials T F Δ G G' tay' htl hte d hO hbig
end

end Desingularization.SemistableReduction.AdditivePolynomials.ConstantFieldClosure
