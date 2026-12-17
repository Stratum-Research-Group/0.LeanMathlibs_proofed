import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.UnitLatticePolydisc
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.FirstExtensionCompletion

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ}
variable (T : AffineSemistableModels.ReductionSetting p η n 0 j) (F : AffineSemistableModels.OrthogonalFrame T) (Δ : AffineSemistableModels.ReductionData F) (G : GlobalFrame p n P) (G' : GlobalFrame p j P)
  (tay' : T.K' →+* series j P) (htl : ∀ x I, ‖coeff I (tay' x)‖ ≤ ‖x‖)
  (hte : ∀ x : T.K', T.taylorExpansion ⟨x, T.le₂ x.2⟩ = subst T.st (tay' x))
  (htc : ∀ x, MvPowerSeries.constantCoeff (tay' x) = x) (htu : ∀ m, tay' (T.u m) = C (T.u m : P) + X m)
  (hbig : LargeAction k P)

include hte htu hbig in
lemma mem_openBall_frobenius : IsOrthogonalBasis p (fun i => reducedThetaSeries T G G' tay' htl (Δ.Fr.u i)) := by
  haveI := hbig.ac
  have h := mem_openBall_reindex (finCongr Δ.ej) (mem_openBall_restrictedTranslation_unit T G G' tay' htl htu
    (fun x => IsAlgClosed.exists_pow_nat_eq x hp.out.pos))
  convert h using 2 with i
  rw [Δ.u_eq, finCongr_apply]

noncomputable def firstFrobenius : DimensionThree.FramedDatum p (firstExtensionField T G G') where
  P := firstPolynomial T G G'
  perf := perfectField_residueField T G G' (fun x => by haveI := hbig.ac; exact IsAlgClosed.exists_pow_nat_eq x hp.out.pos)
  onto := valuation_surjective T G G' hbig.onto
  j := Δ.Fr.j
  u := fun i => reducedThetaSeries T G G' tay' htl (Δ.Fr.u i)
  opb := mem_openBall_frobenius T F Δ G G' tay' htl hte htu hbig
  B := Δ.Fr.B.map (reducedThetaSeries T G G' tay' htl)
  m := Δ.Fr.m
  M := Δ.Fr.M.map (reducedThetaSeries T G G' tay' htl)
  diag := fun a => by
    obtain ⟨h1, h2⟩ := Δ.Fr.diag a
    refine ⟨?_, ?_⟩
    · rw [Matrix.map_apply, restrictedTranslation_constant T G G' tay' htl hte htc _ ((Δ.P_eq _).1 h1)]
      exact const_mem T G G' _
    · rw [Matrix.map_apply]
      exact fun h => h2 (restrictedTranslation_injective T G G' tay' htl hte (by rw [h, map_zero]))
  tri := fun a l hal => by rw [Matrix.map_apply, Δ.Fr.tri a l hal, map_zero]
  I := MvPolynomial.map (reducedThetaSeries T G G' tay' htl) '' Δ.Fr.I
  rat := by
    rintro _ ⟨G₀, hG₀, rfl⟩ α
    rw [MvPolynomial.coeff_map]
    exact ⟨_, Δ.Fr.rat G₀ hG₀ α, rfl⟩
  deg := by
    obtain ⟨N, hN⟩ := Δ.Fr.deg
    exact ⟨N, by rintro _ ⟨G₀, hG₀, rfl⟩; exact (natDegree_map_le _ _).trans (hN G₀ hG₀)⟩
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ}
variable (T : AffineSemistableModels.ReductionSetting p η n 0 j) (F : AffineSemistableModels.OrthogonalFrame T) (Δ : AffineSemistableModels.ReductionData F) (G : GlobalFrame p n P) (G' : GlobalFrame p j P)
  (tay' : T.K' →+* series j P) (htl : ∀ x I, ‖coeff I (tay' x)‖ ≤ ‖x‖)
  (hte : ∀ x : T.K', T.taylorExpansion ⟨x, T.le₂ x.2⟩ = subst T.st (tay' x))
  (htc : ∀ x, MvPowerSeries.constantCoeff (tay' x) = x) (htu : ∀ m, tay' (T.u m) = C (T.u m : P) + X m)
  (hbig : LargeAction k P) (z : Fin j → T.K') (hz : IsOrthogonalBasis p z) (hz1 : ∀ m, ‖1 + (z m : P)‖ = 1)
  (d : InitialEndomorphismData T F Δ z) (hO : T.orthogonalComplement) (hBA : AdditiveCurves.BestApproximation.{u}) (tt : Fin j → K)
  (hform : ∀ m, ((firstSection T G G' tay' htl z m : firstExtensionField T G G') : G.E) =
    G.ψ ⟨T.Φ (tt m), (G.O_eq _).2 (hasBoundedCoeffs_series T (tt m))⟩ / G.ψ (algebraMap P G.O (η (tt m))) - 1)

noncomputable def firstZeroSet : EndomorphismData p G.E where
  K' := firstExtensionField T G G'
  L := firstLocalField T G
  cpl := completeSpace_field T G G'
  F := firstFrobenius T F Δ G G' tay' htl hte htc htu hbig
  sph := isSphericallyComplete T G G' hbig.sph
  ac := by haveI := hbig.ac; exact isAlgClosed_residueField T G G'
  h := firstHeight T F Δ G
  h_mem := generator_mem T F Δ G
  x_le := norm_nextPoint_le T F Δ G G' tay' htl hte
  orth := isOrthogonal_one T F Δ G G' tay' htl hte hO hbig
  N := F.N
  I_eq := fun G₁ => ⟨mem_of_ideal_eq_top T F Δ G G' tay' htl hte G₁,
    fun h => ideal_eq_top_of_mem T F Δ G G' tay' htl hte hO hbig hBA G₁ h.1 h.2⟩
  e := j
  s := firstSection T G G' tay' htl z
  opb := mem_openBall_linearTerm T G G' tay' htl hte z hz htu
    (fun x => by haveI := hbig.ac; exact IsAlgClosed.exists_pow_nat_eq x hp.out.pos) hz1
  s_mem := fun m => by
    rw [hform m]
    refine Subfield.sub_mem _ (Subfield.div_mem _ ?_ ?_) (Subfield.one_mem _)
    · exact (le_sup_right : firstLocalField T G ≤ completedPolynomial T G G' ⊔ firstLocalField T G) ((mem_unitLattice T G _).2 ⟨tt m, rfl⟩)
    · exact (le_sup_left : completedPolynomial T G G' ≤ completedPolynomial T G G' ⊔ firstLocalField T G) ((mem_polydisc T G G' _).2 ⟨_, rfl⟩)
  Kc := firstCompletion T G G' tay' htl z
  Kc_eq := rfl
  θ₀ := reducedThetaSeries T G G' tay' htl d.θ₀
  sep := isSeparable_transfer _ (initialCompletion T z) (firstCompletion T G G' tay' htl z)
    (fun x hx => closure_subfield_le T G G' tay' htl hte htc z hz1 x hx) d.θ₀ d.sep
  B_le := bound_le_one T F Δ G G' tay' htl hte htc z hz1 d.θ₀ d.B_le
  i := d.i
  τ := fun l => thetaSeries T G ⟨d.τ l, d.τ_mem l⟩
  alg := fun y hy => isAlgebraic_base T G G' tay' htl hte htc z hz1 d.τ d.τ_mem d.alg y hy
  Y := fun l => MvPolynomial.map (reducedThetaSeries T G G' tay' htl) (d.Y l)
  Y_le := fun l β => by
    have e : ((MvPolynomial.map (reducedThetaSeries T G G' tay' htl) (d.Y l) :
        MvPolynomial (Fin Δ.Fr.m) (firstExtensionField T G G')).coeff β) = reducedThetaSeries T G G' tay' htl ((d.Y l).coeff β) :=
      MvPolynomial.coeff_map _ _ _
    change ‖(MvPolynomial.map (reducedThetaSeries T G G' tay' htl) (d.Y l) :
        MvPolynomial (Fin Δ.Fr.m) (firstExtensionField T G G')).coeff β‖ ≤ 1
    rw [e, norm_restrictedTranslation T G G' tay' htl hte]; exact d.Y_le l β
  Y_ind := approximation_induction T F Δ G G' tay' htl hte d hO hbig
end

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.FirstExtensionCompletion
