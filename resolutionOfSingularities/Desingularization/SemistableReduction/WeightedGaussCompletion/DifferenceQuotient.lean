import Desingularization.SemistableReduction.WeightedGaussCompletion.SpanOfVanishingPolynomials
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.ConstantFieldClosure

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ}
variable (T : AffinoidFrames.TangentSetting p η n 0 j) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p n P) (G' : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)
  (tay' : T.K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (htl : ∀ x I, ‖coeff I (tay' x)‖ ≤ ‖x‖)
  (hte : ∀ x : T.K', T.taylor ⟨x, T.le₂ x.2⟩ = subst T.st (tay' x))
  (z : Fin j → T.K')

noncomputable def thetaDiffQuotient (m : Fin j) : extensionHomRange T G G' :=
  (thetaCoeffField T G G' tay' htl (z m) - constMap T G G' (z m)) / constMap T G G' (1 + (z m : P))

lemma norm_truncMonomial_le_one {E : Type u} [NormedField E] {σ : Type} [Fintype σ] {w : σ → E}
    (hw : ∀ m, ‖w m‖ ≤ 1) (I : σ → Fin p) : ‖truncMonomial p w I‖ ≤ 1 := by
  unfold truncMonomial
  rw [norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun m _ => ?_
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hw m)

include hte in
lemma truncMonomial_map_thetaCoeffField (I : Fin j → Fin p) :
    truncMonomial p (fun m => thetaCoeffField T G G' tay' htl (z m)) I = thetaCoeffField T G G' tay' htl (truncMonomial p z I) := by
  simp [truncMonomial, map_prod, map_pow]

include hte in
theorem orthogonalPBasis_thetaCoeffField (hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z) (htu : ∀ m, tay' (T.u m) = C (T.u m : P) + X m)
    (hroot : ∀ x : P, ∃ y, y ^ p = x) : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun m => thetaCoeffField T G G' tay' htl (z m)) := by
  have hu := orthonormalPBasis_thetaCoeffField_baseCoords T G G' tay' htl htu hroot
  have hz1 : ∀ m, ‖z m‖ ≤ 1 := fun m => (hz.2 (fun _ => 0) (fun _ => ⟨0, hp.out.pos⟩)).2 m
  have hu1 : ∀ m, ‖T.u m‖ ≤ 1 := fun m => (T.opb.2 (fun _ => 0) (fun _ => ⟨0, hp.out.pos⟩)).2 m
  have hnorm := norm_thetaCoeffField T G G' tay' htl hte
  refine orthonormalPBasis_of_hasPowComponents hu (fun m => by rw [hnorm]; exact hz1 m) (fun I => ?_) (fun J => ?_)
  · rw [truncMonomial_map_thetaCoeffField T G G' tay' htl hte]
    exact hasPowComponents_map _ hnorm (hasPowComponents_of_orthonormalPBasis T.opb (norm_truncMonomial_le_one hz1 I))
  · have e : truncMonomial p (fun m => thetaCoeffField T G G' tay' htl (T.u m)) J = thetaCoeffField T G G' tay' htl (truncMonomial p T.u J) := by
      simp [truncMonomial, map_prod, map_pow]
    rw [e]
    exact hasPowComponents_map _ hnorm (hasPowComponents_of_orthonormalPBasis hz (norm_truncMonomial_le_one hu1 J))

lemma constMap_ne_zero {c : P} (hc : c ≠ 0) : constMap T G G' c ≠ 0 := by
  intro h
  have h2 := norm_constMap T G G' c
  rw [h, norm_zero] at h2
  exact hc (norm_eq_zero.mp h2.symm)

include hte in
theorem orthogonalPBasis_thetaDiffQuotient (hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z) (htu : ∀ m, tay' (T.u m) = C (T.u m : P) + X m)
    (hroot : ∀ x : P, ∃ y, y ^ p = x) (hz1 : ∀ m, ‖1 + (z m : P)‖ = 1) :
    Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (thetaDiffQuotient T G G' tay' htl z) := by
  have hw := orthogonalPBasis_thetaCoeffField T G G' tay' htl hte z hz htu hroot
  have hzn : ∀ m, ‖(z m : P)‖ ≤ 1 := fun m => (hz.2 (fun _ => 0) (fun _ => ⟨0, hp.out.pos⟩)).2 m
  choose a ha using fun m => hroot (1 + (z m : P))⁻¹
  choose b hb using fun m => hroot (-(z m : P) / (1 + (z m : P)))
  have hz0 : ∀ m, (1 + (z m : P)) ≠ 0 := fun m h => by
    have h2 := hz1 m
    rw [h, norm_zero] at h2
    exact zero_ne_one h2
  have ha1 : ∀ m, ‖a m‖ = 1 := fun m => by
    have h1 : ‖a m‖ ^ p = 1 := by rw [← norm_pow, ha, norm_inv, hz1, inv_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero).mp h1
  have hb1 : ∀ m, ‖b m‖ ≤ 1 := fun m => by
    have h1 : ‖b m‖ ^ p ≤ 1 := by
      rw [← norm_pow, hb, norm_div, norm_neg, hz1, div_one]; exact hzn m
    by_contra h
    push_neg at h
    have h3 : 1 < ‖b m‖ ^ p := one_lt_pow₀ h hp.out.ne_zero
    linarith
  have key := orthonormalPBasis_pow_mul_add_pow hw (fun m => constMap T G G' (a m)) (fun m => constMap T G G' (b m))
    (fun m => by rw [norm_constMap, ha1]) (fun m => by rw [norm_constMap]; exact hb1 m)
  convert key using 2 with m
  rw [thetaDiffQuotient, ← map_pow, ← map_pow, ha, hb]
  have hc0 := constMap_ne_zero T G G' (hz0 m)
  rw [map_inv₀, map_div₀, map_neg]
  field_simp
  ring

lemma thetaCoeffField_eq_constMap_add_mul_thetaDiffQuotient (hz1 : ∀ m, ‖1 + (z m : P)‖ = 1) (m : Fin j) :
    thetaCoeffField T G G' tay' htl (z m) = constMap T G G' (z m) + constMap T G G' (1 + (z m : P)) * thetaDiffQuotient T G G' tay' htl z m := by
  have hz0 : (1 + (z m : P)) ≠ 0 := fun h => by
    have h2 := hz1 m
    rw [h, norm_zero] at h2
    exact zero_ne_one h2
  have hc0 := constMap_ne_zero T G G' hz0
  rw [thetaDiffQuotient, mul_div_cancel₀ _ hc0]
  ring
end

end Desingularization.SemistableReduction.AdditivePolynomials.ConstantFieldClosure
