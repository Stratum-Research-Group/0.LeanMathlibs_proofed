import Desingularization.SemistableReduction.WeightedGaussCompletion.DifferenceQuotientClosure
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.ConstantFieldClosure

section
variable {E : Type u} [NormedField E] {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ]
  [DecidableEq τ] {p : ℕ} [hp : Fact p.Prime]

lemma prod_pow_equiv_eq (e : τ ≃ σ) (z : σ → E) (I : τ → Fin p) :
    (∏ t, z (e t) ^ (I t : ℕ)) = ∏ s, z s ^ (I (e.symm s) : ℕ) :=
  Fintype.prod_equiv e _ _ fun t => by simp

lemma orthogonalPBasis_comp_equiv (e : τ ≃ σ) {z : σ → E} (hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z) : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun t => z (e t)) := by
  let A : (τ → Fin p) ≃ (σ → Fin p) := Equiv.arrowCongr e (Equiv.refl _)
  have hA : ∀ I : τ → Fin p, A I = fun s => I (e.symm s) := fun I => rfl
  have hsum : ∀ c : (σ → Fin p) → E,
      (∑ I : τ → Fin p, (∏ t, z (e t) ^ (I t : ℕ)) * c (A I) ^ p) =
        ∑ J : σ → Fin p, (∏ s, z s ^ (J s : ℕ)) * c J ^ p := fun c =>
    Fintype.sum_equiv A _ _ fun I => by rw [prod_pow_equiv_eq e z I, hA]
  refine ⟨fun x => ?_, fun a I => ⟨?_, fun t => (hz.2 (fun _ => 0) (fun _ => ⟨0, hp.out.pos⟩)).2 (e t)⟩⟩
  · obtain ⟨c, hc⟩ := hz.1 x
    exact ⟨fun I => c (A I), by rw [hsum, hc]⟩
  · have h := (hz.2 (fun J => a (A.symm J)) (A I)).1
    simp only [Equiv.symm_apply_apply] at h
    rw [← hsum (fun J => a (A.symm J))] at h
    simpa only [Equiv.symm_apply_apply] using h
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ}
variable (T : AffinoidFrames.TangentSetting p η n 0 j) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p n P) (G' : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)
  (tay' : T.K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (htl : ∀ x I, ‖coeff I (tay' x)‖ ≤ ‖x‖)
  (hte : ∀ x : T.K', T.taylor ⟨x, T.le₂ x.2⟩ = subst T.st (tay' x))
  (htc : ∀ x, constantCoeff (tay' x) = x) (z : Fin j → T.K')

lemma psi_algebraMap_ne_zero {m : ℕ} (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p m P) {c : P} (hc : c ≠ 0) : G.ψ (algebraMap P G.O c) ≠ 0 := by
  intro h
  have := norm_psi_algebraMap G c
  rw [h, norm_zero] at this
  exact hc (norm_eq_zero.mp this.symm)

include hte htc in
theorem thetaDiffQuotient_eq_div_sub_one (m : Fin j) (tt : K) (c : P) (hc : c ∈ T.P₀) (htt : η tt ≠ 0) (hc0 : c ≠ 0)
    (hz : (z m : P) = η tt / c - 1) :
    ((thetaDiffQuotient T G G' tay' htl z m : extensionHomRange T G G') : G.E) =
      G.ψ ⟨T.Φ tt, (G.O_eq _).2 (isBounded_tangent T tt)⟩ / G.ψ (algebraMap P G.O (η tt)) - 1 := by
  have hcK : c ∈ T.K' := T.le₁ hc
  have hcKK : c ∈ T.KK := T.le₂ hcK
  have e0 : (⟨(z m : P), T.le₂ (z m).2⟩ : T.KK) = ⟨η tt, T.L_le tt⟩ / ⟨c, hcKK⟩ - 1 :=
    Subtype.ext (by rw [hz]; rfl)
  have eTc : taylorEmbedding T G ⟨c, hcKK⟩ = G.ψ (algebraMap P G.O c) := by
    have h1 := coe_thetaCoeffField T G G' tay' htl hte ⟨c, hcK⟩
    rw [thetaCoeffField_of_mem_perfectField T G G' tay' htl hte htc ⟨c, hcK⟩ hc, coe_constMap] at h1
    exact h1.symm
  have e1 : ((thetaCoeffField T G G' tay' htl (z m) : extensionHomRange T G G') : G.E) =
      G.ψ ⟨T.Φ tt, (G.O_eq _).2 (isBounded_tangent T tt)⟩ / G.ψ (algebraMap P G.O c) - 1 := by
    rw [coe_thetaCoeffField T G G' tay' htl hte, e0, map_sub, map_div₀, map_one, taylorEmbedding_algHom, eTc]
  have e2 : ((constMap T G G' (z m : P) : extensionHomRange T G G') : G.E) =
      G.ψ (algebraMap P G.O (η tt)) / G.ψ (algebraMap P G.O c) - 1 := by
    rw [hz, map_sub, map_div₀, map_one]
    push_cast
    rw [coe_constMap, coe_constMap]
  have e3 : ((constMap T G G' (1 + (z m : P)) : extensionHomRange T G G') : G.E) =
      G.ψ (algebraMap P G.O (η tt)) / G.ψ (algebraMap P G.O c) := by
    rw [map_add, map_one]
    push_cast
    rw [e2]; ring
  have hc' := psi_algebraMap_ne_zero G hc0
  have ht' := psi_algebraMap_ne_zero G htt
  rw [thetaDiffQuotient]
  push_cast
  rw [e1, e2, e3]
  field_simp
  ring
end

end Desingularization.SemistableReduction.AdditivePolynomials.ConstantFieldClosure
