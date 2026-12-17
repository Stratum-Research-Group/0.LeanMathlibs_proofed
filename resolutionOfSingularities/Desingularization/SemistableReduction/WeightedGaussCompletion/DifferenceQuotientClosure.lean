import Desingularization.SemistableReduction.WeightedGaussCompletion.DifferenceQuotient
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.ConstantFieldClosure

section
lemma isSeparable_map_of_isSeparable {A B : Type*} [Field A] [Field B] (φ : A →+* B) (Ka : Subfield A) (Kb : Subfield B)
    (h : ∀ x ∈ Ka, φ x ∈ Kb) (θ : A) (hs : IsSeparable Ka θ) : IsSeparable Kb (φ θ) := by
  let ψ : Ka →+* Kb := φ.restrict Ka Kb h
  have hroot : Polynomial.aeval (φ θ) ((minpoly Ka θ).map ψ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have e : (algebraMap Kb B).comp ψ = φ.comp (algebraMap Ka A) := RingHom.ext fun _ => rfl
    rw [e, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval, map_zero]
  have hs' : (minpoly Ka θ).Separable := hs
  exact (Polynomial.Separable.map (f := ψ) hs').of_dvd (minpoly.dvd Kb (φ θ) hroot)

lemma isAlgebraic_map_of_isAlgebraic {E₁ E₂ : Type*} [Field E₁] [Field E₂] (KK : Subfield E₁) (φ : KK →+* E₂)
    (A : Subfield E₁) (hA : A ≤ KK) (B : Subfield E₂)
    (hAB : ∀ a (ha : a ∈ A), φ ⟨a, hA ha⟩ ∈ B) (x : E₁) (hx : x ∈ KK) (halg : IsAlgebraic A x) :
    IsAlgebraic B (φ ⟨x, hx⟩) := by
  obtain ⟨q, hq0, hqx⟩ := halg
  let ψ : A →+* B := (φ.comp (Subfield.inclusion hA)).codRestrict B fun a => hAB a a.2
  refine ⟨q.map ψ, (Polynomial.map_ne_zero_iff ψ.injective).mpr hq0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have e : (algebraMap B E₂).comp ψ = φ.comp (Subfield.inclusion hA) := RingHom.ext fun _ => rfl
  rw [e, ← Polynomial.hom_eval₂]
  have h2 : q.eval₂ (Subfield.inclusion hA) ⟨x, hx⟩ = 0 := by
    apply Subtype.ext
    have := Polynomial.hom_eval₂ q (Subfield.inclusion hA) KK.subtype ⟨x, hx⟩
    change KK.subtype (q.eval₂ (Subfield.inclusion hA) ⟨x, hx⟩) = 0
    rw [this]
    exact hqx
  rw [h2, map_zero]
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ}
variable (T : AffinoidFrames.TangentSetting p η n 0 j) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p n P) (G' : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)
  (tay' : T.K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (htl : ∀ x I, ‖coeff I (tay' x)‖ ≤ ‖x‖)
  (hte : ∀ x : T.K', T.taylor ⟨x, T.le₂ x.2⟩ = subst T.st (tay' x))
  (htc : ∀ x, constantCoeff (tay' x) = x) (z : Fin j → T.K')

noncomputable def closureConstAdjoinDiffQuotient : Subfield (extensionHomRange T G G') :=
  (constField T G G' ⊔ Subfield.closure (Set.range (thetaDiffQuotient T G G' tay' htl z))).topologicalClosure

include hte in
lemma continuous_thetaCoeffField : Continuous (thetaCoeffField T G G' tay' htl) :=
  (AddMonoidHomClass.isometry_of_norm _ (norm_thetaCoeffField T G G' tay' htl hte)).continuous

include hte htc in
lemma thetaCoeffField_mem_closureConstAdjoinDiffQuotient (hz1 : ∀ m, ‖1 + (z m : P)‖ = 1) (x : T.K') (hx : x ∈ closurePerfectAdjoin T z) :
    thetaCoeffField T G G' tay' htl x ∈ closureConstAdjoinDiffQuotient T G G' tay' htl z := by
  set B1 := constField T G G' ⊔ Subfield.closure (Set.range (thetaDiffQuotient T G G' tay' htl z))
  have hA : perfectFieldComap T ⊔ Subfield.closure (Set.range z) ≤ B1.comap (thetaCoeffField T G G' tay' htl) := by
    refine sup_le (fun y hy => ?_) (Subfield.closure_le.mpr ?_)
    · change thetaCoeffField T G G' tay' htl y ∈ B1
      rw [thetaCoeffField_of_mem_perfectField T G G' tay' htl hte htc y hy]
      exact (le_sup_left : constField T G G' ≤ B1) (constMap_mem_constField T G G' _)
    · rintro _ ⟨m, rfl⟩
      change thetaCoeffField T G G' tay' htl (z m) ∈ B1
      rw [thetaCoeffField_eq_constMap_add_mul_thetaDiffQuotient T G G' tay' htl z hz1 m]
      refine B1.add_mem ((le_sup_left : constField T G G' ≤ B1) (constMap_mem_constField T G G' _)) (B1.mul_mem
        ((le_sup_left : constField T G G' ≤ B1) (constMap_mem_constField T G G' _))
        ((le_sup_right : _ ≤ B1) (Subfield.subset_closure ⟨m, rfl⟩)))
  change thetaCoeffField T G G' tay' htl x ∈ closure (B1 : Set (extensionHomRange T G G'))
  exact map_mem_closure (continuous_thetaCoeffField T G G' tay' htl hte) hx fun y hy => hA hy
end

end Desingularization.SemistableReduction.AdditivePolynomials.ConstantFieldClosure
