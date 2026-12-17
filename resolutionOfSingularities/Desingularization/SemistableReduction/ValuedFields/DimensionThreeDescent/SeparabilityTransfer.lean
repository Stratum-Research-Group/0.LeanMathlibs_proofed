import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.LinearTermSection
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.FirstExtensionCompletion

section
lemma isSeparable_transfer {A B : Type*} [Field A] [Field B] (φ : A →+* B) (Ka : Subfield A) (Kb : Subfield B)
    (h : ∀ x ∈ Ka, φ x ∈ Kb) (θ : A) (hs : IsSeparable Ka θ) : IsSeparable Kb (φ θ) := by
  let ψ : Ka →+* Kb := φ.restrict Ka Kb h
  have hroot : Polynomial.aeval (φ θ) ((minpoly Ka θ).map ψ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have e : (algebraMap Kb B).comp ψ = φ.comp (algebraMap Ka A) := RingHom.ext fun _ => rfl
    rw [e, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval, map_zero]
  have hs' : (minpoly Ka θ).Separable := hs
  exact (Polynomial.Separable.map (f := ψ) hs').of_dvd (minpoly.dvd Kb (φ θ) hroot)

lemma isAlgebraic_transfer {E₁ E₂ : Type*} [Field E₁] [Field E₂] (KK : Subfield E₁) (φ : KK →+* E₂)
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
variable (T : AffineSemistableModels.ReductionSetting p η n 0 j) (G : GlobalFrame p n P) (G' : GlobalFrame p j P)
  (tay' : T.K' →+* series j P) (htl : ∀ x I, ‖coeff I (tay' x)‖ ≤ ‖x‖)
  (hte : ∀ x : T.K', T.taylorExpansion ⟨x, T.le₂ x.2⟩ = subst T.st (tay' x))
  (htc : ∀ x, MvPowerSeries.constantCoeff (tay' x) = x) (z : Fin j → T.K')

noncomputable def firstCompletion : Subfield (firstExtensionField T G G') :=
  (firstPolynomial T G G' ⊔ Subfield.closure (Set.range (firstSection T G G' tay' htl z))).topologicalClosure

include hte in
lemma continuous_substitution : Continuous (reducedThetaSeries T G G' tay' htl) :=
  (AddMonoidHomClass.isometry_of_norm _ (norm_restrictedTranslation T G G' tay' htl hte)).continuous

include hte htc in
lemma closure_subfield_le (hz1 : ∀ m, ‖1 + (z m : P)‖ = 1) (x : T.K') (hx : x ∈ initialCompletion T z) :
    reducedThetaSeries T G G' tay' htl x ∈ firstCompletion T G G' tay' htl z := by
  set B1 := firstPolynomial T G G' ⊔ Subfield.closure (Set.range (firstSection T G G' tay' htl z))
  have hA : reducedBasePolynomial T ⊔ Subfield.closure (Set.range z) ≤ B1.comap (reducedThetaSeries T G G' tay' htl) := by
    refine sup_le (fun y hy => ?_) (Subfield.closure_le.mpr ?_)
    · change reducedThetaSeries T G G' tay' htl y ∈ B1
      rw [restrictedTranslation_constant T G G' tay' htl hte htc y hy]
      exact (le_sup_left : firstPolynomial T G G' ≤ B1) (const_mem T G G' _)
    · rintro _ ⟨m, rfl⟩
      change reducedThetaSeries T G G' tay' htl (z m) ∈ B1
      rw [substitution_zero_eq T G G' tay' htl z hz1 m]
      refine B1.add_mem ((le_sup_left : firstPolynomial T G G' ≤ B1) (const_mem T G G' _)) (B1.mul_mem
        ((le_sup_left : firstPolynomial T G G' ≤ B1) (const_mem T G G' _))
        ((le_sup_right : _ ≤ B1) (Subfield.subset_closure ⟨m, rfl⟩)))
  change reducedThetaSeries T G G' tay' htl x ∈ closure (B1 : Set (firstExtensionField T G G'))
  exact map_mem_closure (continuous_substitution T G G' tay' htl hte) hx fun y hy => hA hy
end

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.FirstExtensionCompletion
