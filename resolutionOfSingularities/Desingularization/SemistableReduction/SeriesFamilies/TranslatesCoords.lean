import Desingularization.SemistableReduction.SeriesFamilies.SeparablyGeneratedExt
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.DeformationExtension
universe u
variable {k : Type u} [Field k]

theorem constantCoeff_subst_of_constantCoeff_eq_zero {K : Type u} [Field K] {σ σ' : Type} [Finite σ] (g : σ → MvPowerSeries σ' K)
    (hg : ∀ i, constantCoeff (g i) = 0) (F : MvPowerSeries σ K) :
    constantCoeff (subst g F) = constantCoeff F := by
  have ha := hasSubst_of_constantCoeff_zero hg
  have h := constantCoeff_subst_eq_zero ha hg (f := F - C (constantCoeff F)) (by simp)
  rw [subst_sub ha, subst_C, map_sub, constantCoeff_C] at h
  exact sub_eq_zero.1 h

noncomputable def substAlgHomComp {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} [Finite σ]
    (g : σ → MvPowerSeries σ' K) (hg : ∀ i, constantCoeff (g i) = 0) (q : SeriesAlgHom k K σ) : SeriesAlgHom k K σ' :=
  ((substAlgHom (R := K) (hasSubst_of_constantCoeff_zero hg)).restrictScalars k).comp q

theorem substAlgHomComp_apply {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} [Finite σ]
    (g : σ → MvPowerSeries σ' K) (hg : ∀ i, constantCoeff (g i) = 0) (q : SeriesAlgHom k K σ) (f : K) :
    substAlgHomComp g hg q f = subst g (q f) := by
  simp [substAlgHomComp]

theorem subst_ite_translation {K : Type u} [Field K] {σ σ' : Type} [Finite σ]
    (g : σ → MvPowerSeries σ' K) (hg : ∀ i, constantCoeff (g i) = 0) (i : σ) (a T : K) (e : Bool) :
    subst g (if e then C a * (1 + C T * X i) else C a + C T * X i : MvPowerSeries σ K) =
      if e then C a * (1 + C T * g i) else C a + C T * g i := by
  have ha := hasSubst_of_constantCoeff_zero hg
  have h1 : subst g (1 : MvPowerSeries σ K) = 1 := by
    rw [← substAlgHom_apply ha, map_one]
  cases e <;> simp [subst_mul ha, subst_add ha, subst_X ha, subst_C, h1]

theorem eq_subst_of_translatesCoords {K : Type u} [Field K] [Algebra k K] {σ σ' ι : Type} [Finite σ] (q : SeriesAlgHom k K σ) (τ : SeriesAlgHom k K σ')
    (x : σ → K) (ε : σ → Bool) (v : ι → K) (T : K) (g : σ → MvPowerSeries σ' K) : IsDeformation q → IsDeformation τ →
    IsSeparablyGenerated k (Sum.elim x v) → TranslatesCoords q x ε X T → (∀ b, q (v b) = C (v b) ∧ τ (v b) = C (v b)) →
    (∀ i, constantCoeff (g i) = 0) →
    (∀ i, τ (x i) = if ε i then C (x i) * (1 + C T * g i) else C (x i) + C T * g i) → ∀ f, τ f = subst g (q f) := by
  intro hq hτ hsep htr hv hg hτx f
  have key : τ = substAlgHomComp g hg q := by
    refine algHom_ext_of_isSeparablyGenerated (Sum.elim x v) _ _ hsep (fun f => ?_) (fun j => ?_)
    · rw [substAlgHomComp_apply, constantCoeff_subst_of_constantCoeff_eq_zero g hg, hq f, hτ f]
    · rcases j with i | b
      · simp only [Sum.elim_inl, substAlgHomComp_apply, htr i, subst_ite_translation g hg, hτx i]
      · simp only [Sum.elim_inr, substAlgHomComp_apply, (hv b).1, (hv b).2, subst_C]
  rw [key, substAlgHomComp_apply]

end Desingularization.SemistableReduction.BallFamilies.DeformationExtension
