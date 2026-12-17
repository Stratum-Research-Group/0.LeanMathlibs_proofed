import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussPointLocalStructure
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CodimensionRankConditions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.RestrictVariables
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

section
variable {K' : Type u} [Field K'] {ι σ' : Type}

noncomputable def restrictVariables (e' : ι → σ') (F : MvPowerSeries σ' K') : MvPowerSeries ι K' :=
  fun n => coeff (Finsupp.mapDomain e' n) F

theorem coeff_restrictVariables (e' : ι → σ') (F : MvPowerSeries σ' K') (n : ι →₀ ℕ) :
    coeff n (restrictVariables e' F) = coeff (Finsupp.mapDomain e' n) F := rfl

theorem exists_mapDomain_eq_of_support_subset {e' : ι → σ'} (he' : Function.Injective e') {n : ι →₀ ℕ} {p : σ' →₀ ℕ}
    (hp : ∀ s, p s ≠ 0 → (Finsupp.mapDomain e' n) s ≠ 0) : ∃ q, Finsupp.mapDomain e' q = p := by
  classical
  refine ⟨Finsupp.comapDomain e' p he'.injOn, Finsupp.mapDomain_comapDomain e' he' p ?_⟩
  intro s hs
  have h1 := hp s (Finsupp.mem_support_iff.1 hs)
  have h2 : s ∈ n.support.image e' := Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 h1)
  obtain ⟨a, -, ha⟩ := Finset.mem_image.1 h2
  exact ⟨a, ha⟩

theorem restrictVariables_mul {e' : ι → σ'} (he' : Function.Injective e') (F G : MvPowerSeries σ' K') :
    restrictVariables e' (F * G) = restrictVariables e' F * restrictVariables e' G := by
  classical
  ext n
  rw [coeff_restrictVariables, coeff_mul, coeff_mul]
  symm
  refine Finset.sum_bij (fun x _ => (Finsupp.mapDomain e' x.1, Finsupp.mapDomain e' x.2)) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
    rw [← Finsupp.mapDomain_add, hx]
  · intro x _ y _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Finsupp.mapDomain_injective he' h.1) (Finsupp.mapDomain_injective he' h.2)
  · intro y hy
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hy
    have h1 : ∀ s, y.1 s ≠ 0 → (Finsupp.mapDomain e' n) s ≠ 0 := fun s hs => by
      rw [← hy, Finsupp.add_apply]; omega
    have h2 : ∀ s, y.2 s ≠ 0 → (Finsupp.mapDomain e' n) s ≠ 0 := fun s hs => by
      rw [← hy, Finsupp.add_apply]; omega
    obtain ⟨p, hp⟩ := exists_mapDomain_eq_of_support_subset he' h1
    obtain ⟨q, hq⟩ := exists_mapDomain_eq_of_support_subset he' h2
    refine ⟨(p, q), ?_, ?_⟩
    · rw [Finset.HasAntidiagonal.mem_antidiagonal]
      apply Finsupp.mapDomain_injective he'
      rw [Finsupp.mapDomain_add, hp, hq, hy]
    · simp [hp, hq]
  · intro x _
    rfl

theorem restrictVariables_add (e' : ι → σ') (F G : MvPowerSeries σ' K') :
    restrictVariables e' (F + G) = restrictVariables e' F + restrictVariables e' G := by
  ext n; simp [coeff_restrictVariables]

theorem mapDomain_eq_zero_iff {e' : ι → σ'} (he' : Function.Injective e') (n : ι →₀ ℕ) :
    Finsupp.mapDomain e' n = 0 ↔ n = 0 := by
  constructor
  · intro h
    apply Finsupp.mapDomain_injective he'
    rw [h, Finsupp.mapDomain_zero]
  · rintro rfl; exact Finsupp.mapDomain_zero

theorem restrictVariables_C {e' : ι → σ'} (he' : Function.Injective e') (x : K') :
    restrictVariables e' (C x : MvPowerSeries σ' K') = C x := by
  classical
  ext n
  rw [coeff_restrictVariables, coeff_C, coeff_C]
  by_cases hn : n = 0
  · subst hn; simp
  · rw [if_neg hn, if_neg (fun h => hn ((mapDomain_eq_zero_iff he' n).1 h))]

theorem restrictVariables_one {e' : ι → σ'} (he' : Function.Injective e') :
    restrictVariables e' (1 : MvPowerSeries σ' K') = 1 := by
  have := restrictVariables_C (K' := K') he' 1
  simpa using this

theorem restrictVariables_X {e' : ι → σ'} (he' : Function.Injective e') (a : ι) :
    restrictVariables e' (X (e' a) : MvPowerSeries σ' K') = X a := by
  classical
  ext n
  rw [coeff_restrictVariables, coeff_X, coeff_X]
  by_cases hn : n = Finsupp.single a 1
  · subst hn; simp [Finsupp.mapDomain_single]
  · rw [if_neg hn, if_neg]
    intro h
    apply hn
    apply Finsupp.mapDomain_injective he'
    rw [h, Finsupp.mapDomain_single]

noncomputable def restrictVariablesAlgHom (k : Type u) [Field k] [Algebra k K'] {e' : ι → σ'}
    (he' : Function.Injective e') : MvPowerSeries σ' K' →ₐ[k] MvPowerSeries ι K' where
  toFun := restrictVariables e'
  map_one' := restrictVariables_one he'
  map_mul' := restrictVariables_mul he'
  map_zero' := by ext n; simp [coeff_restrictVariables]
  map_add' := restrictVariables_add e'
  commutes' c := by
    simp only [MvPowerSeries.algebraMap_apply]
    exact restrictVariables_C he' _

end

theorem coeff_rename_mapDomain {K : Type u} [Field K] {σ σ' : Type} {e : σ → σ'} (he : Function.Injective e)
    (F : MvPowerSeries σ K) (d : σ →₀ ℕ) :
    coeff (Finsupp.mapDomain e d) (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.rename e F) = coeff d F := by
  have h : ∃ d₀ : σ →₀ ℕ, Finsupp.mapDomain e d₀ = Finsupp.mapDomain e d := ⟨d, rfl⟩
  rw [coeff_apply]
  dsimp only [Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.rename]
  rw [dif_pos h, Finsupp.mapDomain_injective he h.choose_spec]

theorem coeff_rename_of_not_exists_mapDomain_eq {K : Type u} [Field K] {σ σ' : Type} (e : σ → σ')
    (F : MvPowerSeries σ K) (d : σ' →₀ ℕ) (hd : ¬ ∃ d₀ : σ →₀ ℕ, Finsupp.mapDomain e d₀ = d) :
    coeff d (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.rename e F) = 0 := by
  rw [coeff_apply]
  dsimp only [Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.rename]
  rw [dif_neg hd]

theorem exists_powerSeriesHom_torus_of_restrictVariables {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']
    (i : K →ₐ[k] K') {ι : Type} (v : ι → K') {σ σ' : Type}
    (τ : K → MvPowerSeries σ K) (τ'' : PowerSeriesHom vk K' σ') (e : σ → σ') (e' : ι → σ')
    (he : Function.Injective e) (he' : Function.Injective e') (hdisj : ∀ x a, e x ≠ e' a)
    (hτ0 : ∀ f, constantCoeff (τ f) = f)
    (h1 : ∀ f, τ'' (i f) = Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.rename e (MvPowerSeries.map i.toRingHom (τ f)))
    (h2 : ∀ a, τ'' (v a) = C (v a) * (1 + X (e' a))) :
    ∃ θ : PowerSeriesHom vk K' ι, (∀ f, θ (i f) = C (i f)) ∧ (∀ a, θ (v a) = C (v a) * (1 + X a)) ∧
      ∀ f n, coeff n (θ f) = coeff (Finsupp.mapDomain e' n) (τ'' f) := by
  classical
  refine ⟨(restrictVariablesAlgHom k he').comp τ'', ?_, ?_, fun f n => rfl⟩
  · intro f
    show restrictVariables e' (τ'' (i f)) = C (i f)
    rw [h1]
    ext n
    rw [coeff_restrictVariables, coeff_C]
    by_cases hn : n = 0
    · subst hn
      rw [if_pos rfl, Finsupp.mapDomain_zero, ← Finsupp.mapDomain_zero (f := e) (M := ℕ),
        coeff_rename_mapDomain he, coeff_map, coeff_zero_eq_constantCoeff_apply, hτ0]
      rfl
    · rw [if_neg hn]
      apply coeff_rename_of_not_exists_mapDomain_eq
      rintro ⟨d₀, hd₀⟩
      obtain ⟨a, ha⟩ := Finsupp.ne_iff.mp hn
      have := congrArg (fun F => F (e' a)) hd₀
      simp only [Finsupp.mapDomain_apply_of_injective he'] at this
      rw [Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨x, hx⟩; exact hdisj x a hx)] at this
      exact ha (by simpa using this.symm)
  · intro a
    show restrictVariables e' (τ'' (v a)) = _
    rw [h2, restrictVariables_mul he', restrictVariables_C he', restrictVariables_add, restrictVariables_one he', restrictVariables_X he']

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.RestrictVariables
