import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.RootLinearPart
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction

theorem exists_approximation_succ {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P]
    [IsUltrametricDist P] [Algebra k P] [CharP P p] (hT : towerOfExtensions.{u} p) (hC : cyclicLayer.{u} p)
    (hD : constantDisplacement k p) (hP : LargeAction k P) {β : Fin j → series j P} {Δ Γ Γ' : Set (Fin j → series j P)}
    {ρ : ℝ} (hρ : ρ < 1) (hΔ : FreeFiniteAction Δ ρ) (hβ : AllHomsAgree k β Δ) (hΓ : Γ ⊆ Δ) (hΓf : FreeFiniteAction Γ ρ)
    {r : ℕ} {w σ : Fin j → series j P} (hw : IsTower p r w) (hinv : IsInvariantUnder Γ w) (hσ : σ ∈ Δ)
    (hσΓ : σ ∉ Γ) (hnorm : ∀ γ ∈ Γ, ∃ γ' ∈ Γ, ∀ m, comparison γ (σ m) = comparison σ (γ' m))
    (hord : ∀ m, (comparison σ)^[p] (w m) = w m)
    (hK : ∀ f, IsBounded f → ((∀ δ ∈ Γ', comparison δ f = f) ↔ (∀ δ ∈ Γ, comparison δ f = f) ∧ comparison σ f = f)) :
    ∃ w' : Fin j → series j P, IsTower p (r + 1) w' ∧ IsInvariantUnder Γ' w' ∧ ‖linearPart w'‖ ≤ ρ ^ (p - 1) := by
  haveI := completeSpace_of_sphericallyComplete hP.sph
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hM : IsMaximallyComplete P := ⟨hP.ac, hP.sph, hP.onto⟩
  obtain ⟨τ, a₀, hτA, hτw, hτ0, hτρ, hτd⟩ :=
    hD j P hP β Δ Γ ρ r w σ hρ hΔ hβ hΓ hΓf hw hinv hσ hσΓ hnorm
  obtain ⟨hwQ, hwI, hwC, -⟩ := hT j P hM r w hw
  have hw0 : ∀ m, constantCoeff (w m) = 0 := fun m => (hwQ.1 m).2
  have hwAd : IsAdmissible w := fun m => ⟨(hwQ.1 m).1, by rw [hw0]; simp⟩
  have hwS : HasSubst w := hasSubst_of_constantCoeff_zero hw0
  have hsc : ∀ g, subst w g = comparison w g := fun g => (comp_eq_subst hw0 g).symm
  have hτAd : IsAdmissible τ := isAdmissibleMap_of_isAutomorphism hτA
  have hσAd : IsAdmissible σ := isAdmissibleMap_of_mem hΔ hσ
  have chain : ∀ g, IsBounded g → comparison σ (subst w g) = subst w (comparison τ g) := by
    intro g hg
    rw [hsc, hsc, comp_comp hσAd hwAd hg, comp_comp hwAd hτAd hg]
    congr 1; funext m; show comparison σ (w m) = comparison w (τ m); rw [hτw, hsc]
  have inj : ∀ a b : series j P, IsBounded a → IsBounded b → subst w a = subst w b → a = b := by
    intro a b ha hb h
    have hab := hasBoundedCoeffs_sub ha hb
    rw [← sub_eq_zero, ← supNorm_eq_zero_iff hab, ← (hwI _ hab).2, subst_sub hwS, h, sub_self,
      supNorm_zero]
  have iter : ∀ (i : ℕ) (g : series j P), IsBounded g →
      IsBounded ((comparison τ)^[i] g) ∧ (comparison σ)^[i] (subst w g) = subst w ((comparison τ)^[i] g) := by
    intro i
    induction i with
    | zero => intro g hg; exact ⟨hg, rfl⟩
    | succ i ih =>
      intro g hg
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, chain g hg]
      exact ih _ (hasBoundedCoeffs_comp hτAd hg)
  have hτp : ∀ m, (comparison τ)^[p] (X m) = X m := by
    intro m
    apply inj _ _ (iter p _ (hasBoundedCoeffs_X m)).1 (hasBoundedCoeffs_X m)
    rw [← (iter p _ (hasBoundedCoeffs_X m)).2, subst_X hwS, hord]
  obtain ⟨v, a, π, hv, hπ, hcyc, hinvτ⟩ := hC j P hM τ a₀ hτA hτ0 hτd hτp
  have hπne : π ≠ 0 := by
    intro h; rw [h, norm_zero] at hπ; exact hτ0 (norm_eq_zero.1 hπ.symm)
  have hπρ : ‖π‖ ≤ ρ := hπ ▸ hτρ
  have hπ1 : ‖π‖ < 1 := hπρ.trans_lt hρ
  have hASs : HasSubst (artinSchreier p a π : Fin j → series j P) :=
    hasSubst_of_constantCoeff_zero (coeff_eq_of_root p hp0 a · π)
  set u₁ : Fin j → series j P := fun m => subst v (subst (artinSchreier p a π : Fin j → series j P) (X m : series j P))
    with hu₁def
  have hu₁ : IsTower p 1 u₁ :=
    IsTower.step 0 v a π (fun m => X m) (IsTower.base v hv) hπne hπ1 automorphism_id_eq
  have hu₁eq : (fun m => subst v (artinSchreier p a π m : series j P)) = u₁ := by
    funext m; simp only [hu₁def]; rw [subst_X hASs]
  obtain ⟨huQ, huI, -, -⟩ := hT j P hM 1 u₁ hu₁
  have hu0 : ∀ m, constantCoeff (u₁ m) = 0 := fun m => (huQ.1 m).2
  have huS : HasSubst u₁ := hasSubst_of_constantCoeff_zero hu0
  have huAd : IsAdmissible u₁ := fun m => ⟨(huQ.1 m).1, by rw [hu0]; simp⟩
  refine ⟨fun m => subst w (u₁ m), hwC 1 u₁ hu₁, ?_, ?_⟩
  · intro f hf
    constructor
    · intro hfi
      obtain ⟨hΓi, hσi⟩ := (hK f hf).1 hfi
      obtain ⟨g, hg, rfl⟩ := (hinv f hf).1 hΓi
      have h1 : comparison τ g = g := inj _ _ (hasBoundedCoeffs_comp hτAd hg) hg (by rw [← chain g hg, hσi])
      obtain ⟨h, hh, rfl⟩ := (hinvτ g hg).1 (by
        intro δ hδ; rw [Set.mem_singleton_iff.1 hδ]; exact h1)
      refine ⟨h, hh, ?_⟩
      rw [hu₁eq, subst_comp_subst_apply huS hwS]
    · rintro ⟨h, hh, rfl⟩
      have hgb := (huI h hh).1
      rw [← subst_comp_subst_apply huS hwS] at hf ⊢
      apply (hK _ hf).2
      refine ⟨(hinv _ hf).2 ⟨_, hgb, rfl⟩, ?_⟩
      rw [chain _ hgb, (hinvτ _ hgb).2 ⟨h, hh, by rw [hu₁eq]⟩ τ rfl]
  · have hv0 : ∀ m, constantCoeff (v m) = 0 := hv.2
    have hvAd : IsAdmissible v := isAdmissibleMap_of_isAutomorphism hv.1
    have e1 : (fun m => subst w (u₁ m)) = comp w u₁ := by
      funext m; exact hsc _
    have e2 : u₁ = comp v (artinSchreier p a π) := by
      rw [← hu₁eq]; funext m; exact (comp_eq_subst hv0 _).symm
    rw [e1, linearPart_comp hwAd hw0 huAd, e2, linearPart_comp hvAd hv0 (adjoin_root_eq p hp0 a hπ1.le), linearPart_root,
      norm_mul, norm_mul, norm_neg, norm_pow]
    have hlv : ‖linearPart v‖ = 1 := by rw [linearPart_eq]; exact hv.1.2
    rw [hlv, mul_one]
    have hlw := norm_linearPart_le fun m => (hwQ.1 m).1
    calc ‖π‖ ^ (p - 1) * ‖linearPart w‖ ≤ ‖π‖ ^ (p - 1) * 1 :=
          mul_le_mul_of_nonneg_left hlw (pow_nonneg (norm_nonneg _) _)
      _ ≤ ρ ^ (p - 1) := by rw [mul_one]; exact pow_le_pow_left₀ (norm_nonneg _) hπρ _

end Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction
