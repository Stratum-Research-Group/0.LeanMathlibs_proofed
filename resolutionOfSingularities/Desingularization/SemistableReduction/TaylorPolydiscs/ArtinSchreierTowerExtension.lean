import Desingularization.SemistableReduction.TaylorPolydiscs.ArtinSchreierJacobian
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.SubstitutionGroup

theorem exists_isArtinSchreierTower_succ {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P]
    [IsUltrametricDist P] [Algebra k P] [CharP P p] (hT : TowerProperties.{u} p) (hC : OrderPAutIsTranslation.{u} p)
    (hD : ConstantDisplacementOnQuotient k p) (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {Δ Γ Γ' : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)}
    {ρ : ℝ} (hρ : ρ < 1) (hΔ : IsFreeAutGroup Δ ρ) (hβ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousEverywhere k β Δ) (hΓ : Γ ⊆ Δ) (hΓf : IsFreeAutGroup Γ ρ)
    {r : ℕ} {w σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : IsArtinSchreierTower p r w) (hinv : InvariantsGeneratedBy Γ w) (hσ : σ ∈ Δ)
    (hσΓ : σ ∉ Γ) (hnorm : ∀ γ ∈ Γ, ∃ γ' ∈ Γ, ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp γ (σ m) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (γ' m))
    (hord : ∀ m, (Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ)^[p] (w m) = w m)
    (hK : ∀ f, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ((∀ δ ∈ Γ', Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ f = f) ↔ (∀ δ ∈ Γ, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ f = f) ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ f = f)) :
    ∃ w' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, IsArtinSchreierTower p (r + 1) w' ∧ InvariantsGeneratedBy Γ' w' ∧ ‖jacobianAtOrigin w'‖ ≤ ρ ^ (p - 1) := by
  haveI := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hP.sph
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hM : IsMaximalValuedField P := ⟨hP.ac, hP.sph, hP.onto⟩
  obtain ⟨τ, a₀, hτA, hτw, hτ0, hτρ, hτd⟩ :=
    hD j P hP β Δ Γ ρ r w σ hρ hΔ hβ hΓ hΓf hw hinv hσ hσΓ hnorm
  obtain ⟨hwQ, hwI, hwC, -⟩ := hT j P hM r w hw
  have hw0 : ∀ m, constantCoeff (w m) = 0 := fun m => (hwQ.1 m).2
  have hwAd : IsIntegralOpenDiscTuple w := fun m => ⟨(hwQ.1 m).1, by rw [hw0]; simp⟩
  have hwS : HasSubst w := hasSubst_of_constantCoeff_zero hw0
  have hsc : ∀ g, subst w g = Desingularization.NonarchimedeanAnalysis.Polydisc.comp w g := fun g => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hw0 g).symm
  have hτAd : IsIntegralOpenDiscTuple τ := isIntegralOpenDiscTuple_of_isAut hτA
  have hσAd : IsIntegralOpenDiscTuple σ := isIntegralOpenDiscTuple_of_mem hΔ hσ
  have chain : ∀ g, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (subst w g) = subst w (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ g) := by
    intro g hg
    rw [hsc, hsc, comp_comp hσAd hwAd hg, comp_comp hwAd hτAd hg]
    congr 1; funext m; show Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (w m) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (τ m); rw [hτw, hsc]
  have inj : ∀ a b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs a → Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs b → subst w a = subst w b → a = b := by
    intro a b ha hb h
    have hab := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub ha hb
    rw [← sub_eq_zero, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_eq_zero_iff hab, ← (hwI _ hab).2, subst_sub hwS, h, sub_self,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero]
  have iter : ∀ (i : ℕ) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g →
      Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs ((Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ)^[i] g) ∧ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ)^[i] (subst w g) = subst w ((Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ)^[i] g) := by
    intro i
    induction i with
    | zero => intro g hg; exact ⟨hg, rfl⟩
    | succ i ih =>
      intro g hg
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, chain g hg]
      exact ih _ (isBounded_comp hτAd hg)
  have hτp : ∀ m, (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ)^[p] (X m) = X m := by
    intro m
    apply inj _ _ (iter p _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)).1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)
    rw [← (iter p _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)).2, subst_X hwS, hord]
  obtain ⟨v, a, π, hv, hπ, hcyc, hinvτ⟩ := hC j P hM τ a₀ hτA hτ0 hτd hτp
  have hπne : π ≠ 0 := by
    intro h; rw [h, norm_zero] at hπ; exact hτ0 (norm_eq_zero.1 hπ.symm)
  have hπρ : ‖π‖ ≤ ρ := hπ ▸ hτρ
  have hπ1 : ‖π‖ < 1 := hπρ.trans_lt hρ
  have hASs : HasSubst (artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
    hasSubst_of_constantCoeff_zero (constantCoeff_artinSchreierSubst p hp0 a · π)
  set u₁ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => subst v (subst (artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    with hu₁def
  have hu₁ : IsArtinSchreierTower p 1 u₁ :=
    IsArtinSchreierTower.step 0 v a π (fun m => X m) (IsArtinSchreierTower.base v hv) hπne hπ1 isAutFixingOrigin_X
  have hu₁eq : (fun m => subst v (artinSchreierSubst p a π m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = u₁ := by
    funext m; simp only [hu₁def]; rw [subst_X hASs]
  obtain ⟨huQ, huI, -, -⟩ := hT j P hM 1 u₁ hu₁
  have hu0 : ∀ m, constantCoeff (u₁ m) = 0 := fun m => (huQ.1 m).2
  have huS : HasSubst u₁ := hasSubst_of_constantCoeff_zero hu0
  have huAd : IsIntegralOpenDiscTuple u₁ := fun m => ⟨(huQ.1 m).1, by rw [hu0]; simp⟩
  refine ⟨fun m => subst w (u₁ m), hwC 1 u₁ hu₁, ?_, ?_⟩
  · intro f hf
    constructor
    · intro hfi
      obtain ⟨hΓi, hσi⟩ := (hK f hf).1 hfi
      obtain ⟨g, hg, rfl⟩ := (hinv f hf).1 hΓi
      have h1 : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ g = g := inj _ _ (isBounded_comp hτAd hg) hg (by rw [← chain g hg, hσi])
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
    have hvAd : IsIntegralOpenDiscTuple v := isIntegralOpenDiscTuple_of_isAut hv.1
    have e1 : (fun m => subst w (u₁ m)) = tupleComp w u₁ := by
      funext m; exact hsc _
    have e2 : u₁ = tupleComp v (artinSchreierSubst p a π) := by
      rw [← hu₁eq]; funext m; exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hv0 _).symm
    rw [e1, jacobianAtOrigin_tupleComp hwAd hw0 huAd, e2, jacobianAtOrigin_tupleComp hvAd hv0 (isIntegralOpenDiscTuple_artinSchreierSubst p hp0 a hπ1.le), jacobianAtOrigin_artinSchreierSubst,
      norm_mul, norm_mul, norm_neg, norm_pow]
    have hlv : ‖jacobianAtOrigin v‖ = 1 := by rw [jacobianAtOrigin_eq_constantCoeff_jac]; exact hv.1.2
    rw [hlv, mul_one]
    have hlw := norm_jacobianAtOrigin_le_one fun m => (hwQ.1 m).1
    calc ‖π‖ ^ (p - 1) * ‖jacobianAtOrigin w‖ ≤ ‖π‖ ^ (p - 1) * 1 :=
          mul_le_mul_of_nonneg_left hlw (pow_nonneg (norm_nonneg _) _)
      _ ≤ ρ ^ (p - 1) := by rw [mul_one]; exact pow_le_pow_left₀ (norm_nonneg _) hπρ _

end Desingularization.SemistableReduction.UniversalPolydiscs.SubstitutionGroup
