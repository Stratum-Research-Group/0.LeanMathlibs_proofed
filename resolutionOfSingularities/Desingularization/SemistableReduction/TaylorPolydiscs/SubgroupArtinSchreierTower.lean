import Desingularization.SemistableReduction.TaylorPolydiscs.SubgroupTuples
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.SubstitutionGroup

theorem exists_subgroup_isArtinSchreierTower {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {j : ℕ} {P : Type u}
    [NormedField P] [IsUltrametricDist P] [Algebra k P] [CharP P p] [CompleteSpace P]
    (hT : TowerProperties.{u} p) (hC : OrderPAutIsTranslation.{u} p) (hD : ConstantDisplacementOnQuotient k p) (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P)
    {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {Δ : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} {ρ : ℝ} (hρ : ρ < 1) (hΔ : IsFreeAutGroup Δ ρ)
    (hβ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousEverywhere k β Δ) {N : ℕ} (hN : Nat.card Δ = p ^ N) :
    ∀ n ≤ N, ∃ H : @Subgroup Δ (compGroup hΔ), Nat.card H = p ^ n ∧ ∃ w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P,
      IsArtinSchreierTower p n w ∧ InvariantsGeneratedBy (subgroupTuples hΔ H) w ∧ (n ≠ 0 → ‖jacobianAtOrigin w‖ ≤ ρ ^ (p - 1)) := by
  letI := compGroup hΔ
  haveI : Finite Δ := hΔ.fin.to_subtype
  have pp : p.Prime := Fact.out
  have hM : IsMaximalValuedField P := ⟨hP.ac, hP.sph, hP.onto⟩
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨⊥, by simp, fun m => X m, IsArtinSchreierTower.base _ isAutFixingOrigin_X, invariantsGeneratedBy_subgroupTuples_bot hΔ, fun h => absurd rfl h⟩
  | succ n ih =>
    intro hn
    obtain ⟨H, hH, w, hw, hinv, -⟩ := ih (by omega)
    obtain ⟨K, hK, hHK⟩ := Sylow.exists_subgroup_card_pow_succ
      (by rw [hN]; exact pow_dvd_pow p hn) hH
    have hlt : H < K := by
      refine lt_of_le_of_ne hHK fun h => ?_
      rw [h, hK] at hH
      have := Nat.pow_right_injective pp.two_le hH
      omega
    obtain ⟨σ, hσK, hσH⟩ := SetLike.exists_of_lt hlt
    set Nn := H.subgroupOf K with hNn
    have hNcard : Nat.card Nn = p ^ n := by
      rw [← hH]; exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHK).toEquiv
    have hidx : Nn.index = p := by
      have := Nn.card_mul_index
      rw [hNcard, hK, pow_succ] at this
      exact Nat.eq_of_mul_eq_mul_left (pow_pos pp.pos n) this
    have hnormal : Nn.Normal := Subgroup.normal_of_index_eq_minFac_card
      (by rw [hidx, hK, Nat.Prime.pow_minFac pp (by omega)])
    have hσp : σ ^ p ∈ H := by
      have h1 : ((QuotientGroup.mk (⟨σ, hσK⟩ : K) : K ⧸ Nn)) ^ p = 1 := by
        rw [← hidx]; exact pow_card_eq_one'
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at h1
      simpa using h1
    have hnorm : ∀ γ ∈ subgroupTuples hΔ H, ∃ γ' ∈ subgroupTuples hΔ H, ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp γ (σ.1 m) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ.1 (γ' m) := by
      rintro _ ⟨x, hx, rfl⟩
      have hxN : (⟨x, hHK hx⟩ : K) ∈ Nn := by rw [Subgroup.mem_subgroupOf]; exact hx
      have hc := hnormal.conj_mem _ hxN (⟨σ, hσK⟩ : K)⁻¹
      rw [Subgroup.mem_subgroupOf, inv_inv] at hc
      simp only [Subgroup.coe_mul, Subgroup.coe_inv] at hc
      refine ⟨(σ⁻¹ * x * σ).1, ⟨_, hc, rfl⟩, fun m => ?_⟩
      have e : x * σ = σ * (σ⁻¹ * x * σ) := by group
      exact congrFun (congrArg Subtype.val e) m
    have hσΓ : σ.1 ∉ subgroupTuples hΔ H := fun h => hσH ((val_mem_subgroupTuples_iff hΔ H σ).1 h)
    obtain ⟨hwQ, -, -, -⟩ := hT j P hM n w hw
    have hord : ∀ m, (Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ.1)^[p] (w m) = w m := by
      intro m
      have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (w m) := isBounded_of_isIntegral (hwQ.1 m).1
      rw [← comp_pow hΔ σ hb p]
      have hwS : HasSubst w := hasSubst_of_constantCoeff_zero fun m => (hwQ.1 m).2
      have := (hinv (w m) hb).2 ⟨X m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m, (subst_X hwS m).symm⟩
      exact this _ ⟨σ ^ p, hσp, rfl⟩
    have hKc : ∀ f, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ((∀ δ ∈ subgroupTuples hΔ K, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ f = f) ↔
        (∀ δ ∈ subgroupTuples hΔ H, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ f = f) ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ.1 f = f) := by
      intro f hf
      rw [invariant_subgroupTuples_iff_le_stabilizer hΔ K hf, invariant_subgroupTuples_iff_le_stabilizer hΔ H hf]
      constructor
      · intro h; exact ⟨hHK.trans h, h hσK⟩
      · rintro ⟨h1, h2⟩
        have hLK : H ⊔ Subgroup.zpowers σ ≤ K := sup_le hHK ((Subgroup.zpowers_le).2 hσK)
        have hLeSupZpowers : H ≤ H ⊔ Subgroup.zpowers σ := le_sup_left
        have hσL : σ ∈ H ⊔ Subgroup.zpowers σ := (le_sup_right : Subgroup.zpowers σ ≤ _)
          (Subgroup.mem_zpowers σ)
        obtain ⟨e, he, hLc⟩ := (Nat.dvd_prime_pow pp).1 (hK ▸ Subgroup.card_dvd_of_le hLK)
        have hne : n ≤ e := by
          have := Subgroup.card_dvd_of_le hLeSupZpowers
          rw [hH, hLc] at this
          exact (Nat.pow_dvd_pow_iff_le_right pp.one_lt).1 this
        have hKL : K = H ⊔ Subgroup.zpowers σ := by
          rcases Nat.lt_or_ge e (n + 1) with h | h
          · have he' : e = n := by omega
            have heq := Subgroup.eq_of_le_of_card_ge hLeSupZpowers (by rw [hLc, hH, he'])
            exact absurd (by rw [heq]; exact hσL) hσH
          · symm
            exact Subgroup.eq_of_le_of_card_ge hLK
              (by rw [hK, hLc]; exact Nat.pow_le_pow_right pp.pos h)
        rw [hKL]; exact sup_le h1 ((Subgroup.zpowers_le).2 h2)
    obtain ⟨w', hw', hinv', hlin⟩ := exists_isArtinSchreierTower_succ hT hC hD hP hρ hΔ hβ (subgroupTuples_subset hΔ H) (isFreeAutGroup_subgroupTuples hΔ H)
      hw hinv σ.2 hσΓ hnorm hord hKc
    exact ⟨K, hK, w', hw', hinv', fun _ => hlin⟩

end Desingularization.SemistableReduction.UniversalPolydiscs.SubstitutionGroup
