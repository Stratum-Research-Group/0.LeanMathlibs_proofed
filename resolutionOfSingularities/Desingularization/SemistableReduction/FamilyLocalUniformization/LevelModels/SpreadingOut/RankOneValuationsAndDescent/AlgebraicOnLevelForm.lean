import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FormFieldSubalgebraEquiv
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleChartLift

variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem isAlgebraicOn_of_isLevelFormPresentation (p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE K) (A₀ : Subalgebra g.vE.integer K) (hAlg : p.IsAlgebraicOn A₀)
    (s₀ : Finset K) (hs₀ : Algebra.adjoin g.vE.integer (s₀ : Set K) = A₀)
    (c₀ : g.Eb) (b₀ : K) (hc₀ : c₀ ≠ 0) (hb₀ : b₀ ∈ A₀) (hcb : algebraMap g.Eb K c₀ = p.T * b₀) :
    ∃ F : Finset K, (∀ x ∈ s₀, x ∈ F) ∧ (∀ x ∈ F, x ∈ A₀) ∧
      ∀ (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (B₁ : Subalgebra kk L.formField), B₁ ≤ L.comapSubalgebra A₀ → Desingularization.SemistableReduction.LevelSubrings.IsLocalizationAtUnits L (L.comapSubalgebra A₀) B₁ →
        (∀ x ∈ F, ∃ r ∈ B₁, L.incl r = x) → (∀ r ∈ B₁, r ∈ Algebra.adjoin kk (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleChartLift.generatorSet L B₁ s₀)) →
        (∀ u ∈ B₁, u ≠ 0 → u ∈ L.subfieldIntegers → u⁻¹ ∈ L.subfieldIntegers → ∃ c : kk, c ≠ 0 ∧ ∃ y ∈ B₁, u = algebraMap kk L.formField c + L.formUniformizer * y) →
        L.formUniformizer ∈ B₁ → ∀ p' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk L.formField, Desingularization.SemistableReduction.LevelSubrings.IsLevelFormPresentation L p p' → p'.T ∈ B₁ →
        (∃ (n : ℕ) (b' : L.formField), b' ∈ B₁ ∧ L.formUniformizer ^ n = p'.T * b') → p'.IsAlgebraicOn B₁ := by
  obtain ⟨hTA, Bc, s, t, hco, hsX, htX, hsC, htC, hsE, htE, hres⟩ := hAlg
  obtain ⟨F, Y, hs₀F, hFA, htop, hW⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleChartLift.exists_etale_descent_to_formField p A₀ Bc s t hsX htX hsC htC hsE htE hco s₀
    (fun x hx => hs₀ ▸ Algebra.subset_adjoin hx)
  refine ⟨F, hs₀F, hFA, ?_⟩
  intro L B₁ hle hmod hF hgen hunit hpB p' hdn hT'B hrad
  obtain ⟨s₁, t₁, hs₁E, ht₁E, hs₁, ht₁, hlev⟩ := hW L B₁ hle hF hgen
  obtain ⟨n, b', hb', hpn⟩ := hrad
  obtain ⟨N', τ', id0', T', ε', fixT'⟩ := p'
  obtain ⟨hN, hT', -, hτ⟩ := hdn
  dsimp only at hN hT' hτ hT'B hpn
  subst hN
  have hτ' : ∀ y : L.formField, MvPowerSeries.map L.incl (τ' y) = p.τ (L.incl y) := by
    intro y; ext d
    rw [coeff_map, hτ]
    have hd : Finsupp.equivMapDomain (finCongr (rfl : p.N = p.N)) d = d := by
      ext i; simp
    rw [hd]
  have hinj := Desingularization.SemistableReduction.LevelSubrings.EtaleDescent.map_injective (σ := Fin p.N) L.incl L.incl.injective
  have hcst : ∀ r : B₁, ((s₁ (MvPolynomial.C r) : Bc) : MvPowerSeries (Fin p.N) K) = C (L.incl r) := by
    intro r; rw [hs₁, MvPolynomial.map_C, hsC]; rfl
  obtain ⟨Bf, e, he, hco⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleChartLift.exists_formField_subalgebra_equiv L B₁ Bc _ hlev (fun c => ⟨s₁ (MvPolynomial.C (algebraMap kk B₁ c)), hcst _⟩)
  refine ⟨hT'B, Bf, e.toRingHom.comp s₁, e.toRingHom.comp t₁, hco, ?_, ?_, ?_, ?_,
    RingHom.Etale.respectsIso.1 s₁ e hs₁E, RingHom.Etale.respectsIso.1 t₁ e ht₁E, ?_⟩
  · intro i
    apply hinj
    show MvPowerSeries.map L.incl ((e (s₁ (MvPolynomial.X i)) : Bf) : MvPowerSeries (Fin p.N) L.formField) = _
    rw [he, hs₁, MvPolynomial.map_X, hsX, MvPowerSeries.map_X]
  · intro i
    apply hinj
    show MvPowerSeries.map L.incl ((e (t₁ (MvPolynomial.X i)) : Bf) : MvPowerSeries (Fin p.N) L.formField) = _
    rw [he, ht₁, MvPolynomial.map_X, htX, MvPowerSeries.map_X]
  · intro a
    apply hinj
    show MvPowerSeries.map L.incl ((e (s₁ (MvPolynomial.C a)) : Bf) : MvPowerSeries (Fin p.N) L.formField) = _
    rw [he, hcst, MvPowerSeries.map_C]
  · intro a
    apply hinj
    show MvPowerSeries.map L.incl ((e (t₁ (MvPolynomial.C a)) : Bf) : MvPowerSeries (Fin p.N) L.formField) = MvPowerSeries.map L.incl (τ' a)
    rw [he, ht₁, MvPolynomial.map_C, htC, hτ']; rfl
  · intro qf hqf hTqf bf
    have hq : (qf.comap e.toRingHom).IsPrime := Ideal.comap_isPrime _ _
    have hTq : s₁ (MvPolynomial.C ⟨T', hT'B⟩) ∈ qf.comap e.toRingHom := by
      refine hTqf _ (hinj ?_)
      show MvPowerSeries.map L.incl ((e (s₁ (MvPolynomial.C ⟨T', hT'B⟩)) : Bf) : MvPowerSeries (Fin p.N) L.formField) = _
      rw [he, hcst, MvPowerSeries.map_C]
    obtain ⟨⟨n1, d1, h1, h1'⟩, ⟨n2, d2, h2, h2'⟩⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleChartLift.exists_fraction_of_radius_mem_prime p A₀ Bc s t hsC htC hres s₀ hs₀ Y htop hTA c₀ b₀ hc₀ hb₀ hcb L B₁ hle hmod
      (fun x hx => hF x (hs₀F x hx)) hunit T' hT'B hT' hpB n b' hb' hpn _ (fun y hy => Desingularization.SemistableReduction.LevelSubrings.EtaleChartLift.mem_generatedSubring_of_mem s Y _ hy) (fun i => Desingularization.SemistableReduction.LevelSubrings.EtaleChartLift.map_X_mem_generatedSubring s Y _ i)
      s₁ t₁ hs₁ ht₁ hlev (qf.comap e.toRingHom) hq hTq (e.symm bf)
    refine ⟨⟨n1, d1, h1, ?_⟩, ⟨n2, d2, h2, ?_⟩⟩
    · have : e (s₁ d1 * e.symm bf - s₁ n1) ∈ qf := h1'
      rwa [RingEquiv.map_sub, map_mul, e.apply_symm_apply] at this
    · have : e (t₁ d2 * e.symm bf - t₁ n2) ∈ qf := h2'
      rwa [RingEquiv.map_sub, map_mul, e.apply_symm_apply] at this

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleChartLift
