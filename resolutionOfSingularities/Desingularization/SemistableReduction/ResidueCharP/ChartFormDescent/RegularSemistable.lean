import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.SemistableChartForm
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

def IsRegularSemistableLocalRing (S : Type u) [CommRing S] (ϖ : S) : Prop :=
  IsRegularLocalRing S ∧ (¬ IsUnit ϖ →
    ∃ (m : ℕ) (z : Fin m → S) (I : Finset (Fin m)) (e : Sˣ), I.Nonempty ∧
      (∀ x : S, x ∈ Ideal.span (Set.range z) ↔ ¬ IsUnit x) ∧ ringKrullDim S = m ∧ ϖ = (e : S) * ∏ i ∈ I, z i)

def StandardModelRegularSemistable : Prop :=
  ∀ (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (ϖ : O), Irreducible ϖ →
    ∀ (r c s : ℕ) (𝔭 : Ideal (Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing O r c s ϖ)) [𝔭.IsPrime],
      IsRegularSemistableLocalRing (Localization.AtPrime 𝔭) (algebraMap (Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing O r c s ϖ) (Localization.AtPrime 𝔭)
        (algebraMap O (Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing O r c s ϖ) ϖ))

def RegularSemistableOfEtale : Prop :=
  ∀ (A B : Type u) [CommRing A] [CommRing B] [IsNoetherianRing A] (φ : A →+* B), φ.Etale →
    ∀ (𝔮 : Ideal B) [𝔮.IsPrime] (ϖ : A),
    IsRegularSemistableLocalRing (Localization.AtPrime (𝔮.comap φ)) (algebraMap A (Localization.AtPrime (𝔮.comap φ)) ϖ) →
    IsRegularSemistableLocalRing (Localization.AtPrime 𝔮) (algebraMap B (Localization.AtPrime 𝔮) (φ ϖ))

def IsDiscreteValuationRingIntegerOfDiscrete : Prop :=
  ∀ (k : Type u) [Field k] (vk : Valuation k ℝ≥0) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk], Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.E₀ vk = ⊤ →
    IsDiscreteValuationRing vk.integer ∧
      ∀ h : vk (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ≤ 1, Irreducible (⟨Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk, h⟩ : vk.integer)

def LogChartRingIsoStandardModel : Prop :=
  ∀ (k : Type u) [Field k] (vk : Valuation k ℝ≥0) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk], Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.E₀ vk = ⊤ →
    ∀ (h : vk (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ≤ 1) (K : Type u) [Field K] [Algebra k K] (r c d : ℕ) (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K),
      Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogMonomialsLinearIndependent (k := k) e (standardSimplexMonoid vk (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) r) y W →
      ∃ f : Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing vk.integer r c d ⟨Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk, h⟩ ≃ₐ[vk.integer]
          Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra (vk := vk) e (standardSimplexMonoid vk (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) r) y W,
        (∀ i : Fin r, ((f (Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing.semistableVar vk.integer r c d _ i.succ) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra (vk := vk) e _ y W) : K) = e i) ∧
        (∀ j, ((f (Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing.smallVar vk.integer r c d _ j) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra (vk := vk) e _ y W) : K) = y j) ∧
        (∀ l, ((f (Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing.residueVar vk.integer r c d _ l) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra (vk := vk) e _ y W) : K) = W l)

def RegularSemistableOfLocalizationAtPrime : Prop :=
  ∀ (k : Type u) [Field k] (vk : Valuation k ℝ≥0) (K : Type u) [Field K] [Algebra k K] (A : Subalgebra vk.integer K)
    (𝔮 : Ideal A) [𝔮.IsPrime] (ϖ : A),
    IsRegularSemistableLocalRing (Localization.AtPrime 𝔮) (algebraMap A (Localization.AtPrime 𝔮) ϖ) → IsRegularAndSemistableAt (ϖ : K) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A 𝔮)

theorem regularSemistableOfSemistableLogChart_of_standardModel (h0 : IsDiscreteValuationRingIntegerOfDiscrete.{u}) (h1 : StandardModelRegularSemistable.{u}) (h2 : RegularSemistableOfEtale.{u}) (h3 : LogChartRingIsoStandardModel.{u}) (h4 : RegularSemistableOfLocalizationAtPrime.{u}) :
    RegularSemistableOfSemistableLogChart.{u} := by
  intro k _ vk _ htop K _ _ π A r c d e y W hlog S hS
  obtain ⟨-, -, ⟨hPA, het⟩, hind, -⟩ := hlog
  obtain ⟨𝔮, h𝔮, rfl⟩ := hS
  have hle : vk (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ≤ 1 := (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.lt (vk := vk)).le
  obtain ⟨hdvr, hirr⟩ := h0 k vk htop
  obtain ⟨f, -⟩ := h3 k vk htop hle K r c d e y W hind
  have hφ : ((Subalgebra.inclusion hPA).toRingHom.comp f.toRingEquiv.toRingHom).Etale :=
    RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective (f := f.toRingEquiv.toRingHom) f.toRingEquiv.bijective) het
  have key := h2 _ _ _ hφ 𝔮 (algebraMap vk.integer _ ⟨Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk, hle⟩)
    (h1 vk.integer ⟨Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk, hle⟩ (hirr hle) r c d _)
  have e1 : ((Subalgebra.inclusion hPA).toRingHom.comp f.toRingEquiv.toRingHom)
      (algebraMap vk.integer _ ⟨Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk, hle⟩) = algebraMap vk.integer A ⟨Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk, hle⟩ := by
    have hc := f.commutes (⟨Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk, hle⟩ : vk.integer)
    show (Subalgebra.inclusion hPA) (f (algebraMap vk.integer _ _)) = _
    rw [hc]
    exact (Subalgebra.inclusion hPA).commutes _
  rw [e1] at key
  exact h4 k vk K A 𝔮 _ key

def MvPolynomialIsRegularAtPrime : Prop :=
  ∀ (k : Type u) [Field k] (n : ℕ) (𝔭 : Ideal (MvPolynomial (Fin n) k)) [𝔭.IsPrime], IsRegularLocalRing (Localization.AtPrime 𝔭)

def GenericFiberChartRingIsMvPolynomial : Prop :=
  ∀ (k : Type u) [Field k] (vk : Valuation k ℝ≥0) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (K : Type u) [Field K] [Algebra k K] (c d : ℕ)
    (y : Fin c → K) (W : Fin d → K),
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogMonomialsLinearIndependent (k := k) (r := 0) (fun i => i.elim0) Set.univ y W →
    (∃ f : MvPolynomial (Fin (c + d)) k →+* Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra (vk := vk) (r := 0) (fun i => i.elim0) Set.univ y W, Function.Bijective f) ∧
      ∀ a : k, algebraMap k K a ∈ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra (vk := vk) (r := 0) (fun i => i.elim0) Set.univ y W

def ChartLeLocalizationAt : Prop :=
  ∀ (k : Type u) [Field k] (vk : Valuation k ℝ≥0) (K : Type u) [Field K] [Algebra k K] (A : Subalgebra vk.integer K)
    (𝔮 : Ideal A), A ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A 𝔮

theorem regularOfGenericFiberChart_of_mvPolynomial (h1 : MvPolynomialIsRegularAtPrime.{u}) (h2 : RegularSemistableOfEtale.{u}) (h3 : GenericFiberChartRingIsMvPolynomial.{u}) (h4 : RegularSemistableOfLocalizationAtPrime.{u}) (h5 : ChartLeLocalizationAt.{u}) :
    RegularOfGenericFiberChart.{u} := by
  intro k _ vk _ K _ _ π A c d y W hlog S hS
  obtain ⟨-, -, ⟨hPA, het⟩, hind, -⟩ := hlog
  obtain ⟨𝔮, h𝔮, rfl⟩ := hS
  obtain ⟨⟨f, hf⟩, hk⟩ := h3 k vk K c d y W hind
  have hφ : ((Subalgebra.inclusion hPA).toRingHom.comp f).Etale :=
    RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective hf) het
  have key := h2 _ _ _ hφ 𝔮 1 ⟨h1 k (c + d) _, fun h => absurd (by rw [map_one]; exact isUnit_one) h⟩
  rw [map_one] at key
  refine ⟨(h4 k vk K A 𝔮 1 key).1, fun a ha => ?_⟩
  have hm : ∀ b : k, algebraMap k K b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A 𝔮 := fun b => h5 k vk K A 𝔮 (hPA (hk b))
  exact ⟨hm a, (map_ne_zero (algebraMap k K)).2 ha, by rw [← map_inv₀]; exact hm a⁻¹⟩

end Desingularization.SemistableReduction.LevelIdeals
