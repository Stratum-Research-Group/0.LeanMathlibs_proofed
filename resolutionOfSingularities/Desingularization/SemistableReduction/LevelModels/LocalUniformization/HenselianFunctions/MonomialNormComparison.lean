import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.BallPointCompatibilityOnChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ToricUnitBallPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BoundedMonomialSums
namespace BallDynamics
namespace BallPointCompatibility
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

section
variable {L : IntermediateField k Ω}

theorem isMonomial_of_norm_eq_one (C : ValuationChart (normValuation Ω) L) {e : Ω} (he : e ∈ C.R) (h1 : ‖e‖ = 1) : C.IsMonomial e :=
  C.isMonomial_of_valuation_eq_one he (NNReal.eq h1)

theorem isMonomial_boundaryCoord (C : ValuationChart (normValuation Ω) L) (i : Fin C.r) : C.IsMonomial (C.x i) := C.isMonomial_boundaryCoord i

theorem isMonomial_mul (C : ValuationChart (normValuation Ω) L) {f g : Ω} (hf : C.IsMonomial f) (hg : C.IsMonomial g) :
    C.IsMonomial (f * g) := hf.mul hg

theorem isMonomial_zpow (C : ValuationChart (normValuation Ω) L) {f : Ω} (hf : C.IsMonomial f) (n : ℤ) : C.IsMonomial (f ^ n) :=
  hf.zpow n

theorem isMonomial_prod (C : ValuationChart (normValuation Ω) L) {ι : Type*} (s : Finset ι) (f : ι → Ω)
    (h : ∀ i ∈ s, C.IsMonomial (f i)) :
    C.IsMonomial (∏ i ∈ s, f i) := ValuationChart.IsMonomial.prod s h

theorem isMonomial_of_isRefinedBy {C C' : ValuationChart (normValuation Ω) L} (h : C.IsRefinedBy C') {f : Ω} (hf : C.IsMonomial f) : C'.IsMonomial f :=
  hf.of_ring_le h.1.1 h.2

theorem hasMonomialDenominatorsOver_trans (C : ValuationChart (normValuation Ω) L) {A A' : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω}
    (h1 : C.HasMonomialDenominatorsOver A')
    (h2 : ∀ g ∈ A', ∃ m ∈ A, C.IsMonomial m ∧ g * m ∈ A) (hA : A ≤ C.R) : C.HasMonomialDenominatorsOver A := by
  refine ⟨hA, fun f hf => ?_⟩
  obtain ⟨b, hb, hbm, hfb⟩ := h1.2 f hf
  obtain ⟨m, hm, hmm, hbmA⟩ := h2 b hb
  obtain ⟨m'', hm'', hmm'', hfbm⟩ := h2 _ hfb
  refine ⟨b * m * m'', mul_mem hbmA hm'', (hbm.mul hmm).mul hmm'', ?_⟩
  have : f * (b * m * m'') = f * b * m'' * m := by ring
  rw [this]; exact mul_mem hfbm hm

theorem exists_isMonomial_mul_mem_of_mem_sup_adjoin (C : ValuationChart (normValuation Ω) L) (A B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (s : Set Ω)
    (hB : ∀ g ∈ B, ∃ m ∈ A, C.IsMonomial m ∧ g * m ∈ A)
    (hs : ∀ g ∈ s, ∃ m ∈ A, C.IsMonomial m ∧ g * m ∈ A) :
    ∀ g ∈ B ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) s, ∃ m ∈ A, C.IsMonomial m ∧ g * m ∈ A := by
  let T : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω :=
    { carrier := {g | ∃ m ∈ A, C.IsMonomial m ∧ g * m ∈ A}
      mul_mem' := by
        rintro a b ⟨m, hm, hmm, ham⟩ ⟨m', hm', hmm', hbm⟩
        refine ⟨m * m', mul_mem hm hm', hmm.mul hmm', ?_⟩
        have : a * b * (m * m') = (a * m) * (b * m') := by ring
        rw [this]; exact mul_mem ham hbm
      add_mem' := by
        rintro a b ⟨m, hm, hmm, ham⟩ ⟨m', hm', hmm', hbm⟩
        refine ⟨m * m', mul_mem hm hm', hmm.mul hmm', ?_⟩
        have : (a + b) * (m * m') = (a * m) * m' + (b * m') * m := by ring
        rw [this]; exact add_mem (mul_mem ham hm') (mul_mem hbm hm)
      algebraMap_mem' := fun c => ⟨1, one_mem _, C.isMonomial_one, by
        rw [mul_one]; exact A.algebraMap_mem c⟩ }
  have hle : B ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) s ≤ T :=
    sup_le (fun g hg => hB g hg) (Algebra.adjoin_le fun g hg => hs g hg)
  exact fun g hg => hle hg

end

variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

namespace NormValuationComparison

theorem normValuation_lt_iff_norm_lt (a b : Ω) : normValuation Ω a < normValuation Ω b ↔ ‖a‖ < ‖b‖ := by
  show ‖a‖₊ < ‖b‖₊ ↔ _
  rw [← NNReal.coe_lt_coe, coe_nnnorm, coe_nnnorm]

theorem norm_eq_one_of_normValuation_eq_one {a : Ω} (h : normValuation Ω a = 1) : ‖a‖ = 1 := by
  have := congrArg (fun t : ℝ≥0 => (t : ℝ)) h
  simpa using this

theorem norm_sub_lt_norm_iff_of_eq_mul_unit {πy πz πε y z ε : Ω} (hz : z = ε * y) (hπz : πz = πε * πy) (hε : ‖ε‖ = 1)
    (hd : ‖πε - ε‖ < 1) : ‖πz - z‖ < ‖z‖ ↔ ‖πy - y‖ < ‖y‖ := by
  have hπε : ‖πε‖ = 1 := by
    have e1 : πε = ε + (πε - ε) := by ring
    have hle : ‖πε‖ ≤ 1 := by
      rw [e1]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hε.le hd.le)
    have hge : 1 ≤ ‖πε‖ := by
      have e2 : ε = πε - (πε - ε) := by ring
      refine le_of_not_gt fun hlt => ?_
      have : ‖ε‖ < 1 := by
        rw [e2, sub_eq_add_neg]
        exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
          (max_lt hlt (by rwa [norm_neg]))
      rw [hε] at this; exact lt_irrefl _ this
    exact le_antisymm hle hge
  have hzn : ‖z‖ = ‖y‖ := by rw [hz, norm_mul, hε, one_mul]
  have hdec : πz - z = πε * (πy - y) + (πε - ε) * y := by rw [hz, hπz]; ring
  rcases eq_or_ne y 0 with rfl | hy0
  · rw [hzn, norm_zero]
    exact ⟨fun h => absurd h (not_lt.2 (norm_nonneg _)),
      fun h => absurd h (not_lt.2 (norm_nonneg _))⟩
  have he : ‖(πε - ε) * y‖ < ‖y‖ := by
    rw [norm_mul]; exact mul_lt_of_lt_one_left (norm_pos_iff.2 hy0) hd
  have hdn : ‖πε * (πy - y)‖ = ‖πy - y‖ := by rw [norm_mul, hπε, one_mul]
  rw [hzn, hdec]
  constructor
  · intro h
    have e3 : πε * (πy - y) = (πε * (πy - y) + (πε - ε) * y) + -((πε - ε) * y) := by ring
    rw [← hdn, e3]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt h (by rwa [norm_neg]))
  · intro h
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (by rwa [hdn]) he)

theorem normValuation_apply_sub_lt_iff_of_eq_mul (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω)
    (π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (h1 : ∀ f : S, normValuation Ω (π f - f) < 1) (y z ε : S)
    (hz : (z : Ω) = ε * y) (hε : normValuation Ω (ε : Ω) = 1) :
    normValuation Ω (π z - z) < normValuation Ω (z : Ω) ↔ normValuation Ω (π y - y) < normValuation Ω (y : Ω) := by
  have hzS : z = ε * y := Subtype.ext (by rw [hz]; rfl)
  have hd : ‖π ε - ε‖ < 1 := by
    have := h1 ε
    rw [show (1 : ℝ≥0) = normValuation Ω 1 from (map_one _).symm, normValuation_lt_iff_norm_lt, norm_one] at this
    exact this
  rw [normValuation_lt_iff_norm_lt, normValuation_lt_iff_norm_lt]
  exact norm_sub_lt_norm_iff_of_eq_mul_unit hz (by rw [hzS, map_mul]) (norm_eq_one_of_normValuation_eq_one hε) hd

end NormValuationComparison

theorem domainEqUnitBall_of_localHenselization_eq (Z : LaterGaussExtension Y) (D : ThetaDynamics (ChartPoint Z) (Fin X.e → Ω))
    (C₀ : ValuationChart (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b))
    {L' : IntermediateField k Ω} (C' : ValuationChart (normValuation Ω) L')
    (hL : localHenselization (normValuation Ω) C₀.R = localHenselization (normValuation Ω) C'.R)
    (hr : C'.r = C₀.r)
    (hx : ∀ i, C'.x i / C₀.x (Fin.cast hr i) ∈ localHenselization (normValuation Ω) C₀.R ∧
      normValuation Ω (C'.x i / C₀.x (Fin.cast hr i)) = 1)
    (hball : ∀ (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω), (S : Set Ω) = localHenselization (normValuation Ω) C'.R →
      ∀ P : ChartPoint Z,
      P ∈ D.domain (identityPoint Z) (Y.s' / fun _ => Y.u) ↔ ∃ π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω,
        IsInUnitBall (normValuation Ω) S C'.x π ∧
        (∀ (f : productChartRing X.C₁ a) (z : S), (f : Ω) = z → P.1 f = π z) ∧
        (∀ i (f : productChartRing X.C₁ a), (f : Ω) = a i → ‖P.1 f - a i‖ < 1) ∧
        ∀ i (z : S), (z : Ω) = allVars Z i → P.2 i = π z) :
    DomainEqUnitBall Z D C₀ := by
  intro S hS P
  have hS' : (S : Set Ω) = localHenselization (normValuation Ω) C'.R := hS.trans hL
  rw [hball S hS' P]
  have hk : ∀ π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω,
      IsInUnitBall (normValuation Ω) S C'.x π ↔ IsInUnitBall (normValuation Ω) S C₀.x π := by
    intro π
    have memS : ∀ g, g ∈ localHenselization (normValuation Ω) C₀.R → g ∈ S := fun g hg => by
      rw [← SetLike.mem_coe, hS]; exact hg
    have memS' : ∀ g, g ∈ localHenselization (normValuation Ω) C'.R → g ∈ S := fun g hg => by
      rw [← SetLike.mem_coe, hS']; exact hg
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun i₀ f hf => ?_⟩
      have hci : Fin.cast hr (Fin.cast hr.symm i₀) = i₀ := Fin.ext rfl
      obtain ⟨hεL, hε1⟩ := hx (Fin.cast hr.symm i₀)
      rw [hci] at hεL hε1
      let z : S := ⟨C'.x (Fin.cast hr.symm i₀), memS' _ (mem_localHenselization (C'.x_mem _).1)⟩
      let ε : S := ⟨_, memS _ hεL⟩
      have hz : (z : Ω) = ε * f := by
        show C'.x (Fin.cast hr.symm i₀) = C'.x (Fin.cast hr.symm i₀) / C₀.x i₀ * f
        rw [hf, div_mul_cancel₀ _ (C₀.boundaryCoord_ne_zero i₀)]
      have := (NormValuationComparison.normValuation_apply_sub_lt_iff_of_eq_mul S π h1 f z ε hz hε1).1 (h2 _ z rfl)
      rwa [hf] at this ⊢
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun i f hf => ?_⟩
      obtain ⟨hεL, hε1⟩ := hx i
      let y : S := ⟨C₀.x (Fin.cast hr i), memS _ (mem_localHenselization (C₀.x_mem _).1)⟩
      let ε : S := ⟨_, memS _ hεL⟩
      have hz : (f : Ω) = ε * y := by
        show (f : Ω) = C'.x i / C₀.x (Fin.cast hr i) * C₀.x (Fin.cast hr i)
        rw [hf, div_mul_cancel₀ _ (C₀.boundaryCoord_ne_zero _)]
      have := (NormValuationComparison.normValuation_apply_sub_lt_iff_of_eq_mul S π h1 y f ε hz hε1).2 (h2 _ y rfl)
      rwa [hf] at this ⊢
  exact exists_congr fun π => and_congr_left fun _ => hk π

namespace NormValuationComparison

theorem mem_adjoinParams_of_mem (Z : LaterGaussExtension Y) {g : Ω} (hg : g ∈ K) : g ∈ adjoinParams (adjoinParams K ![Y.u]) Z.b :=
  (le_sup_left : adjoinParams K ![Y.u] ≤ _) ((le_sup_left : K ≤ adjoinParams K ![Y.u]) hg)

theorem isMonomial_extensionEmbedding_and_norm_eq (Z : LaterGaussExtension Y) [CompleteSpace Ω] [IsAlgClosed Ω] {g : Ω} (hg : g ∈ X.C₃.R)
    (hm : X.C₃.IsMonomial g)
    (f : adjoinParams (adjoinParams K ![Y.u]) Z.b) (hf : (f : Ω) = g) :
    Z.R₁.IsMonomial (Z.Qb f) ∧ ‖Z.Qb f‖ = ‖g‖ := by
  have hgK : g ∈ K := X.C₃.mem_field_of_mem_ring hg
  refine ⟨(Z.above f (by rw [hf]; exact hg)).2.2 (by rw [hf]; exact hm), ?_⟩
  let b : chartSubring X.C₃ := ⟨⟨g, hgK⟩, hg⟩
  have h1 : ((inclusion (le_sup_left : K ≤ adjoinParams K ![Y.u]) (b : K) : adjoinParams K ![Y.u]) : Ω) = f := by
    rw [IntermediateField.coe_inclusion]; exact hf.symm
  rw [Z.Qb_Q _ f h1]
  exact norm_embedding_eq_of_isMonomial b hm

end NormValuationComparison

theorem isMonomial_extensionEmbedding_and_norm_lt_one (Z : LaterGaussExtension Y) [CompleteSpace Ω] [IsAlgClosed Ω] (f : adjoinParams (adjoinParams K ![Y.u]) Z.b) (γ : k)
    (hγ : γ ≠ 0) (e : Ω)
    (α : Fin X.C₂.r → ℤ) (β : Fin (Z.m + 1) → ℤ) (he : e ∈ X.C₂.R) (he1 : ‖e‖ = 1)
    (hf : (f : Ω) = algebraMap k Ω γ * e * (∏ j, X.C₂.x j ^ α j) * ∏ l, allVars Z l ^ β l)
    (hf1 : ‖(f : Ω)‖ < 1) :
    Z.R₁.IsMonomial (Z.Qb f) ∧ ‖Z.Qb f‖ < 1 ∧ ‖Z.Qb f‖ = ‖(f : Ω)‖ := by
  have he3 : e ∈ X.C₃.R := (X.h₃ true).le.1.1 he
  have hx3 : ∀ j, X.C₂.x j ∈ X.C₃.R := fun j => (X.h₃ true).le.1.1 (X.C₂.x_mem j).1
  let e' : adjoinParams (adjoinParams K ![Y.u]) Z.b := ⟨e, NormValuationComparison.mem_adjoinParams_of_mem Z (X.C₃.mem_field_of_mem_ring he3)⟩
  let x' : Fin X.C₂.r → adjoinParams (adjoinParams K ![Y.u]) Z.b :=
    fun j => ⟨X.C₂.x j, NormValuationComparison.mem_adjoinParams_of_mem Z (X.C₃.mem_field_of_mem_ring (hx3 j))⟩
  let v' : Fin (Z.m + 1) → adjoinParams (adjoinParams K ![Y.u]) Z.b := fun l => ⟨allVars Z l, variables_mem_adjoinParams Z l⟩
  have hfF : f = algebraMap k _ γ * e' * (∏ j, x' j ^ α j) * ∏ l, v' l ^ β l := by
    apply Subtype.ext
    push_cast
    rw [hf]; rfl
  have hE := NormValuationComparison.isMonomial_extensionEmbedding_and_norm_eq Z he3 (isMonomial_of_norm_eq_one X.C₃ he3 he1) e' rfl
  have hX := fun j => NormValuationComparison.isMonomial_extensionEmbedding_and_norm_eq Z (hx3 j) (isMonomial_of_isRefinedBy (X.h₃ true).le (isMonomial_boundaryCoord X.C₂ j)) (x' j) rfl
  have hV : ∀ l, Z.Qb (v' l) = allVars Z l := fun l => extensionEmbedding_variables Z l (v' l) rfl
  have hVm : ∀ l, Z.R₁.IsMonomial (allVars Z l) := fun l => by
    refine Fin.cases ?_ (fun j => ?_) l
    · exact Z.mono.1
    · exact Z.mono.2 j
  have hQ : Z.Qb f = algebraMap k Ω γ * Z.Qb e' * (∏ j, Z.Qb (x' j) ^ α j) *
      ∏ l, allVars Z l ^ β l := by
    rw [hfF, map_mul, map_mul, map_mul, AlgHom.commutes, map_prod, map_prod]
    simp only [map_zpow₀, hV]
  have hγm : Z.R₁.IsMonomial (algebraMap k Ω γ) :=
    ⟨γ, hγ, 1, Z.R₁.R.one_mem, map_one _, 0, by simp⟩
  have hn : ‖Z.Qb f‖ = ‖(f : Ω)‖ := by
    rw [hQ, hf]
    simp only [norm_mul, norm_prod, norm_zpow, hE.2, fun j => (hX j).2]
  refine ⟨?_, by rw [hn]; exact hf1, hn⟩
  · rw [hQ]
    exact ((hγm.mul hE.1).mul (ValuationChart.IsMonomial.prod _ fun j _ => (hX j).1.zpow _)).mul
      (ValuationChart.IsMonomial.prod _ fun l _ => (hVm l).zpow _)

end
end BallPointCompatibility
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
