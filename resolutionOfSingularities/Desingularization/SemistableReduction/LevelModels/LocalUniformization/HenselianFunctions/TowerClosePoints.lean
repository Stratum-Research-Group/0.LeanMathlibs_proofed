import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LowerTermsConstraint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExtensionTransfer Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → ParameterFamily K a}
  {nA : ℕ} {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : EntireLetter k (restrictValuation (normValuation Ω) K) Ω e} {p : ℕ}
  [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω]

theorem append_addNat_eq_right {X : Type*} (u : Fin e → X) (v : Fin e → X) (i : Fin e) :
    Fin.append u v (Fin.addNat i e) = v i := by
  have h : Fin.addNat i e = Fin.natAdd e i := Fin.ext (by simp [add_comm])
  rw [h, Fin.append_right]

def nearIndexAdd (n nA : ℕ) : Fin (1 + n + n + nA) := Fin.castAdd nA (Fin.castAdd n (Fin.castAdd n 0))
def nearIndexLetter (n nA : ℕ) (l : Fin nA) : Fin (1 + n + n + nA) := Fin.natAdd (1 + n + n) l

namespace TowerData
variable {S : ProductAtlas K a} {TH : ThetaPushProperties k Ω p K a FF Θ Θi} {Lt : AdjoinedLetters K a FF ℓA Θ Θi} (D : TowerData S TH Lt)

def IsClose (Q Q' : productChartRing D.baseChart a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) : Prop := (∀ f, ‖Q' f - Q f‖ < 1) ∧
    (∀ i (f : productChartRing D.baseChart a), (f : Ω) = D.baseChart.coord i → ‖Q' f - Q f‖₊ ≤ D.θ * ‖D.baseChart.logScale i‖₊) ∧
    ∀ i (f : productChartRing D.baseChart a), (f : Ω) = a i → Q' f = Q f

open Classical in
theorem isClose_and_isClose_of_isCloseInChart (Q Q' : productChartRing D.baseChart a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω)
    (hC : IsCloseInChart S.𝒜 (D.j 0) (D.tt.subtype _) D.θ (toRingHom D.sameElementsBase Q) (toRingHom D.sameElementsBase Q'))
    (ha : ∀ i (f : productChartRing D.baseChart a), (f : Ω) = a i → Q' f = Q f) : D.IsClose Q Q' ∧ D.IsClose Q' Q := by
  obtain ⟨h1, h2, h3⟩ := hC
  have c1 : ∀ f, ‖Q' f - Q f‖ < 1 := fun f => by
    have := h1 (D.sameElementsBase.ringEquiv.symm f); simpa using this
  have c2 : ∀ i (f : productChartRing D.baseChart a), (f : Ω) = D.baseChart.coord i → ‖Q' f - Q f‖₊ ≤ D.θ * ‖D.baseChart.logScale i‖₊ := by
    intro i f hf
    rcases i with i | i
    · have hx : (D.sameElementsBase.ringEquiv.symm f : adjoinParams K a) ∈ S.𝒜.X (D.j 0) :=
        (S.memX _ _).2 ⟨i, by simpa [ValuationChart.coord] using hf.symm⟩
      have := h3 _ hx
      have e1 : (⟨_, (S.𝒜.X_mem _ _ hx).1⟩ : S.𝒜.R (D.j 0)) = D.sameElementsBase.ringEquiv.symm f := rfl
      rw [e1] at this
      simp only [toRingHom_apply, RingEquiv.apply_symm_apply] at this
      have e2 : adjoinValuation K a (D.sameElementsBase.ringEquiv.symm f : adjoinParams K a) = ‖D.baseChart.logScale (Sum.inl i)‖₊ := by
        change ‖(f : Ω)‖₊ = _; rw [hf]; rfl
      rwa [e2] at this
    · have ht : D.sameElementsBase.ringEquiv.symm f ∈ D.tt.subtype _ := by
        rw [Finset.mem_subtype]; exact D.tt_mem i _ (by simpa [ValuationChart.coord] using hf)
      have := h2 _ ht
      simp only [toRingHom_apply, RingEquiv.apply_symm_apply] at this
      have e2 : ‖D.baseChart.logScale (Sum.inr i)‖₊ = 1 := by simp [ValuationChart.logScale]
      rw [e2, mul_one]; exact this
  refine ⟨⟨c1, c2, ha⟩, ⟨fun f => by rw [norm_sub_rev]; exact c1 f,
    fun i f hf => by rw [← nnnorm_neg, neg_sub]; exact c2 i f hf,
    fun i f hf => (ha i f hf).symm⟩⟩

theorem lowerOrderPolys_eq_zero_of_nearLowerTerms_eq_zero {r : Fin (1 + n + n + nA)} (h : nearLowerTerms TH r = fun _ => 0) (l : Fin e) : D.Lo' r l = 0 :=
  D.map_map_inclusion_injective (by rw [D.hLo, h, map_zero])

theorem exists_mem_centredPoints_of_mem_levelSet {Q : productChartRing D.baseChart a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω} {l : ℕ} (hQ : Q ∈ D.levelSet l) (hl : 1 ≤ l) :
    ∃ h π, π ∈ S.𝒜.centredPoints Ω (D.j 5) ∧ π.comp (Subring.inclusion h) = toRingHom D.sameElementsBase Q := by
  obtain ⟨h, π, hπ, e⟩ := D.extendablePoints_chartIndex_antitone (l := 5) (l' := 5 * l) (by omega) hQ
  exact ⟨h, π, hπ, e⟩

theorem nnnorm_append_le_radius {s c : Fin e → Ω} (hs : ∀ i, ‖s i‖₊ ≤ D.ρ) (hc : ∀ i, ‖c i‖₊ ≤ D.ρ) :
    ∀ x, ‖(Fin.append s c) x‖₊ ≤ D.ρ := by
  intro x
  induction x using Fin.addCases with
  | left i => rw [Fin.append_left]; exact hs i
  | right i => rw [Fin.append_right]; exact hc i

theorem nnnorm_add_le_radius {s c : Fin e → Ω} (hs : ∀ i, ‖s i‖₊ ≤ D.ρ) (hc : ∀ i, ‖c i‖₊ ≤ D.ρ) :
    ∀ i, ‖(s + c) i‖₊ ≤ D.ρ := by
  intro i
  have h : ‖s i + c i‖ ≤ max ‖s i‖ ‖c i‖ := IsUltrametricDist.norm_add_le_max _ _
  have h' : ‖s i + c i‖₊ ≤ max ‖s i‖₊ ‖c i‖₊ := by exact_mod_cast h
  exact h'.trans (max_le (hs i) (hc i))

end TowerData
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart
