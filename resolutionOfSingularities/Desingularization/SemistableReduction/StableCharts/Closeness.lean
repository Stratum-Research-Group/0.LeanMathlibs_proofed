import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.FamilyConstraint
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.TowerOverChart
open Desingularization.SemistableReduction.FormalFlows.HenselianExtensionMap Desingularization.SemistableReduction.LocalMonomialization

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → IsometricFamily K a}
  {nA : ℕ} {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω e} {p : ℕ}
  [Desingularization.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω]

theorem append_addNat {X : Type*} (u : Fin e → X) (v : Fin e → X) (i : Fin e) :
    Fin.append u v (Fin.addNat i e) = v i := by
  have h : Fin.addNat i e = Fin.natAdd e i := Fin.ext (by simp [add_comm])
  rw [h, Fin.append_right]

def nearIndexThetaAdd (n nA : ℕ) : Fin (1 + n + n + nA) := Fin.castAdd nA (Fin.castAdd n (Fin.castAdd n 0))
def nearIndexExtraLetter (n nA : ℕ) (l : Fin nA) : Fin (1 + n + n + nA) := Fin.natAdd (1 + n + n) l

namespace ChartTowerData
variable {S : ProductChartAtlas K a} {TH : ThetaPushAxioms k Ω p K a FF Θ Θi} {Lt : ExtendedLetters K a FF ℓA Θ Θi} (D : ChartTowerData S TH Lt)

def IsClose (Q Q' : productChartRing D.baseChart a →ₐ[k] Ω) : Prop := (∀ f, ‖Q' f - Q f‖ < 1) ∧
    (∀ i (f : productChartRing D.baseChart a), (f : Ω) = D.baseChart.coordinates i → ‖Q' f - Q f‖₊ ≤ D.θ * ‖D.baseChart.logNormalizer i‖₊) ∧
    ∀ i (f : productChartRing D.baseChart a), (f : Ω) = a i → Q' f = Q f

open Classical in
theorem isClose_of_isCloseOnChart (Q Q' : productChartRing D.baseChart a →ₐ[k] Ω)
    (hC : IsCloseOnChart S.𝒜 (D.j 0) (D.tt.subtype _) D.θ (pointRingHom D.baseIdentification Q) (pointRingHom D.baseIdentification Q'))
    (ha : ∀ i (f : productChartRing D.baseChart a), (f : Ω) = a i → Q' f = Q f) : D.IsClose Q Q' ∧ D.IsClose Q' Q := by
  obtain ⟨h1, h2, h3⟩ := hC
  have c1 : ∀ f, ‖Q' f - Q f‖ < 1 := fun f => by
    have := h1 (D.baseIdentification.ringEquiv.symm f); simpa using this
  have c2 : ∀ i (f : productChartRing D.baseChart a), (f : Ω) = D.baseChart.coordinates i → ‖Q' f - Q f‖₊ ≤ D.θ * ‖D.baseChart.logNormalizer i‖₊ := by
    intro i f hf
    rcases i with i | i
    · have hx : (D.baseIdentification.ringEquiv.symm f : adjoinTuple K a) ∈ S.𝒜.X (D.j 0) :=
        (S.memX _ _).2 ⟨i, by simpa [MonomialChart.coordinates] using hf.symm⟩
      have := h3 _ hx
      have e1 : (⟨_, (S.𝒜.X_mem _ _ hx).1⟩ : S.𝒜.R (D.j 0)) = D.baseIdentification.ringEquiv.symm f := rfl
      rw [e1] at this
      simp only [pointRingHom_apply, RingEquiv.apply_symm_apply] at this
      have e2 : adjoinValuation K a (D.baseIdentification.ringEquiv.symm f : adjoinTuple K a) = ‖D.baseChart.logNormalizer (Sum.inl i)‖₊ := by
        change ‖(f : Ω)‖₊ = _; rw [hf]; rfl
      rwa [e2] at this
    · have ht : D.baseIdentification.ringEquiv.symm f ∈ D.tt.subtype _ := by
        rw [Finset.mem_subtype]; exact D.tt_mem i _ (by simpa [MonomialChart.coordinates] using hf)
      have := h2 _ ht
      simp only [pointRingHom_apply, RingEquiv.apply_symm_apply] at this
      have e2 : ‖D.baseChart.logNormalizer (Sum.inr i)‖₊ = 1 := by simp [MonomialChart.logNormalizer]
      rw [e2, mul_one]; exact this
  refine ⟨⟨c1, c2, ha⟩, ⟨fun f => by rw [norm_sub_rev]; exact c1 f,
    fun i f hf => by rw [← nnnorm_neg, neg_sub]; exact c2 i f hf,
    fun i f hf => (ha i f hf).symm⟩⟩

theorem lowerTerms_eq_zero_of_nearLowerTerms_eq_zero {r : Fin (1 + n + n + nA)} (h : nearLowerTerms TH r = fun _ => 0) (l : Fin e) : D.Lo' r l = 0 :=
  D.map_map_inclusion_injective (by rw [D.hLo, h, map_zero])

theorem exists_centredPoint_of_mem_extendablePoints {Q : productChartRing D.baseChart a →ₐ[k] Ω} {l : ℕ} (hQ : Q ∈ D.extendablePoints l) (hl : 1 ≤ l) :
    ∃ h π, π ∈ S.𝒜.centredPoints Ω (D.j 5) ∧ π.comp (Subring.inclusion h) = pointRingHom D.baseIdentification Q := by
  obtain ⟨h, π, hπ, e⟩ := D.atlasLevel_subset_of_le (l := 5) (l' := 5 * l) (by omega) hQ
  exact ⟨h, π, hπ, e⟩

theorem norm_append_le_radius {s c : Fin e → Ω} (hs : ∀ i, ‖s i‖₊ ≤ D.ρ) (hc : ∀ i, ‖c i‖₊ ≤ D.ρ) :
    ∀ x, ‖(Fin.append s c) x‖₊ ≤ D.ρ := by
  intro x
  induction x using Fin.addCases with
  | left i => rw [Fin.append_left]; exact hs i
  | right i => rw [Fin.append_right]; exact hc i

theorem norm_add_le_radius {s c : Fin e → Ω} (hs : ∀ i, ‖s i‖₊ ≤ D.ρ) (hc : ∀ i, ‖c i‖₊ ≤ D.ρ) :
    ∀ i, ‖(s + c) i‖₊ ≤ D.ρ := by
  intro i
  have h : ‖s i + c i‖ ≤ max ‖s i‖ ‖c i‖ := IsUltrametricDist.norm_add_le_max _ _
  have h' : ‖s i + c i‖₊ ≤ max ‖s i‖₊ ‖c i‖₊ := by exact_mod_cast h
  exact h'.trans (max_le (hs i) (hc i))

end ChartTowerData
end Desingularization.SemistableReduction.FormalFlows.TowerOverChart
