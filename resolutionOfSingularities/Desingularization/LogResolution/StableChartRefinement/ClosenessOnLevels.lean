import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.ConstrainedExtension
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower
open Desingularization.LogResolution.PushedBall.PointExtension Desingularization.LogResolution.LocalMonomialization

variable {k Ω : Type u} [Field k] [NormedField Ω] {κg : Subfield Ω} [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → AutomorphismFamily κg K a}
  {nA : ℕ} {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e} {p : ℕ}
  [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω]

theorem append_addNat {X : Type*} (u : Fin e → X) (v : Fin e → X) (i : Fin e) :
    Fin.append u v (Fin.addNat i e) = v i := by
  have hi : Fin.addNat i e = Fin.natAdd e i := Fin.ext (by simp [add_comm])
  rw [hi, Fin.append_right]

def thetaPairIndex (n nA : ℕ) : Fin (1 + n + n + nA) := Fin.castAdd nA (Fin.castAdd n (Fin.castAdd n 0))
def letterPairIndex (n nA : ℕ) (l : Fin nA) : Fin (1 + n + n + nA) := Fin.natAdd (1 + n + n) l

namespace ChartTower
variable {S : ProductChartAtlas κg K a} {TH : ShiftLetterData k Ω p K a FF Θ Θi} {Lt : ExtendedLetters K a FF ℓA Θ Θi} (D : ChartTower S TH Lt)

def IsClose (Q Q' : centerSubalgebraSupAdjoin D.baseChart a →ₐ[k] Ω) : Prop := (∃ θu : ℝ, θu < 1 ∧ ∀ f, ‖Q' f - Q f‖ ≤ θu) ∧
    (∀ i (f : centerSubalgebraSupAdjoin D.baseChart a), (f : Ω) = D.baseChart.coords i → ‖Q' f - Q f‖₊ ≤ D.θ * ‖D.baseChart.logNormalizer i‖₊) ∧
    ∀ i (f : centerSubalgebraSupAdjoin D.baseChart a), (f : Ω) = a i → Q' f = Q f

open Classical in
theorem close_and_close_of_isCloseOnChart (Q Q' : centerSubalgebraSupAdjoin D.baseChart a →ₐ[k] Ω)
    (hC : IsCloseOnChart S.𝒜 (D.j 0) (D.tt.subtype _) D.θ (ringHomOfAlgHom D.hasSameElements_base Q) (ringHomOfAlgHom D.hasSameElements_base Q'))
    (ha : ∀ i (f : centerSubalgebraSupAdjoin D.baseChart a), (f : Ω) = a i → Q' f = Q f) : D.IsClose Q Q' ∧ D.IsClose Q' Q := by
  obtain ⟨⟨θu, hθu, h1⟩, h2, h3⟩ := hC
  have c1 : ∀ f, ‖Q' f - Q f‖ ≤ θu := fun f => by
    have := h1 (D.hasSameElements_base.ringEquiv.symm f); simpa using this
  have c2 : ∀ i (f : centerSubalgebraSupAdjoin D.baseChart a), (f : Ω) = D.baseChart.coords i → ‖Q' f - Q f‖₊ ≤ D.θ * ‖D.baseChart.logNormalizer i‖₊ := by
    intro i f hf
    rcases i with i | i
    · have hx : (D.hasSameElements_base.ringEquiv.symm f : adjoinTuple K a) ∈ S.𝒜.X (D.j 0) :=
        (S.mem_coordSet_iff _ _).2 ⟨i, by simpa [ValuationChart.coords] using hf.symm⟩
      have := h3 _ hx
      have e1 : (⟨_, (S.𝒜.X_mem _ _ hx).1⟩ : S.𝒜.R (D.j 0)) = D.hasSameElements_base.ringEquiv.symm f := rfl
      rw [e1] at this
      simp only [ringHomOfAlgHom_apply, RingEquiv.apply_symm_apply] at this
      have e2 : adjoinValuation K a (D.hasSameElements_base.ringEquiv.symm f : adjoinTuple K a) = ‖D.baseChart.logNormalizer (Sum.inl i)‖₊ := by
        change ‖(f : Ω)‖₊ = _; rw [hf]; rfl
      rwa [e2] at this
    · have ht : D.hasSameElements_base.ringEquiv.symm f ∈ D.tt.subtype _ := by
        rw [Finset.mem_subtype]; exact D.tt_mem i _ (by simpa [ValuationChart.coords] using hf)
      have := h2 _ ht
      simp only [ringHomOfAlgHom_apply, RingEquiv.apply_symm_apply] at this
      have e2 : ‖D.baseChart.logNormalizer (Sum.inr i)‖₊ = 1 := by simp [ValuationChart.logNormalizer]
      rw [e2, mul_one]; exact this
  refine ⟨⟨⟨θu, hθu, c1⟩, c2, ha⟩, ⟨⟨θu, hθu, fun f => by rw [norm_sub_rev]; exact c1 f⟩,
    fun i f hf => by rw [← nnnorm_neg, neg_sub]; exact c2 i f hf,
    fun i f hf => (ha i f hf).symm⟩⟩

theorem lowerTermsPoly_eq_zero {r : Fin (1 + n + n + nA)} (h : nearLowerTerms TH r = fun _ => 0) (l : Fin e) : D.Lo' r l = 0 :=
  D.map_map_inclusion_injective (by rw [D.hLo, h, map_zero])

theorem exists_centredPoint_level_five_of_mem {Q : centerSubalgebraSupAdjoin D.baseChart a →ₐ[k] Ω} {l : ℕ} (hQ : Q ∈ D.level l) (hl : 1 ≤ l) :
    ∃ h π, π ∈ S.𝒜.centredPoints Ω (D.j 5) ∧ π.comp (Subring.inclusion h) = ringHomOfAlgHom D.hasSameElements_base Q := by
  obtain ⟨h, π, hπ, e⟩ := D.atlasLevel_subset_of_le (l := 5) (l' := 5 * l) (by omega) hQ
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

end ChartTower
end Desingularization.LogResolution.PushedBall.ChartPointTower
