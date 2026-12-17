import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ProductAtlas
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

open Classical in
structure TowerData (S : ProductAtlas K a) (TH : ThetaPushProperties k Ω p K a FF Θ Θi) (Lt : AdjoinedLetters K a FF ℓA Θ Θi) where
  hB : IsLargeExtension k Ω
  hK : Algebra.EssFiniteType k K
  hG : IsGaussTuple (normValuation Ω) K.val a 1
  hL : ContainsGaussPoints k (adjoinValuation K a) Ω
  j : ℕ → S.𝒜.ι
  ρ : ℝ≥0
  ρ_gt : 1 < ρ
  m : Fin (numLetters n nA) → (Fin e → Ω) → (S.𝒜.R (j 0) →+* Ω) → (S.𝒜.R (j 0) →+* Ω)
  hj : ∀ l, S.𝒜.le (j l) (j (l+1))
  ind : ∀ c, IsInducedPointMap S.𝒜 (letters Lt c) 31 j ρ (m c)
  ex : ∀ r, ∀ Q ∈ S.𝒜.extendablePoints Ω (j 0) (j 4), ∀ z : Fin (e + e) → Ω, (∀ c, ‖z c‖₊ ≤ ρ) →
    evalWord m (exactPairLeft n nA e r) z Q = evalWord m (exactPairRight n nA e r) z Q
  θ : ℝ≥0
  tt : Finset (adjoinParams K a)
  tt_mem : ∀ i (f : adjoinParams K a), (f : Ω) = Sum.elim (S.eA (j 0)).y (S.eA (j 0)).W i → f ∈ tt
  Lo' : Fin (1 + n + n + nA) → Fin e → MvPolynomial (Fin e) (MvPolynomial (Fin (e + e)) (S.𝒜.R (j 5)))
  hLo : ∀ r l, MvPolynomial.map (MvPolynomial.map (Subring.inclusion (S.𝒜.R_le (j 5)))) (Lo' r l) = nearLowerTerms TH r l
  near : ∀ (h : S.𝒜.R (j 0) ≤ S.𝒜.R (j 5)), ∀ π ∈ S.𝒜.centredPoints Ω (j 5), ∀ r (z : Fin (e + e) → Ω) (z' : Fin e → Ω),
    (∀ c, ‖z c‖₊ ≤ ρ) → (∀ c, ‖z' c‖₊ ≤ ρ) → (∀ l, z' l ^ (p ^ TH.D) + eval₂ (evalPoint π z) z' (Lo' r l) = 0) →
    IsCloseInChart S.𝒜 (j 0) (tt.subtype _) θ (evalWord m (nearPairLeft n nA e r) (Fin.append z z') (π.comp (Subring.inclusion h)))
      (evalWord m (nearPairRight n nA e r) (Fin.append z z') (π.comp (Subring.inclusion h)))
  ψR : ∀ t l jj i, ∃ f : S.𝒜.R (j 5), ((f : adjoinParams K a) : Ω) = (TH.ψ t l jj).coeff i
  Ctop : ValuationChart (normValuation Ω) K
  top : (S.eA (j 31)).IsRefinedBy Ctop
  g_mem : ∀ t, ∀ f ∈ (S.eA (j 0)).R, (FF t).g f ∈ localHenselization (normValuation Ω) (productChartRing Ctop a) ∧
    (FF t).g.symm f ∈ localHenselization (normValuation Ω) (productChartRing Ctop a)
  ψ_mem : ∀ t l jj i, (TH.ψ t l jj).coeff i ∈ productChartRing Ctop a ∧
    (FF t).g.symm ((TH.ψ t l jj).coeff i) ∈ localHenselization (normValuation Ω) (productChartRing Ctop a)

namespace TowerData
variable {S : ProductAtlas K a} {TH : ThetaPushProperties k Ω p K a FF Θ Θi} {Lt : AdjoinedLetters K a FF ℓA Θ Θi} (D : TowerData S TH Lt)

abbrev baseChart : ValuationChart (normValuation Ω) K := S.eA (D.j 0)

abbrev sameElementsBase : SameElements (S.𝒜.R (D.j 0)) (productChartRing D.baseChart a) := S.same (D.j 0)

def levelSet (l : ℕ) : Set (productChartRing D.baseChart a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) := {Q | toRingHom D.sameElementsBase Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (5 * l))}

noncomputable def thetaAction (b : Bool) (s : Fin e → Ω) (Q : productChartRing D.baseChart a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) : productChartRing D.baseChart a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω :=
  toAlgHomOrDefault D.sameElementsBase (D.m (thetaIndex n nA b) s (toRingHom D.sameElementsBase Q)) Q
noncomputable def familyAction (b : Bool) (t : Fin n) (Q : productChartRing D.baseChart a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) : productChartRing D.baseChart a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω :=
  toAlgHomOrDefault D.sameElementsBase (D.m (familyIndex n nA b t) (fun _ => 0) (toRingHom D.sameElementsBase Q)) Q
noncomputable def axisAction (l : Fin nA) (c : Ω) (Q : productChartRing D.baseChart a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) : productChartRing D.baseChart a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω :=
  toAlgHomOrDefault D.sameElementsBase (D.m (letterIndex n nA l) (fun _ => c) (toRingHom D.sameElementsBase Q)) Q

theorem chartIndex_mono {l l' : ℕ} (h : l ≤ l') : S.𝒜.le (D.j l) (D.j l') := by
  induction l', h using Nat.le_induction with
  | base => exact S.𝒜.le_refl _
  | succ l' _ ih => exact S.𝒜.le_trans _ _ _ ih (D.hj l')

theorem extendablePoints_chartIndex_antitone {l l' : ℕ} (h : l ≤ l') : S.𝒜.extendablePoints Ω (D.j 0) (D.j l') ⊆ S.𝒜.extendablePoints Ω (D.j 0) (D.j l) := by
  rintro Q ⟨h1, π, hπ, rfl⟩
  refine ⟨S.𝒜.le_R _ _ (D.chartIndex_mono (Nat.zero_le l)), _, comp_inclusion_mem_centredPoints S.𝒜 (D.chartIndex_mono h) hπ, ?_⟩
  ext f; rfl

theorem isGroundLinear_of_mem_extendablePoints {l : ℕ} {Q : S.𝒜.R (D.j 0) →+* Ω} (hQ : Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j l)) :
    IsGroundLinear (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Q := by
  obtain ⟨h1, π, hπ, rfl⟩ := hQ
  intro c f hf
  have e : (Subring.inclusion h1 f) = ⟨_, S.𝒜.k_mem (D.j l) c.1 c.2⟩ := Subtype.ext (Subtype.ext (by simpa using hf))
  rw [RingHom.comp_apply, e]; exact (hπ.1 c.1).2 c.2

theorem norm_mul_le_one {ν : Ω} {r : ℝ≥0} {s : Ω} (hν : ‖ν‖₊ = r) (hρ : D.ρ * r ≤ 1) (hs : ‖s‖₊ ≤ D.ρ) : ‖ν * s‖ ≤ 1 := by
  have : ‖ν * s‖₊ ≤ 1 := by
    rw [nnnorm_mul, hν]
    calc r * ‖s‖₊ ≤ r * D.ρ := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = D.ρ * r := mul_comm _ _
      _ ≤ 1 := hρ
  exact_mod_cast this

theorem action_comp_inclusion_mem_extendablePoints (c : Fin (numLetters n nA)) {L : ℕ} (hL : L < 31) (h : S.𝒜.R (D.j 0) ≤ S.𝒜.R (D.j (L+1)))
    {π : S.𝒜.R (D.j (L+1)) →+* Ω} (hπ : π ∈ S.𝒜.centredPoints Ω (D.j (L+1))) {s : Fin e → Ω} (hs : ∀ i, ‖s i‖₊ ≤ D.ρ) :
    D.m c s (π.comp (Subring.inclusion h)) ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j L) := by
  obtain ⟨ν, T, hT, hρν, hπν, hm⟩ := D.ind c L hL
  have h' : S.𝒜.R (D.j 0) ≤ S.𝒜.R (D.j L) := S.𝒜.le_R _ _ (D.chartIndex_mono (Nat.zero_le L))
  rw [hm h h' π hπ s hs]
  exact ⟨h', _, hT.2.1 π hπ _ fun i => D.norm_mul_le_one (hπν π hπ) hρν (hs i), rfl⟩

theorem action_mem_extendablePoints_of_mem_succ (c : Fin (numLetters n nA)) {L : ℕ} (hL : L < 31) {Q : S.𝒜.R (D.j 0) →+* Ω}
    (hQ : Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (L+1))) {s : Fin e → Ω} (hs : ∀ i, ‖s i‖₊ ≤ D.ρ) :
    D.m c s Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j L) := by
  obtain ⟨h, π, hπ, rfl⟩ := hQ
  exact D.action_comp_inclusion_mem_extendablePoints c hL h hπ hs

theorem toRingHom_thetaAction {b : Bool} {s : Fin e → Ω} {Q : productChartRing D.baseChart a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω} {L : ℕ} (hL : L < 31)
    (hQ : toRingHom D.sameElementsBase Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (L+1))) (hs : ∀ i, ‖s i‖₊ ≤ D.ρ) :
    toRingHom D.sameElementsBase (D.thetaAction b s Q) = D.m (thetaIndex n nA b) s (toRingHom D.sameElementsBase Q) ∧
      toRingHom D.sameElementsBase (D.thetaAction b s Q) ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j L) := by
  have h1 := D.action_mem_extendablePoints_of_mem_succ (thetaIndex n nA b) hL hQ hs
  have h2 := toRingHom_ofRingHomOrDefault D.sameElementsBase (D.isGroundLinear_of_mem_extendablePoints h1) Q
  exact ⟨h2, h2 ▸ h1⟩

theorem toRingHom_familyAction {b : Bool} {t : Fin n} {Q : productChartRing D.baseChart a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω} {L : ℕ} (hL : L < 31)
    (hQ : toRingHom D.sameElementsBase Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (L+1))) :
    toRingHom D.sameElementsBase (D.familyAction b t Q) = D.m (familyIndex n nA b t) (fun _ => 0) (toRingHom D.sameElementsBase Q) ∧
      toRingHom D.sameElementsBase (D.familyAction b t Q) ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j L) := by
  have h1 := D.action_mem_extendablePoints_of_mem_succ (familyIndex n nA b t) hL hQ (s := fun _ => 0) (fun i => by simp)
  have h2 := toRingHom_ofRingHomOrDefault D.sameElementsBase (D.isGroundLinear_of_mem_extendablePoints h1) Q
  exact ⟨h2, h2 ▸ h1⟩

theorem toRingHom_axisAction {l : Fin nA} {c : Ω} {Q : productChartRing D.baseChart a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω} {L : ℕ} (hL : L < 31)
    (hQ : toRingHom D.sameElementsBase Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (L+1))) (hc : ‖c‖₊ ≤ D.ρ) :
    toRingHom D.sameElementsBase (D.axisAction l c Q) = D.m (letterIndex n nA l) (fun _ => c) (toRingHom D.sameElementsBase Q) ∧
      toRingHom D.sameElementsBase (D.axisAction l c Q) ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j L) := by
  have h1 := D.action_mem_extendablePoints_of_mem_succ (letterIndex n nA l) hL hQ (s := fun _ => c) (fun i => hc)
  have h2 := toRingHom_ofRingHomOrDefault D.sameElementsBase (D.isGroundLinear_of_mem_extendablePoints h1) Q
  exact ⟨h2, h2 ▸ h1⟩

theorem levelSet_succ_subset (l : ℕ) : D.levelSet (l+1) ⊆ D.levelSet l := fun Q hQ =>
  D.extendablePoints_chartIndex_antitone (by omega) hQ

theorem thetaAction_familyAction_axisAction_mem_levelSet : ∀ l < 6, ∀ Q ∈ D.levelSet (l+1), (∀ b s, (∀ i, ‖s i‖₊ ≤ D.ρ) → D.thetaAction b s Q ∈ D.levelSet l) ∧
    (∀ b t, D.familyAction b t Q ∈ D.levelSet l) ∧ ∀ l' c, ‖c‖₊ ≤ D.ρ → D.axisAction l' c Q ∈ D.levelSet l := by
  intro l hl Q hQ
  have hQ' : toRingHom D.sameElementsBase Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j ((5 * l + 4) + 1)) := by
    have e : 5 * (l + 1) = (5 * l + 4) + 1 := by ring
    have := hQ; simp only [levelSet, Set.mem_ofPred_eq, e] at this; exact this
  have hL : 5 * l + 4 < 31 := by omega
  have hm : 5 * l ≤ 5 * l + 4 := by omega
  refine ⟨fun b s hs => ?_, fun b t => ?_, fun l' c hc => ?_⟩
  · exact D.extendablePoints_chartIndex_antitone hm (D.toRingHom_thetaAction hL hQ' hs).2
  · exact D.extendablePoints_chartIndex_antitone hm (D.toRingHom_familyAction hL hQ').2
  · exact D.extendablePoints_chartIndex_antitone hm (D.toRingHom_axisAction hL hQ' hc).2

end TowerData
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart
