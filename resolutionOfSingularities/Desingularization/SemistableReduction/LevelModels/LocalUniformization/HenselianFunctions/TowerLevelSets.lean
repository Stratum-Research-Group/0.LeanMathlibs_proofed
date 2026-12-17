import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TowerData
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.MonomialNorms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ValuationRingToField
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

section
variable (Lt : AdjoinedLetters K a FF ℓA Θ Θi)

@[simp] theorem letters_thetaIndex (b : Bool) : letters Lt (thetaIndex n nA b) = Lt.Θ' b := by
  cases b <;> simp [letters, thetaIndex, Fin.append_left]

@[simp] theorem letters_familyIndex (b : Bool) (t : Fin n) : letters Lt (familyIndex n nA b t) = Lt.φ' b t := by
  cases b <;> simp [letters, familyIndex, Fin.append_left, Fin.append_right]

@[simp] theorem letters_letterIndex (l : Fin nA) : letters Lt (letterIndex n nA l) = Lt.A' l := by
  simp [letters, letterIndex, Fin.append_right]

theorem sum_coordForm_mul {M : ℕ} (f : Fin e → Fin M) (z : Fin M → Ω) (i : Fin e) :
    ∑ m, ((coordForm e M f i m : ℤ) : Ω) * z m = z (f i) := by
  simp [coordForm]

end

namespace ProductAtlas
variable (S : ProductAtlas K a)

theorem toRingHom_mem_centredPoints_iff (i : S.𝒜.ι) {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} (hS : SameElements (S.𝒜.R i) B) {r : ℕ} (x : Fin r → Ω)
    (hX : ∀ y : adjoinParams K a, y ∈ S.𝒜.X i ↔ (y : Ω) ∈ Set.range x) (Q : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) :
    toRingHom hS Q ∈ S.𝒜.centredPoints Ω i ↔ IsCentredPoint B x Q := by
  constructor
  · rintro ⟨-, h2, h3⟩
    refine ⟨fun f => ?_, fun l f hf => ?_⟩
    · have := h2 (hS.ringEquiv.symm f)
      refine ⟨this.1, fun hf1 => this.2 ?_⟩
      change ‖(f : Ω)‖₊ < 1; exact_mod_cast hf1
    · have hx : (hS.ringEquiv.symm f : adjoinParams K a) ∈ S.𝒜.X i := (hX _).2 ⟨l, hf.symm⟩
      have := h3 _ hx
      have e : (⟨_, (S.𝒜.X_mem i _ hx).1⟩ : S.𝒜.R i) = hS.ringEquiv.symm f := rfl
      rw [e, toRingHom_apply, RingEquiv.apply_symm_apply] at this
      have h5 : adjoinValuation K a (hS.ringEquiv.symm f : adjoinParams K a) = ‖(f : Ω)‖₊ := rfl
      rw [← hf]
      have h6 := congrArg (fun r : ℝ≥0 => (r : ℝ)) (this.trans h5)
      simpa using h6
  · rintro ⟨h1, h2⟩
    refine ⟨fun c => ⟨rfl, fun hc => ?_⟩, fun f => ?_, fun y hy => ?_⟩
    · exact compatible_toRingHom hS Q ⟨c, hc⟩ _ rfl
    · have := h1 (hS.ringEquiv f)
      refine ⟨this.1, fun hf1 => this.2 ?_⟩
      have : ‖((f : adjoinParams K a) : Ω)‖₊ < 1 := hf1
      exact_mod_cast this
    · obtain ⟨l, hl⟩ := (hX y).1 hy
      have := h2 l (hS.ringEquiv ⟨y, (S.𝒜.X_mem i y hy).1⟩) (by simp [hl])
      rw [toRingHom_apply]
      change ‖Q _‖₊ = ‖(y : Ω)‖₊
      rw [← hl]; exact NNReal.eq (by simpa using this)

end ProductAtlas

theorem toRingHom_comp_inclusion {L : IntermediateField k Ω} {R₀ R : Subring L} {B₀ B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} (h₀ : SameElements R₀ B₀)
    (hS : SameElements R B) (h : B₀ ≤ B) (hR : R₀ ≤ R) (π : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) :
    toRingHom h₀ (π.comp (Subalgebra.inclusion h)) = (toRingHom hS π).comp (Subring.inclusion hR) := by
  ext f; rfl

namespace TowerData
variable {S : ProductAtlas K a} {TH : ThetaPushProperties k Ω p K a FF Θ Θi} {Lt : AdjoinedLetters K a FF ℓA Θ Θi} (D : TowerData S TH Lt)

theorem isCentredPoint_of_mem_levelSet_zero : ∀ Q ∈ D.levelSet 0, IsCentredPoint (productChartRing D.baseChart a) D.baseChart.x Q := by
  rintro Q ⟨h, π, hπ, hQ⟩
  have e : π = toRingHom D.sameElementsBase Q := by rw [← hQ]; ext f; rfl
  rw [e] at hπ
  exact (S.toRingHom_mem_pts_iff (D.j 0) Q).1 hπ

theorem comp_inclusion_mem_levelSet_six : ∀ C : ValuationChart (normValuation Ω) K, D.Ctop.IsRefinedBy C → ∀ (h : productChartRing D.baseChart a ≤ productChartRing C a) π, IsCentredPoint (productChartRing C a) C.x π →
    π.comp (Subalgebra.inclusion h) ∈ D.levelSet 6 := by
  intro C hC h π hπ
  have hSameChart := S.same_chart C
  have hp : toRingHom hSameChart π ∈ S.𝒜.centredPoints Ω (S.eA.symm C) := (S.toRingHom_mem_centredPoints_iff _ hSameChart C.x (S.mem_X_iff_mem_range_boundaryCoord C) π).2 hπ
  have hle : S.𝒜.le (D.j 30) (S.eA.symm C) := by
    refine S.𝒜.le_trans _ _ _ (D.chartIndex_mono (by norm_num : 30 ≤ 31)) (S.le_of_isRefinedBy ?_)
    rw [S.eA.apply_symm_apply]; exact S.isRefinedBy_trans D.top hC
  have h0 : S.𝒜.R (D.j 0) ≤ S.𝒜.R (D.j 30) := S.𝒜.le_R _ _ (D.chartIndex_mono (Nat.zero_le _))
  refine ⟨h0, _, comp_inclusion_mem_centredPoints S.𝒜 hle hp, ?_⟩
  ext f; rfl

theorem action_not_thetaIndex_action_thetaIndex (b : Bool) {Q : S.𝒜.R (D.j 0) →+* Ω} (hQ : Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j 4)) {s : Fin e → Ω}
    (hs : ∀ i, ‖s i‖₊ ≤ D.ρ) : D.m (thetaIndex n nA (!b)) s (D.m (thetaIndex n nA b) s Q) = Q := by
  have hz : ∀ c, ‖(Fin.append s (0 : Fin e → Ω)) c‖₊ ≤ D.ρ := by
    intro c
    induction c using Fin.addCases with
    | left i => simpa using hs i
    | right i => rw [Fin.append_right]; simp
  cases b
  · have := D.ex (Fin.castAdd n (Fin.castAdd n 1)) Q hQ _ hz
    simpa [exactPairLeft, exactPairRight, evalWord, exactParamForm, sum_coordForm_mul, Fin.append_left] using this
  · have := D.ex (Fin.castAdd n (Fin.castAdd n 0)) Q hQ _ hz
    simpa [exactPairLeft, exactPairRight, evalWord, exactParamForm, sum_coordForm_mul, Fin.append_left] using this

theorem action_not_familyIndex_action_familyIndex (b : Bool) (t : Fin n) {Q : S.𝒜.R (D.j 0) →+* Ω} (hQ : Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j 4)) :
    D.m (familyIndex n nA (!b) t) (fun _ => 0) (D.m (familyIndex n nA b t) (fun _ => 0) Q) = Q := by
  have hz : ∀ c, ‖(0 : Fin (e + e) → Ω) c‖₊ ≤ D.ρ := fun c => by simp
  cases b
  · have := D.ex (Fin.natAdd (2 + n) t) Q hQ _ hz
    simpa [exactPairLeft, exactPairRight, evalWord, Fin.append_right] using this
  · have := D.ex (Fin.castAdd n (Fin.natAdd 2 t)) Q hQ _ hz
    simpa [exactPairLeft, exactPairRight, evalWord, Fin.append_left, Fin.append_right] using this

theorem thetaAction_familyAction_not_cancel : ∀ Q ∈ D.levelSet 2, ∀ b, (∀ s, (∀ i, ‖s i‖₊ ≤ D.ρ) → D.thetaAction (!b) s (D.thetaAction b s Q) = Q) ∧
    ∀ t, D.familyAction (!b) t (D.familyAction b t Q) = Q := by
  intro Q hQ b
  have hQExt10 : toRingHom D.sameElementsBase Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (9 + 1)) := hQ
  have hQ4 : toRingHom D.sameElementsBase Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j 4) := D.extendablePoints_chartIndex_antitone (by norm_num) hQExt10
  refine ⟨fun s hs => ?_, fun t => ?_⟩
  · obtain ⟨e1, h1⟩ := D.toRingHom_thetaAction (b := b) (by norm_num) hQExt10 hs
    have h1' : toRingHom D.sameElementsBase (D.thetaAction b s Q) ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (8 + 1)) := h1
    obtain ⟨e2, -⟩ := D.toRingHom_thetaAction (b := !b) (by norm_num) h1' hs
    apply toRingHom_injective D.sameElementsBase
    rw [e2, e1, D.action_not_thetaIndex_action_thetaIndex b hQ4 hs]
  · obtain ⟨e1, h1⟩ := D.toRingHom_familyAction (b := b) (t := t) (by norm_num) hQExt10
    have h1' : toRingHom D.sameElementsBase (D.familyAction b t Q) ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (8 + 1)) := h1
    obtain ⟨e2, -⟩ := D.toRingHom_familyAction (b := !b) (t := t) (by norm_num) h1'
    apply toRingHom_injective D.sameElementsBase
    rw [e2, e1, D.action_not_familyIndex_action_familyIndex b t hQ4]

end TowerData
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart
