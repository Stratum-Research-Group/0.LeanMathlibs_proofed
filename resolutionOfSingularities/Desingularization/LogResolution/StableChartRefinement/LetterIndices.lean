import Desingularization.LogResolution.StableChartRefinement.ChartTowerLevels
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower
open Desingularization.LogResolution.PushedBall.PointExtension Desingularization.LogResolution.LocalMonomialization

variable {k Ω : Type u} [Field k] [NormedField Ω] {κg : Subfield Ω} [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → AutomorphismFamily κg K a}
  {nA : ℕ} {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e} {p : ℕ}

section
variable (Lt : ExtendedLetters K a FF ℓA Θ Θi)

@[simp] theorem letterOfIndex_shiftIndex (b : Bool) : letters Lt (thetaLetterIndex n nA b) = Lt.Θ' b := by
  cases b <;> simp [letters, thetaLetterIndex, Fin.append_left]

@[simp] theorem letterOfIndex_automorphismIndex (b : Bool) (t : Fin n) : letters Lt (phiLetterIndex n nA b t) = Lt.φ' b t := by
  cases b <;> simp [letters, phiLetterIndex, Fin.append_left, Fin.append_right]

@[simp] theorem letterOfIndex_axisIndex (l : Fin nA) : letters Lt (letterIndex n nA l) = Lt.A' l := by
  simp [letters, letterIndex, Fin.append_right]

theorem letterOfIndex_groundField (c : Fin (numLetters n nA)) : (letters Lt c).gr = groundComapSubfield κg (adjoinTuple K a) := by
  unfold letters
  induction c using Fin.addCases with
  | left c =>
    induction c using Fin.addCases with
    | left c =>
      induction c using Fin.addCases with
      | left c => simp only [Fin.append_left]; exact Lt.gr.1 _
      | right t => simp only [Fin.append_left, Fin.append_right]; exact Lt.gr.2.1 _ _
    | right t => simp only [Fin.append_left, Fin.append_right]; exact Lt.gr.2.1 _ _
  | right l => simp only [Fin.append_right]; exact Lt.gr.2.2 _

theorem sum_selectionMatrix_mul {M : ℕ} (f : Fin e → Fin M) (z : Fin M → Ω) (i : Fin e) :
    ∑ m, ((paramForm e M f i m : ℤ) : Ω) * z m = z (f i) := by
  simp [paramForm]

end

namespace ProductChartAtlas
variable (S : ProductChartAtlas κg K a)

theorem mem_points_iff_isPoint_of_range_eq (i : S.𝒜.ι) {B : Subalgebra k Ω} (hS : HasSameElements (S.𝒜.R i) B) {r : ℕ} (x : Fin r → Ω)
    (hX : ∀ y : adjoinTuple K a, y ∈ S.𝒜.X i ↔ (y : Ω) ∈ Set.range x) (Q : B →ₐ[k] Ω) :
    ringHomOfAlgHom hS Q ∈ S.𝒜.centredPoints Ω i ↔ IsCentredPoint B x Q := by
  constructor
  · rintro ⟨-, h2, h3⟩
    refine ⟨fun f => ?_, fun l f hf => ?_⟩
    · have := h2 (hS.ringEquiv.symm f)
      refine ⟨this.1, fun hf1 => this.2 ?_⟩
      change ‖(f : Ω)‖₊ < 1; exact_mod_cast hf1
    · have hx : (hS.ringEquiv.symm f : adjoinTuple K a) ∈ S.𝒜.X i := (hX _).2 ⟨l, hf.symm⟩
      have := h3 _ hx
      have e : (⟨_, (S.𝒜.X_mem i _ hx).1⟩ : S.𝒜.R i) = hS.ringEquiv.symm f := rfl
      rw [e, ringHomOfAlgHom_apply, RingEquiv.apply_symm_apply] at this
      have h5 : adjoinValuation K a (hS.ringEquiv.symm f : adjoinTuple K a) = ‖(f : Ω)‖₊ := rfl
      rw [← hf]
      have h6 := congrArg (fun r : ℝ≥0 => (r : ℝ)) (this.trans h5)
      simpa using h6
  · rintro ⟨h1, h2⟩
    refine ⟨fun c => ?_, fun f => ?_, fun y hy => ?_⟩
    · exact compatible_ringHomOfAlgHom hS Q c _ (by simp)
    · have := h1 (hS.ringEquiv f)
      refine ⟨this.1, fun hf1 => this.2 ?_⟩
      have : ‖((f : adjoinTuple K a) : Ω)‖₊ < 1 := hf1
      exact_mod_cast this
    · obtain ⟨l, hl⟩ := (hX y).1 hy
      have := h2 l (hS.ringEquiv ⟨y, (S.𝒜.X_mem i y hy).1⟩) (by simp [hl])
      rw [ringHomOfAlgHom_apply]
      change ‖Q _‖₊ = ‖(y : Ω)‖₊
      rw [← hl]; exact NNReal.eq (by simpa using this)

end ProductChartAtlas

theorem ringHomOfAlgHom_comp_inclusion {L : IntermediateField k Ω} {R₀ R : Subring L} {B₀ B : Subalgebra k Ω} (h₀ : HasSameElements R₀ B₀)
    (hS : HasSameElements R B) (h : B₀ ≤ B) (hR : R₀ ≤ R) (π : B →ₐ[k] Ω) :
    ringHomOfAlgHom h₀ (π.comp (Subalgebra.inclusion h)) = (ringHomOfAlgHom hS π).comp (Subring.inclusion hR) := by
  ext f; rfl

namespace ChartTower
variable {S : ProductChartAtlas κg K a} {TH : ShiftLetterData k Ω p K a FF Θ Θi} {Lt : ExtendedLetters K a FF ℓA Θ Θi} (D : ChartTower S TH Lt)

theorem isPoint_of_mem_level_zero : ∀ Q ∈ D.level 0, IsCentredPoint (centerSubalgebraSupAdjoin D.baseChart a) D.baseChart.x Q := by
  rintro Q ⟨h, π, hπ, hQ⟩
  have e : π = ringHomOfAlgHom D.hasSameElements_base Q := by rw [← hQ]; ext f; rfl
  rw [e] at hπ
  exact (S.mem_points_iff_isPoint (D.j 0) Q).1 hπ

theorem comp_inclusion_mem_level_six : ∀ C : ValuationChart (normValuation Ω) K, D.Ctop.IsDominatedBy C → ∀ (h : centerSubalgebraSupAdjoin D.baseChart a ≤ centerSubalgebraSupAdjoin C a) π, IsCentredPoint (centerSubalgebraSupAdjoin C a) C.x π →
    π.comp (Subalgebra.inclusion h) ∈ D.level 6 := by
  intro C hC h π hπ
  haveI : Fact (C.IsCenterOfFiniteType κg) := ⟨D.isCenterOfFiniteType_of_isDominatedBy hC⟩
  have hSameElements := S.chartRing_index_eq_centerSubalgebraAdjoin C
  have hp : ringHomOfAlgHom hSameElements π ∈ S.𝒜.centredPoints Ω (S.index C) := (S.mem_points_iff_isPoint_of_range_eq _ hSameElements C.x (S.mem_coordSet_index_iff C) π).2 hπ
  have hle : S.𝒜.le (D.j 30) (S.index C) := by
    refine S.𝒜.le_trans _ _ _ (D.le_index_of_le (by norm_num : 30 ≤ 31)) (S.le_of_isDominatedBy ?_)
    rw [S.chart_index]; exact S.isDominatedBy_trans D.top hC
  have h0 : S.𝒜.R (D.j 0) ≤ S.𝒜.R (D.j 30) := S.𝒜.le_R _ _ (D.le_index_of_le (Nat.zero_le _))
  refine ⟨h0, _, comp_inclusion_mem_centredPoints S.𝒜 hle hp, ?_⟩
  ext f; rfl

theorem shiftLetterMap_not_comp_self (b : Bool) {Q : S.𝒜.R (D.j 0) →+* Ω} (hQ : Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j 4)) {s : Fin e → Ω}
    (hs : ∀ i, ‖s i‖₊ ≤ D.ρ) : D.m (thetaLetterIndex n nA (!b)) s (D.m (thetaLetterIndex n nA b) s Q) = Q := by
  have hz : ∀ c, ‖(Fin.append s (0 : Fin e → Ω)) c‖₊ ≤ D.ρ := by
    intro c
    induction c using Fin.addCases with
    | left i => simpa using hs i
    | right i => rw [Fin.append_right]; simp
  cases b
  · have := D.ex (Fin.castAdd n (Fin.castAdd n 1)) Q hQ _ hz
    simpa [exactWordsLeft, exactWordsRight, evalWord, exactPairForm, sum_selectionMatrix_mul, Fin.append_left] using this
  · have := D.ex (Fin.castAdd n (Fin.castAdd n 0)) Q hQ _ hz
    simpa [exactWordsLeft, exactWordsRight, evalWord, exactPairForm, sum_selectionMatrix_mul, Fin.append_left] using this

theorem automorphismLetterMap_not_comp_self (b : Bool) (t : Fin n) {Q : S.𝒜.R (D.j 0) →+* Ω} (hQ : Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j 4)) :
    D.m (phiLetterIndex n nA (!b) t) (fun _ => 0) (D.m (phiLetterIndex n nA b t) (fun _ => 0) Q) = Q := by
  have hz : ∀ c, ‖(0 : Fin (e + e) → Ω) c‖₊ ≤ D.ρ := fun c => by simp
  cases b
  · have := D.ex (Fin.natAdd (2 + n) t) Q hQ _ hz
    simpa [exactWordsLeft, exactWordsRight, evalWord, Fin.append_right] using this
  · have := D.ex (Fin.castAdd n (Fin.natAdd 2 t)) Q hQ _ hz
    simpa [exactWordsLeft, exactWordsRight, evalWord, Fin.append_left, Fin.append_right] using this

theorem letterMaps_not_comp_self_of_mem_level_two : ∀ Q ∈ D.level 2, ∀ b, (∀ s, (∀ i, ‖s i‖₊ ≤ D.ρ) → D.thetaAction (!b) s (D.thetaAction b s Q) = Q) ∧
    ∀ t, D.familyAction (!b) t (D.familyAction b t Q) = Q := by
  intro Q hQ b
  have hQExt10 : ringHomOfAlgHom D.hasSameElements_base Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (9 + 1)) := hQ
  have hQ4 : ringHomOfAlgHom D.hasSameElements_base Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j 4) := D.atlasLevel_subset_of_le (by norm_num) hQExt10
  refine ⟨fun s hs => ?_, fun t => ?_⟩
  · obtain ⟨e1, h1⟩ := D.ringHomOfAlgHom_shiftMap (b := b) (by norm_num) hQExt10 hs
    have h1' : ringHomOfAlgHom D.hasSameElements_base (D.thetaAction b s Q) ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (8 + 1)) := h1
    obtain ⟨e2, -⟩ := D.ringHomOfAlgHom_shiftMap (b := !b) (by norm_num) h1' hs
    apply ringHomOfAlgHom_injective D.hasSameElements_base
    rw [e2, e1, D.shiftLetterMap_not_comp_self b hQ4 hs]
  · obtain ⟨e1, h1⟩ := D.ringHomOfAlgHom_automorphismMap (b := b) (t := t) (by norm_num) hQExt10
    have h1' : ringHomOfAlgHom D.hasSameElements_base (D.familyAction b t Q) ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (8 + 1)) := h1
    obtain ⟨e2, -⟩ := D.ringHomOfAlgHom_automorphismMap (b := !b) (t := t) (by norm_num) h1'
    apply ringHomOfAlgHom_injective D.hasSameElements_base
    rw [e2, e1, D.automorphismLetterMap_not_comp_self b t hQ4]

end ChartTower
end Desingularization.LogResolution.PushedBall.ChartPointTower
