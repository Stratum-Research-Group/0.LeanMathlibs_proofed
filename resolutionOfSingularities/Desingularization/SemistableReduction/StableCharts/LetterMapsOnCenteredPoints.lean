import Desingularization.SemistableReduction.StableCharts.ChartTowerData
import Desingularization.SemistableReduction.StableCharts.MonomialNorms
import Desingularization.SemistableReduction.EquivariantFamilies.IntegerToAmbient
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.TowerOverChart
open Desingularization.SemistableReduction.FormalFlows.HenselianExtensionMap Desingularization.SemistableReduction.LocalMonomialization

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → IsometricFamily K a}
  {nA : ℕ} {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω e} {p : ℕ}

section
variable (Lt : ExtendedLetters K a FF ℓA Θ Θi)

@[simp] theorem letterAt_thetaIndex (b : Bool) : letters Lt (thetaLetterIndex n nA b) = Lt.Θ' b := by
  cases b <;> simp [letters, thetaLetterIndex, Fin.append_left]

@[simp] theorem letterAt_phiIndex (b : Bool) (t : Fin n) : letters Lt (familyLetterIndex n nA b t) = Lt.φ' b t := by
  cases b <;> simp [letters, familyLetterIndex, Fin.append_left, Fin.append_right]

@[simp] theorem letterAt_axisIndex (l : Fin nA) : letters Lt (extraLetterIndex n nA l) = Lt.A' l := by
  simp [letters, extraLetterIndex, Fin.append_right]

theorem sum_selectorCoeff_mul_eq_apply {M : ℕ} (f : Fin e → Fin M) (z : Fin M → Ω) (i : Fin e) :
    ∑ m, ((coordinateForm e M f i m : ℤ) : Ω) * z m = z (f i) := by
  simp [coordinateForm]

end

namespace ProductChartAtlas
variable (S : ProductChartAtlas K a)

theorem mem_centredPoints_iff_isCentredPoint_of_sameElements (i : S.𝒜.ι) {B : Subalgebra k Ω} (hS : SameElements (S.𝒜.R i) B) {r : ℕ} (x : Fin r → Ω)
    (hX : ∀ y : adjoinTuple K a, y ∈ S.𝒜.X i ↔ (y : Ω) ∈ Set.range x) (Q : B →ₐ[k] Ω) :
    pointRingHom hS Q ∈ S.𝒜.centredPoints Ω i ↔ IsCentredPoint B x Q := by
  constructor
  · rintro ⟨-, h2, h3⟩
    refine ⟨fun f => ?_, fun l f hf => ?_⟩
    · have := h2 (hS.ringEquiv.symm f)
      refine ⟨this.1, fun hf1 => this.2 ?_⟩
      change ‖(f : Ω)‖₊ < 1; exact_mod_cast hf1
    · have hx : (hS.ringEquiv.symm f : adjoinTuple K a) ∈ S.𝒜.X i := (hX _).2 ⟨l, hf.symm⟩
      have := h3 _ hx
      have e : (⟨_, (S.𝒜.X_mem i _ hx).1⟩ : S.𝒜.R i) = hS.ringEquiv.symm f := rfl
      rw [e, pointRingHom_apply, RingEquiv.apply_symm_apply] at this
      have h5 : adjoinValuation K a (hS.ringEquiv.symm f : adjoinTuple K a) = ‖(f : Ω)‖₊ := rfl
      rw [← hf]
      have h6 := congrArg (fun r : ℝ≥0 => (r : ℝ)) (this.trans h5)
      simpa using h6
  · rintro ⟨h1, h2⟩
    refine ⟨fun c => ?_, fun f => ?_, fun y hy => ?_⟩
    · exact isScalarCompatible_pointRingHom hS Q c _ (by simp)
    · have := h1 (hS.ringEquiv f)
      refine ⟨this.1, fun hf1 => this.2 ?_⟩
      have : ‖((f : adjoinTuple K a) : Ω)‖₊ < 1 := hf1
      exact_mod_cast this
    · obtain ⟨l, hl⟩ := (hX y).1 hy
      have := h2 l (hS.ringEquiv ⟨y, (S.𝒜.X_mem i y hy).1⟩) (by simp [hl])
      rw [pointRingHom_apply]
      change ‖Q _‖₊ = ‖(y : Ω)‖₊
      rw [← hl]; exact NNReal.eq (by simpa using this)

end ProductChartAtlas

theorem pointRingHom_comp_inclusion {L : IntermediateField k Ω} {R₀ R : Subring L} {B₀ B : Subalgebra k Ω} (h₀ : SameElements R₀ B₀)
    (hS : SameElements R B) (h : B₀ ≤ B) (hR : R₀ ≤ R) (π : B →ₐ[k] Ω) :
    pointRingHom h₀ (π.comp (Subalgebra.inclusion h)) = (pointRingHom hS π).comp (Subring.inclusion hR) := by
  ext f; rfl

namespace ChartTowerData
variable {S : ProductChartAtlas K a} {TH : ThetaPushAxioms k Ω p K a FF Θ Θi} {Lt : ExtendedLetters K a FF ℓA Θ Θi} (D : ChartTowerData S TH Lt)

theorem isCentredPoint_of_mem_level_zero : ∀ Q ∈ D.extendablePoints 0, IsCentredPoint (productChartRing D.baseChart a) D.baseChart.x Q := by
  rintro Q ⟨h, π, hπ, hQ⟩
  have e : π = pointRingHom D.baseIdentification Q := by rw [← hQ]; ext f; rfl
  rw [e] at hπ
  exact (S.mem_centredPoints_iff_isCentredPoint (D.j 0) Q).1 hπ

theorem comp_inclusion_mem_level_six_of_isDominatedBy : ∀ C : MonomialChart (normValuation Ω) K, D.Ctop.IsDominatedBy C → ∀ (h : productChartRing D.baseChart a ≤ productChartRing C a) π, IsCentredPoint (productChartRing C a) C.x π →
    π.comp (Subalgebra.inclusion h) ∈ D.extendablePoints 6 := by
  intro C hC h π hπ
  have hSameElements := S.sameElements_chartRing_productChartRing C
  have hp : pointRingHom hSameElements π ∈ S.𝒜.centredPoints Ω (S.eA.symm C) := (S.mem_centredPoints_iff_isCentredPoint_of_sameElements _ hSameElements C.x (S.mem_monomialCoordinates_iff C) π).2 hπ
  have hle : S.𝒜.le (D.j 30) (S.eA.symm C) := by
    refine S.𝒜.le_trans _ _ _ (D.isDominatedBy_chartIndex_of_le (by norm_num : 30 ≤ 31)) (S.atlas_isDominatedBy_of_isDominatedBy ?_)
    rw [S.eA.apply_symm_apply]; exact S.isDominatedBy_trans D.top hC
  have h0 : S.𝒜.R (D.j 0) ≤ S.𝒜.R (D.j 30) := S.𝒜.le_R _ _ (D.isDominatedBy_chartIndex_of_le (Nat.zero_le _))
  refine ⟨h0, _, comp_inclusion_mem_centredPoints S.𝒜 hle hp, ?_⟩
  ext f; rfl

theorem thetaLetterMap_not_comp_eq_self (b : Bool) {Q : S.𝒜.R (D.j 0) →+* Ω} (hQ : Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j 4)) {s : Fin e → Ω}
    (hs : ∀ i, ‖s i‖₊ ≤ D.ρ) : D.m (thetaLetterIndex n nA (!b)) s (D.m (thetaLetterIndex n nA b) s Q) = Q := by
  have hz : ∀ c, ‖(Fin.append s (0 : Fin e → Ω)) c‖₊ ≤ D.ρ := by
    intro c
    induction c using Fin.addCases with
    | left i => simpa using hs i
    | right i => rw [Fin.append_right]; simp
  cases b
  · have := D.ex (Fin.castAdd n (Fin.castAdd n 1)) Q hQ _ hz
    simpa [exactWordsLeft, exactWordsRight, evalWord, exactPairForm, sum_selectorCoeff_mul_eq_apply, Fin.append_left] using this
  · have := D.ex (Fin.castAdd n (Fin.castAdd n 0)) Q hQ _ hz
    simpa [exactWordsLeft, exactWordsRight, evalWord, exactPairForm, sum_selectorCoeff_mul_eq_apply, Fin.append_left] using this

theorem phiLetterMap_not_comp_eq_self (b : Bool) (t : Fin n) {Q : S.𝒜.R (D.j 0) →+* Ω} (hQ : Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j 4)) :
    D.m (familyLetterIndex n nA (!b) t) (fun _ => 0) (D.m (familyLetterIndex n nA b t) (fun _ => 0) Q) = Q := by
  have hz : ∀ c, ‖(0 : Fin (e + e) → Ω) c‖₊ ≤ D.ρ := fun c => by simp
  cases b
  · have := D.ex (Fin.natAdd (2 + n) t) Q hQ _ hz
    simpa [exactWordsLeft, exactWordsRight, evalWord, Fin.append_right] using this
  · have := D.ex (Fin.castAdd n (Fin.natAdd 2 t)) Q hQ _ hz
    simpa [exactWordsLeft, exactWordsRight, evalWord, Fin.append_left, Fin.append_right] using this

theorem letterMaps_not_comp_eq_self_of_mem_level_two : ∀ Q ∈ D.extendablePoints 2, ∀ b, (∀ s, (∀ i, ‖s i‖₊ ≤ D.ρ) → D.thetaAction (!b) s (D.thetaAction b s Q) = Q) ∧
    ∀ t, D.familyAction (!b) t (D.familyAction b t Q) = Q := by
  intro Q hQ b
  have hQExt10 : pointRingHom D.baseIdentification Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (9 + 1)) := hQ
  have hQ4 : pointRingHom D.baseIdentification Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j 4) := D.atlasLevel_subset_of_le (by norm_num) hQExt10
  refine ⟨fun s hs => ?_, fun t => ?_⟩
  · obtain ⟨e1, h1⟩ := D.pointRingHom_thetaLetterMap_eq_and_mem_level (b := b) (by norm_num) hQExt10 hs
    have h1' : pointRingHom D.baseIdentification (D.thetaAction b s Q) ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (8 + 1)) := h1
    obtain ⟨e2, -⟩ := D.pointRingHom_thetaLetterMap_eq_and_mem_level (b := !b) (by norm_num) h1' hs
    apply pointRingHom_injective D.baseIdentification
    rw [e2, e1, D.thetaLetterMap_not_comp_eq_self b hQ4 hs]
  · obtain ⟨e1, h1⟩ := D.pointRingHom_phiLetterMap_eq_and_mem_level (b := b) (t := t) (by norm_num) hQExt10
    have h1' : pointRingHom D.baseIdentification (D.familyAction b t Q) ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (8 + 1)) := h1
    obtain ⟨e2, -⟩ := D.pointRingHom_phiLetterMap_eq_and_mem_level (b := !b) (t := t) (by norm_num) h1'
    apply pointRingHom_injective D.baseIdentification
    rw [e2, e1, D.phiLetterMap_not_comp_eq_self b t hQ4]

end ChartTowerData
end Desingularization.SemistableReduction.FormalFlows.TowerOverChart
