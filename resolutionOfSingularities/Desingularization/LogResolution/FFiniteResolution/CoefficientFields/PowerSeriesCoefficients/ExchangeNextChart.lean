import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.StepListRecords
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.RegularLocalRingLogRegular
open scoped NNReal IntermediateField
open Polynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeNextChart

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem ground_mem_ambientSubring (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (S : CoordinateChart p w σ.κ σ.l) (g : σ.κ) :
    (g : Ω) ∈ S.ambientSubring := by
  show (g : Ω) ∈ (S.S.map σ.l.val)
  exact ⟨algebraMap σ.κ σ.l g, S.S.algebraMap_mem g, rfl⟩

def groundToChartRing (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (S : CoordinateChart p w σ.κ σ.l) : σ.κ →+* S.ambientSubring where
  toFun g := ⟨g, ground_mem_ambientSubring σ S g⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

noncomputable def groundHom (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) : σ.κ →+* Ω :=
  rc.sig.comp (groundToChartRing σ rc.Sp)

noncomputable def groundImage (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) : Subfield Ω := (groundHom σ rc).fieldRange

theorem mem_groundImage_iff (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) (x : Ω) :
    x ∈ groundImage σ rc ↔ ∃ g : rc.Sp.ambientSubring, (g : Ω) ∈ σ.κ ∧ rc.sig g = x := by
  unfold groundImage
  rw [RingHom.mem_fieldRange]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨groundToChartRing σ rc.Sp g, g.2, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨⟨g, hg⟩, rfl⟩

noncomputable def groundEquiv (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) : κ₀ ≃+* groundImage σ rc :=
  σ.ι.trans (groundHom σ rc).rangeRestrictFieldEquiv

theorem coe_groundEquiv (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) (a : κ₀) :
    ((groundEquiv σ rc a : groundImage σ rc) : Ω) = rc.sig (groundToChartRing σ rc.Sp (σ.ι a)) := rfl

theorem valuation_groundEquiv_sub_le (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ)
    (hE : ∀ g : rc.Sp.ambientSubring, w (rc.sig g - (g : Ω)) ≤ w rc.δ₀) (a : κ₀) :
    w (((groundEquiv σ rc a : groundImage σ rc) : Ω) - a) ≤ max (w rc.δ₀) σ.ρ := by
  rw [coe_groundEquiv]
  have e : rc.sig (groundToChartRing σ rc.Sp (σ.ι a)) - (a : Ω) =
      (rc.sig (groundToChartRing σ rc.Sp (σ.ι a)) - ((groundToChartRing σ rc.Sp (σ.ι a) : rc.Sp.ambientSubring) : Ω)) + (((σ.ι a : σ.κ) : Ω) - a) := by
    show _ = (_ - ((σ.ι a : σ.κ) : Ω)) + _
    ring
  rw [e]
  exact (w.map_add _ _).trans (max_le_max (hE _) (σ.hι a))

theorem isTriviallyValued_groundImage (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ)
    (hE : ∀ g : rc.Sp.ambientSubring, w (rc.sig g - (g : Ω)) ≤ w rc.δ₀) (hδ : w rc.δ₀ < 1) : IsTriviallyValued w (groundImage σ rc) := by
  rintro ⟨x, hx⟩ hx0
  obtain ⟨g, hg, rfl⟩ := (mem_groundImage_iff σ rc x).1 hx
  have hg0 : (g : Ω) ≠ 0 := by
    intro h
    apply hx0
    have : g = 0 := Subtype.ext h
    simp [this]
  have h1 : w (g : Ω) = 1 := σ.triv ⟨g, hg⟩ hg0
  show w (rc.sig g) = 1
  rw [← h1]
  apply Valuation.map_eq_of_sub_lt
  rw [h1]
  exact lt_of_le_of_lt (hE g) hδ

theorem isFFinite_groundImage (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) : ThickLocalUniformization.IsFFinite (groundImage σ rc) p := by
  have h0 := σ.ffin
  unfold ThickLocalUniformization.IsFFinite at h0 ⊢
  let e : σ.κ ≃+* groundImage σ rc := (groundHom σ rc).rangeRestrictFieldEquiv
  have hfr : frobenius (groundImage σ rc) p =
      ((e : σ.κ →+* groundImage σ rc).comp (frobenius σ.κ p)).comp (e.symm : groundImage σ rc →+* σ.κ) := by
    refine RingHom.ext fun x => ?_
    rw [RingHom.comp_apply, RingHom.comp_apply, frobenius_def, frobenius_def]
    show x ^ p = e ((e.symm x) ^ p)
    rw [map_pow, RingEquiv.apply_symm_apply]
  rw [hfr]
  exact (RingHom.Finite.of_surjective _ e.surjective).comp h0 |>.comp
    (RingHom.Finite.of_surjective _ e.symm.surjective)

noncomputable def shiftedCoord (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) : Ω := (σ.U - rc.c) / rc.b

noncomputable def imageAdjoinField (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) : IntermediateField (groundImage σ rc) Ω :=
  IntermediateField.adjoin (groundImage σ rc) (Set.range rc.sig ∪ {shiftedCoord σ rc})

noncomputable def nextCoord (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) : Ω :=
  if rc.wlog then (rc.wc : Ω) / rc.sig rc.wc - 1 else (rc.wc : Ω) - rc.sig rc.wc

def StepHypotheses (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (j : ℕ) (a : Ω) (rc : StepRecord p w σ.toUniformizationState) : Prop :=
  IsPrepared p w σ.toUniformizationState j a ∧ ¬ IsRamifiedCase p w σ ∧ TwistedCaseListConditions p w σ j a rc ∧ HassePreservingTwistNearId p w σ rc

def HasNextFieldInvariants (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) : Prop :=
  Desingularization.IsRankOneFunctionFieldValuation (groundImage σ rc) (Desingularization.restrict w (imageAdjoinField σ rc)) ∧ ThickLocalUniformization.IsThick p (Desingularization.restrict w (imageAdjoinField σ rc)) ∧
  Algebra.trdeg (groundImage σ rc) (imageAdjoinField σ rc) + 1 = (n₀ : Cardinal) ∧ ThickLocalUniformization.InValuationClosure w ((imageAdjoinField σ rc : Set Ω)) K₀ ∧
  Desingularization.rationalRank (Desingularization.restrict w (imageAdjoinField σ rc)) = r₀ ∧ Desingularization.residueTrdeg (groundImage σ rc) (Desingularization.restrict w (imageAdjoinField σ rc)) = d₀ ∧
  (∀ ε : ℝ≥0, 0 < ε → ∃ g ∈ K₀, w (nextCoord σ rc - g) < ε) ∧
  ThickLocalUniformization.InValuationClosure w K₀ ((imageAdjoinField σ rc ⊔ (groundImage σ rc)⟮nextCoord σ rc⟯ : IntermediateField (groundImage σ rc) Ω) : Set Ω) ∧
  ThickLocalUniformization.IsThick p (Desingularization.restrict w (imageAdjoinField σ rc ⊔ (groundImage σ rc)⟮nextCoord σ rc⟯)) ∧
  Desingularization.rationalRank (Desingularization.restrict w (imageAdjoinField σ rc ⊔ (groundImage σ rc)⟮nextCoord σ rc⟯)) = r₀ ∧
  Desingularization.residueTrdeg (groundImage σ rc) (Desingularization.restrict w (imageAdjoinField σ rc ⊔ (groundImage σ rc)⟮nextCoord σ rc⟯)) = d₀ ∧
  Transcendental (imageAdjoinField σ rc) (nextCoord σ rc) ∧ Function.Injective rc.sig

def IsNextChart (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) (ch : CoordinateChart p w (groundImage σ rc) (imageAdjoinField σ rc)) : Prop :=
  Set.range rc.sig ⊆ (ch.ambientSubring : Set Ω) ∧ shiftedCoord σ rc ∈ ch.ambientSubring ∧
  BaseLeMonomialFractionRing p w ({x | ∃ g : rc.Sp.ambientSubring, (g : Ω) ∈ ((rc.Sp.B.map σ.l.val : Subalgebra σ.κ Ω) : Set Ω) ∧
     rc.sig g = x} ∪ {shiftedCoord σ rc}) ch ∧
  (∀ g : rc.Sp.ambientSubring, ((∃ i, (g : Ω) = rc.Sp.boundary p w i) ∨ ∃ i, (g : Ω) = ((rc.Sp.y i : rc.Sp.S) : Ω)) →
     IsMonomialInChart p w ch (rc.sig g)) ∧
  ∃ hl : rc.Sp.ambientSubring, (hl : Ω) = rc.h ∧ IsMonomialInChart p w ch (rc.sig hl)

noncomputable def nextRing (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) (ch : CoordinateChart p w (groundImage σ rc) (imageAdjoinField σ rc)) :
    Subring Ω :=
  Subring.closure (Desingularization.LogResolution.LocalMonomialization.centerLocalization w ((ch.S.map (imageAdjoinField σ rc).val) ⊔ Algebra.adjoin (groundImage σ rc) {nextCoord σ rc}))

variable (p) in
def HasNextFieldInvariantsOfStepHypotheses : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (j : ℕ) (a : Ω)
    (rc : StepRecord p w σ.toUniformizationState), StepHypotheses σ j a rc → HasNextFieldInvariants σ.toUniformizationState rc

variable (p) in
def ExistsChart : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (j : ℕ) (a : Ω)
    (rc : StepRecord p w σ.toUniformizationState), StepHypotheses σ j a rc → HasNextFieldInvariants σ.toUniformizationState rc →
    ∃ ch : CoordinateChart p w (groundImage σ.toUniformizationState rc) (imageAdjoinField σ.toUniformizationState rc), IsNextChart σ.toUniformizationState rc ch

variable (p) in
def ExpansionInNextCoord : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (j : ℕ) (a : Ω)
    (rc : StepRecord p w σ.toUniformizationState), StepHypotheses σ j a rc → HasNextFieldInvariants σ.toUniformizationState rc →
    ∀ ch : CoordinateChart p w (groundImage σ.toUniformizationState rc) (imageAdjoinField σ.toUniformizationState rc), IsNextChart σ.toUniformizationState rc ch →
    (rc.Sp.ambientSubring : Set Ω) ⊆ adicCompletion w (nextRing σ.toUniformizationState rc ch) ∧
    ∃ Ψ' : ℕ → Ω, (∀ i, Ψ' i ∈ adicCompletion w ch.ambientSubring) ∧ ValuationHasSum w (fun i => Ψ' i * nextCoord σ.toUniformizationState rc ^ i) ψ ∧
      potential w (imageAdjoinField σ.toUniformizationState rc : Set Ω) (nextCoord σ.toUniformizationState rc) Ψ' * (p ^ j : ℕ) ≤ σ.potential

theorem valuation_le_one_of_mem_ambientSubring {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l) {g : Ω} (hg : g ∈ S.ambientSubring) :
    w g ≤ 1 := by
  obtain ⟨x, hx, rfl⟩ := (show g ∈ S.S.map l.val from hg)
  obtain ⟨_, _, _, hle, _⟩ := S.regm
  exact hle ⟨x, hx⟩

theorem valuation_exchangeIncrement_lt_one (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (j : ℕ) (a : Ω) (rc : StepRecord p w σ.toUniformizationState)
    (hC : ExchangeStepData p w σ j a rc) : w rc.δ₀ < 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hb0, hwb, _, _, ha', _, _, _, _, hlt, hprod⟩ := hC
  have hwb0 : w rc.b ≠ 0 := (Valuation.ne_zero_iff w).2 hb0
  have hT : w ((σ.U - rc.c) / rc.b) = 1 := by
    rw [map_div₀, ← hwb, div_self hwb0]
  have ha1 : w ((rc.a - rc.c ^ p ^ rc.j) / rc.b ^ p ^ rc.j) ≤ 1 := valuation_le_one_of_mem_ambientSubring rc.Sp ha'
  have hle : w (((σ.U - rc.c) / rc.b) ^ p ^ rc.j - (rc.a - rc.c ^ p ^ rc.j) / rc.b ^ p ^ rc.j) ≤ 1 := by
    refine (Valuation.map_sub w _ _).trans (max_le ?_ ha1)
    rw [map_pow, hT, one_pow]
  by_contra hge'
  have hge : 1 ≤ w rc.δ₀ := not_lt.1 hge'
  have h1 : 1 < w rc.h := lt_of_le_of_lt hge hlt
  have : 1 < w rc.δ₀ * w rc.h := by
    calc (1 : ℝ≥0) < w rc.h := h1
      _ = 1 * w rc.h := (one_mul _).symm
      _ ≤ w rc.δ₀ * w rc.h := by gcongr
  exact absurd (hprod ▸ this) (not_lt.2 hle)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeNextChart

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeNextChart

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

variable (p) in
def ChartParametersNeZero : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0) (κ : Subfield Ω) (l : IntermediateField κ Ω)
    (S : CoordinateChart p w κ l) (i : Fin S.c), ((S.y i : S.S) : Ω) ≠ 0

theorem mem_ambientSubring_of_mem_base {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l) {x : Ω}
    (hx : x ∈ (S.B.map l.val : Subalgebra κ Ω)) : x ∈ S.ambientSubring := by
  obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.1 hx
  have : y ∈ S.S := (S.loc y).2 ⟨y, hy, 1, S.B.one_mem, map_one _, (div_one _).symm⟩
  exact Subalgebra.mem_map.2 ⟨y, this, rfl⟩

theorem exists_mul_eq_of_mem_ambientSubring {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l) {g : Ω} (hg : g ∈ S.ambientSubring) :
    ∃ X ∈ (S.B.map l.val : Subalgebra κ Ω), ∃ Z ∈ (S.B.map l.val : Subalgebra κ Ω), w Z = 1 ∧ g * Z = X := by
  obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.1 (show g ∈ S.S.map l.val from hg)
  obtain ⟨X, hX, Z, hZ, hZ1, hyXZ⟩ := (S.loc y).1 hy
  have hZ1' : w (Z : Ω) = 1 := hZ1
  have hZ0 : (Z : Ω) ≠ 0 := by intro h; rw [h, map_zero] at hZ1'; exact zero_ne_one hZ1'
  refine ⟨X, Subalgebra.mem_map.2 ⟨X, hX, rfl⟩, Z, Subalgebra.mem_map.2 ⟨Z, hZ, rfl⟩, hZ1', ?_⟩
  show (y : Ω) * Z = X
  rw [hyXZ]
  push_cast
  field_simp

theorem inv_mem_ambientSubring {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l) {u : Ω} (hu : u ∈ S.ambientSubring)
    (hu1 : w u = 1) : u⁻¹ ∈ S.ambientSubring := by
  obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.1 (show u ∈ S.S.map l.val from hu)
  obtain ⟨G, hG, H, hH, hH1, hyGH⟩ := (S.loc y).1 hy
  have hH1' : w (H : Ω) = 1 := hH1
  have hy1 : w (y : Ω) = 1 := hu1
  have hyeq : (y : Ω) = (G : Ω) / (H : Ω) := by rw [hyGH]; push_cast; rfl
  have hG1 : w (G : Ω) = 1 := by
    have : w (y : Ω) = w (G : Ω) / w (H : Ω) := by rw [hyeq, map_div₀]
    rw [hH1', div_one] at this; rw [← this, hy1]
  have hG0 : (G : l) ≠ 0 := by
    intro h; have : (G : Ω) = 0 := by rw [h]; rfl
    rw [this, map_zero] at hG1; exact zero_ne_one hG1
  have hmem : y⁻¹ ∈ S.S := (S.loc y⁻¹).2 ⟨H, hH, G, hG, hG1, by rw [hyGH, inv_div]⟩
  exact Subalgebra.mem_map.2 ⟨y⁻¹, hmem, by simp⟩

open Classical in
noncomputable def twistedGenerators (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) (s : Finset σ.l) : Finset Ω :=
  s.image (fun x : σ.l => if h : ((x : Ω)) ∈ rc.Sp.ambientSubring then rc.sig ⟨x, h⟩ else 0) ∪ {shiftedCoord σ rc}

noncomputable def twistedGeneratedAlgebra (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) (s : Finset σ.l) :
    Subalgebra (groundImage σ rc) Ω :=
  Algebra.adjoin (groundImage σ rc) (twistedGenerators σ rc s : Set Ω)

open Classical in
theorem substitution_mem_twistedGeneratedAlgebra (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) (s : Finset σ.l)
    (hs : Algebra.adjoin σ.κ (s : Set σ.l) = rc.Sp.B) (g : rc.Sp.ambientSubring)
    (hg : (g : Ω) ∈ (rc.Sp.B.map σ.l.val : Subalgebra σ.κ Ω)) : rc.sig g ∈ twistedGeneratedAlgebra σ rc s := by
  have hB : (rc.Sp.B.map σ.l.val : Subalgebra σ.κ Ω) = Algebra.adjoin σ.κ (σ.l.val '' (s : Set σ.l)) := by
    rw [← hs, Algebra.adjoin_image]
  obtain ⟨g, hgr⟩ := g
  have hg' : g ∈ Algebra.adjoin σ.κ (σ.l.val '' (s : Set σ.l)) := hB ▸ hg
  suffices H : ∀ x (hx : x ∈ Algebra.adjoin σ.κ (σ.l.val '' (s : Set σ.l))), ∀ h : x ∈ rc.Sp.ambientSubring,
      rc.sig ⟨x, h⟩ ∈ twistedGeneratedAlgebra σ rc s from H g hg' hgr
  intro x hx
  have toR : ∀ y, y ∈ Algebra.adjoin σ.κ (σ.l.val '' (s : Set σ.l)) → y ∈ rc.Sp.ambientSubring :=
    fun y hy => mem_ambientSubring_of_mem_base rc.Sp (by rw [hB]; exact hy)
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    intro h
    obtain ⟨y, hy, rfl⟩ := hx
    apply Algebra.subset_adjoin
    rw [Finset.mem_coe, twistedGenerators]
    apply Finset.mem_union_left
    rw [Finset.mem_image]
    exact ⟨y, Finset.mem_coe.1 hy, dif_pos h⟩
  | algebraMap r =>
    intro h
    have hm : rc.sig ⟨algebraMap σ.κ Ω r, h⟩ ∈ groundImage σ rc := (mem_groundImage_iff σ rc _).2 ⟨⟨_, h⟩, r.2, rfl⟩
    exact (twistedGeneratedAlgebra σ rc s).algebraMap_mem (⟨_, hm⟩ : groundImage σ rc)
  | add x y hx hy ihx ihy =>
    intro h
    have e : (⟨x + y, h⟩ : rc.Sp.ambientSubring) = ⟨x, toR x hx⟩ + ⟨y, toR y hy⟩ := rfl
    rw [e, map_add]
    exact add_mem (ihx (toR x hx)) (ihy (toR y hy))
  | mul x y hx hy ihx ihy =>
    intro h
    have e : (⟨x * y, h⟩ : rc.Sp.ambientSubring) = ⟨x, toR x hx⟩ * ⟨y, toR y hy⟩ := rfl
    rw [e, map_mul]
    exact mul_mem (ihx (toR x hx)) (ihy (toR y hy))

theorem valuation_substitution_eq_one (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ)
    (hE : ∀ g : rc.Sp.ambientSubring, w (rc.sig g - (g : Ω)) ≤ w rc.δ₀) (hδ : w rc.δ₀ < 1) (g : rc.Sp.ambientSubring)
    (hg : w (g : Ω) = 1) : w (rc.sig g) = 1 := by
  rw [← hg]
  apply Valuation.map_eq_of_sub_lt
  rw [hg]
  exact lt_of_le_of_lt (hE g) hδ

theorem valuation_substitution_le_one (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ)
    (hE : ∀ g : rc.Sp.ambientSubring, w (rc.sig g - (g : Ω)) ≤ w rc.δ₀) (hδ : w rc.δ₀ < 1) (g : rc.Sp.ambientSubring) :
    w (rc.sig g) ≤ 1 := by
  have e : rc.sig g = (rc.sig g - (g : Ω)) + (g : Ω) := by ring
  rw [e]
  exact (w.map_add _ _).trans (max_le ((hE g).trans hδ.le) (valuation_le_one_of_mem_ambientSubring rc.Sp g.2))

theorem exists_substitution_eq_div (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ)
    (hE : ∀ g : rc.Sp.ambientSubring, w (rc.sig g - (g : Ω)) ≤ w rc.δ₀) (hδ : w rc.δ₀ < 1) (g : rc.Sp.ambientSubring) :
    ∃ X Z : rc.Sp.ambientSubring, (X : Ω) ∈ (rc.Sp.B.map σ.l.val : Subalgebra σ.κ Ω) ∧
      (Z : Ω) ∈ (rc.Sp.B.map σ.l.val : Subalgebra σ.κ Ω) ∧ w (rc.sig Z) = 1 ∧ rc.sig g = rc.sig X / rc.sig Z := by
  obtain ⟨X, hX, Z, hZ, hZ1, hgZ⟩ := exists_mul_eq_of_mem_ambientSubring rc.Sp g.2
  let Xr : rc.Sp.ambientSubring := ⟨X, mem_ambientSubring_of_mem_base rc.Sp hX⟩
  let Zr : rc.Sp.ambientSubring := ⟨Z, mem_ambientSubring_of_mem_base rc.Sp hZ⟩
  have h1 : w (rc.sig Zr) = 1 := valuation_substitution_eq_one σ rc hE hδ Zr hZ1
  have h0 : rc.sig Zr ≠ 0 := by intro h; rw [h, map_zero] at h1; exact zero_ne_one h1
  refine ⟨Xr, Zr, hX, hZ, h1, ?_⟩
  have e : g * Zr = Xr := Subtype.ext hgZ
  rw [eq_div_iff h0, ← map_mul, e]

def valuationSubalgebra (κ : Subfield Ω) (htv : IsTriviallyValued w κ) : Subalgebra κ Ω where
  carrier := {x | w x ≤ 1}
  mul_mem' {a b} ha hb := by
    show w (a * b) ≤ 1
    rw [map_mul]; exact mul_le_one' ha hb
  add_mem' {a b} ha hb := (w.map_add a b).trans (max_le ha hb)
  algebraMap_mem' r := by
    show w (r : Ω) ≤ 1
    by_cases h : (r : Ω) = 0
    · rw [h, map_zero]; exact zero_le_one
    · exact (htv r h).le

theorem coe_localization_mem_ambientSubring {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l) (z : S.S) :
    ((z : l) : Ω) ∈ S.ambientSubring :=
  Subalgebra.mem_map.2 ⟨z, z.2, rfl⟩

theorem baseLeMonomialFractionRing_of_subset_closure {κ : Subfield Ω} {l : IntermediateField κ Ω} {A X : Set Ω} (C : CoordinateChart p w κ l)
    (hAX : A ⊆ Subring.closure X) (h : BaseLeMonomialFractionRing p w A C) : BaseLeMonomialFractionRing p w X C := by
  obtain ⟨s, b, hs, hb, hm, hB⟩ := h
  have hcl : Subring.closure A ≤ Subring.closure X := Subring.closure_le.2 hAX
  refine ⟨s, b, fun a ha => hcl (hs a ha), hcl hb, hm, hB.trans (SetLike.coe_subset_coe.2 ?_)⟩
  exact Subring.closure_le.2 (Set.union_subset (hAX.trans (Subring.closure_mono Set.subset_union_left))
    (Set.subset_union_right.trans Subring.subset_closure))

open Classical in
theorem twistedGeneratedAlgebra_subset_closure (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) (s : Finset σ.l)
    (hs : Algebra.adjoin σ.κ (s : Set σ.l) = rc.Sp.B) :
    (twistedGeneratedAlgebra σ rc s : Set Ω) ⊆ Subring.closure ({x | ∃ g : rc.Sp.ambientSubring,
      (g : Ω) ∈ ((rc.Sp.B.map σ.l.val : Subalgebra σ.κ Ω) : Set Ω) ∧ rc.sig g = x} ∪ {shiftedCoord σ rc}) := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Finset.mem_coe, twistedGenerators, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hx
    rcases hx with ⟨y, hy, rfl⟩ | rfl
    · by_cases h : ((y : Ω)) ∈ rc.Sp.ambientSubring
      · rw [dif_pos h]
        have hyB : y ∈ rc.Sp.B := hs ▸ Algebra.subset_adjoin (Finset.mem_coe.2 hy)
        exact Subring.subset_closure (Or.inl ⟨⟨y, h⟩, Subalgebra.mem_map.2 ⟨y, hyB, rfl⟩, rfl⟩)
      · rw [dif_neg h]; exact zero_mem _
    · exact Subring.subset_closure (Or.inr rfl)
  | algebraMap r =>
    obtain ⟨g, hg, hgr⟩ := (mem_groundImage_iff σ rc r).1 r.2
    have hgB : (g : Ω) ∈ (rc.Sp.B.map σ.l.val : Subalgebra σ.κ Ω) :=
      (rc.Sp.B.map σ.l.val).algebraMap_mem (⟨g, hg⟩ : σ.κ)
    exact Subring.subset_closure (Or.inl ⟨g, hgB, hgr⟩)
  | add x y _ _ ihx ihy => exact add_mem ihx ihy
  | mul x y _ _ ihx ihy => exact mul_mem ihx ihy

theorem eq_sum_range_of_valuationHasSum {a : ℕ → Ω} {s : Ω} (N : ℕ) (ha : ∀ i, N ≤ i → a i = 0) (h : ValuationHasSum w a s) :
    s = ∑ i ∈ Finset.range N, a i := by
  by_contra hne
  have hpos : 0 < w (s - ∑ i ∈ Finset.range N, a i) := by
    rw [pos_iff_ne_zero, Ne, Valuation.zero_iff]; exact sub_ne_zero.2 hne
  obtain ⟨N₀, hN₀⟩ := h _ hpos
  have hM := hN₀ (max N₀ N) (le_max_left _ _)
  have e : ∑ i ∈ Finset.range (max N₀ N), a i = ∑ i ∈ Finset.range N, a i := by
    refine (Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun i _ hi => ha i ?_).symm
    simpa using hi
  rw [e] at hM
  exact lt_irrefl _ hM

theorem mem_adicCompletion_of_mem (R : Subring Ω) {g : Ω} (hg : g ∈ R) : g ∈ adicCompletion w R :=
  ⟨fun _ => ⟨g, hg⟩, fun N => by simp, fun ε hε => ⟨0, fun N _ => by simpa using hε⟩⟩

theorem substitution_exchangeCoord_eq (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ)
    (hHa : IsHasseDerivationAlong p w rc.Sp (rc.wc : Ω) rc.wlog rc.DDw)
    (hS : ∀ g : rc.Sp.ambientSubring, ValuationHasSum w (fun i => rc.DDw i g * rc.δ₀ ^ i) (rc.sig g)) :
    rc.sig rc.wc = (rc.wc : Ω) + (if rc.wlog then (rc.wc : Ω) else 1) * rc.δ₀ := by
  have h := eq_sum_range_of_valuationHasSum 2 (fun i hi => by rw [hHa.2.2.2.2.2.2 i hi, zero_mul]) (hS rc.wc)
  rw [h, Finset.sum_range_succ, Finset.sum_range_one, hHa.1 _ (mem_adicCompletion_of_mem _ rc.wc.2), hHa.2.2.2.2.2.1]
  ring

theorem valuation_nextCoord_lt_one (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (j : ℕ) (a : Ω) (rc : StepRecord p w σ.toUniformizationState)
    (hC : ExchangeStepData p w σ j a rc) : w (nextCoord σ.toUniformizationState rc) < 1 := by
  have hδ := valuation_exchangeIncrement_lt_one σ j a rc hC
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hHa, hL⟩ := hC
  obtain ⟨-, -, -, hS, -⟩ := hL
  have hsw := substitution_exchangeCoord_eq σ.toUniformizationState rc hHa hS
  have h1 : w (1 + rc.δ₀) = 1 := by
    rw [add_comm, Valuation.map_add_eq_of_lt_right w (by rw [map_one]; exact hδ), map_one]
  have h10 : (1 + rc.δ₀) ≠ 0 := by intro h; rw [h, map_zero] at h1; exact zero_ne_one h1
  unfold nextCoord
  cases hl : rc.wlog
  · simp only [hl, Bool.false_eq_true, if_false] at hsw ⊢
    rw [hsw, show (rc.wc : Ω) - ((rc.wc : Ω) + 1 * rc.δ₀) = -rc.δ₀ by ring, Valuation.map_neg]
    exact hδ
  · simp only [hl, if_true] at hsw ⊢
    have hw0 : (rc.wc : Ω) ≠ 0 := by
      rcases hHa.2.2.2.1 with ⟨_, i, hi⟩ | ⟨hf, _⟩
      · rw [hi]; exact fun h => rc.Sp.chart.2.1.1 i (Subtype.ext h)
      · rw [hl] at hf; exact absurd hf (by decide)
    rw [hsw, show (rc.wc : Ω) + (rc.wc : Ω) * rc.δ₀ = (rc.wc : Ω) * (1 + rc.δ₀) by ring,
      div_mul_cancel_left₀ hw0, show (1 + rc.δ₀)⁻¹ - 1 = -rc.δ₀ / (1 + rc.δ₀) by field_simp; ring,
      map_div₀, Valuation.map_neg, h1, div_one]
    exact hδ

theorem chartParametersNeZero : ChartParametersNeZero.{u} p := by
  intro Ω _ _ w κ l S i h
  obtain ⟨hreg, -, -, -, -, hspan, hdim⟩ := S.regm
  have h0 := Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.RegularPointGood.ne_zero_of_span_eq_maximalIdeal_of_ringKrullDim_eq S.S (Fin.append S.x S.y) hspan hdim (Fin.natAdd _ i)
  apply h0
  rw [Fin.append_right]
  exact Subtype.ext (Subtype.ext h)

theorem existsChart_of_chartParametersNeZero (hN : ExistsChartOverAlgebraWithMonomials.{u} p) (hY : ChartParametersNeZero.{u} p) : ExistsChart.{u} p := by
  intro Ω _ _ _ w hc κ₀ K₀ n r₀ d₀ ψ hψ hEL hK σ j a rc hH hFC
  classical
  obtain ⟨-, -, hC, hX'⟩ := hH
  have hδ := valuation_exchangeIncrement_lt_one σ j a rc hC.1.1
  have hE := hX'.2
  have hdd := hX'.1
  obtain ⟨f1, f2, f3, -, -, -, -, -, -, -, -, -, finj⟩ := hFC
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, hb0, hwb, _, _, hL⟩, -, -, -⟩ := hC.1
  obtain ⟨ha', hh, hh0, -⟩ := hL
  have hT1 : w (shiftedCoord σ.toUniformizationState rc) ≤ 1 := by
    unfold shiftedCoord; rw [map_div₀, ← hwb, div_self ((Valuation.ne_zero_iff w).2 hb0)]
  have hhm : rc.h ∈ rc.Sp.ambientSubring := hh ▸ hdd 1 _ ha'
  have htv := isTriviallyValued_groundImage σ.toUniformizationState rc hE hδ
  have hff := isFFinite_groundImage σ.toUniformizationState rc
  have htr : Algebra.trdeg (groundImage σ.toUniformizationState rc) (imageAdjoinField σ.toUniformizationState rc) = (n : Cardinal) := by
    rw [Nat.cast_succ] at f3; exact Cardinal.add_one_inj.1 f3
  have hEliminationRestricted := hEL (groundImage σ.toUniformizationState rc) hff (imageAdjoinField σ.toUniformizationState rc) (Desingularization.restrict w (imageAdjoinField σ.toUniformizationState rc)) f1 f2 htr
  obtain ⟨s, hs⟩ := rc.Sp.fg
  have sig_ne : ∀ z : rc.Sp.ambientSubring, (z : Ω) ≠ 0 → rc.sig z ≠ 0 := fun z hz h =>
    hz (congrArg Subtype.val (finj (h.trans (map_zero rc.sig).symm)))
  have rng : ∀ g : rc.Sp.ambientSubring, rc.sig g ∈ imageAdjoinField σ.toUniformizationState rc := fun g =>
    IntermediateField.subset_adjoin _ _ (Or.inl ⟨g, rfl⟩)
  have hT1l : shiftedCoord σ.toUniformizationState rc ∈ imageAdjoinField σ.toUniformizationState rc := IntermediateField.subset_adjoin _ _ (Or.inr rfl)
  have hT1g : shiftedCoord σ.toUniformizationState rc ∈ (twistedGenerators σ.toUniformizationState rc s : Set Ω) := by
    rw [Finset.mem_coe, twistedGenerators]; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  let SV : Subalgebra (groundImage σ.toUniformizationState rc) Ω := (imageAdjoinField σ.toUniformizationState rc).toSubalgebra ⊓ valuationSubalgebra (groundImage σ.toUniformizationState rc) htv
  have hgl : (twistedGenerators σ.toUniformizationState rc s : Set Ω) ⊆ (SV : Set Ω) := by
    intro x hx
    rw [Finset.mem_coe, twistedGenerators, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hx
    rcases hx with ⟨y, -, rfl⟩ | rfl
    · by_cases h : ((y : Ω)) ∈ rc.Sp.ambientSubring
      · rw [dif_pos h]
        exact ⟨rng _, valuation_substitution_le_one σ.toUniformizationState rc hE hδ _⟩
      · rw [dif_neg h]; exact SV.zero_mem
    · exact ⟨hT1l, hT1⟩
  have hAl : ∀ x ∈ twistedGeneratedAlgebra σ.toUniformizationState rc s, x ∈ imageAdjoinField σ.toUniformizationState rc ∧ w x ≤ 1 := fun x hx => by
    have h : x ∈ SV := (Algebra.adjoin_le (S := SV) hgl) hx
    exact Algebra.mem_inf.1 h
  have hAF : ∀ g : rc.Sp.ambientSubring, rc.sig g ∈ IntermediateField.adjoin (groundImage σ.toUniformizationState rc) (twistedGenerators σ.toUniformizationState rc s : Set Ω) := by
    intro g
    obtain ⟨X, Z, hX, hZ, hZ1, he⟩ := exists_substitution_eq_div σ.toUniformizationState rc hE hδ g
    have hle := IntermediateField.algebra_adjoin_le_adjoin (groundImage σ.toUniformizationState rc) (twistedGenerators σ.toUniformizationState rc s : Set Ω)
    rw [he]
    exact div_mem (hle (substitution_mem_twistedGeneratedAlgebra σ.toUniformizationState rc s hs X hX)) (hle (substitution_mem_twistedGeneratedAlgebra σ.toUniformizationState rc s hs Z hZ))
  have hFrac : ∀ f ∈ imageAdjoinField σ.toUniformizationState rc, ∃ a ∈ twistedGeneratedAlgebra σ.toUniformizationState rc s, ∃ b ∈ twistedGeneratedAlgebra σ.toUniformizationState rc s, f = a / b := by
    intro f hf
    have hle : imageAdjoinField σ.toUniformizationState rc ≤ IntermediateField.adjoin (groundImage σ.toUniformizationState rc) (twistedGenerators σ.toUniformizationState rc s : Set Ω) := by
      refine IntermediateField.adjoin_le_iff.2 (Set.union_subset ?_ ?_)
      · rintro _ ⟨g, rfl⟩; exact hAF g
      · rintro _ rfl; exact IntermediateField.subset_adjoin _ _ hT1g
    exact IntermediateField.mem_adjoin_iff_div.1 (hle hf)
  let Ψ : Finset Ω := (Finset.univ.image fun i => rc.sig ⟨rc.Sp.boundary p w i, coe_localization_mem_ambientSubring rc.Sp (rc.Sp.x i)⟩) ∪
      (Finset.univ.image fun i => rc.sig ⟨((rc.Sp.y i : rc.Sp.S) : Ω), coe_localization_mem_ambientSubring rc.Sp (rc.Sp.y i)⟩) ∪
      {rc.sig ⟨rc.h, hhm⟩}
  have hΨ : ∀ g ∈ Ψ, g ∈ imageAdjoinField σ.toUniformizationState rc ∧ g ≠ 0 := by
    intro g hg
    simp only [Ψ, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton] at hg
    rcases hg with (⟨i, rfl⟩ | ⟨i, rfl⟩) | rfl
    · refine ⟨rng _, sig_ne _ ?_⟩
      have hx := rc.Sp.chart.2.1.1 i
      exact fun h => hx (Subtype.ext h)
    · exact ⟨rng _, sig_ne _ (hY Ω w σ.κ σ.l rc.Sp i)⟩
    · exact ⟨rng _, sig_ne _ hh0⟩
  obtain ⟨C, hDen, hAC, hMono⟩ := hN Ω w (groundImage σ.toUniformizationState rc) (imageAdjoinField σ.toUniformizationState rc) hff f1 f2 hEliminationRestricted
    (twistedGeneratedAlgebra σ.toUniformizationState rc s) Ψ ⟨twistedGenerators σ.toUniformizationState rc s, rfl⟩ hAl hFrac hΨ
  refine ⟨C, ?_, hAC _ (Algebra.subset_adjoin hT1g),
    baseLeMonomialFractionRing_of_subset_closure C (twistedGeneratedAlgebra_subset_closure σ.toUniformizationState rc s hs) hDen, ?_, ⟨rc.h, hhm⟩, rfl, hMono _ (by simp [Ψ])⟩
  · rintro _ ⟨g, rfl⟩
    obtain ⟨X, Z, hX, hZ, hZ1, he⟩ := exists_substitution_eq_div σ.toUniformizationState rc hE hδ g
    have h1 := hAC _ (substitution_mem_twistedGeneratedAlgebra σ.toUniformizationState rc s hs X hX)
    have h2 := hAC _ (substitution_mem_twistedGeneratedAlgebra σ.toUniformizationState rc s hs Z hZ)
    show rc.sig g ∈ C.ambientSubring
    rw [he, div_eq_mul_inv]
    exact mul_mem h1 (inv_mem_ambientSubring C h2 hZ1)
  · rintro g (⟨i, hi⟩ | ⟨i, hi⟩)
    · have : g = ⟨rc.Sp.boundary p w i, coe_localization_mem_ambientSubring rc.Sp (rc.Sp.x i)⟩ := Subtype.ext hi
      subst this
      exact hMono _ (by simp [Ψ])
    · have : g = ⟨((rc.Sp.y i : rc.Sp.S) : Ω), coe_localization_mem_ambientSubring rc.Sp (rc.Sp.y i)⟩ := Subtype.ext hi
      subst this
      exact hMono _ (by simp [Ψ])

theorem twistedCaseSuccessorOfList_of_existsChart (hF : HasNextFieldInvariantsOfStepHypotheses.{u} p) (hCh : ExistsChart.{u} p) (hX : ExpansionInNextCoord.{u} p) :
    TwistedCaseSuccessorOfList.{u} p := by
  intro Ω _ _ _ w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hK σ j a rc hP hn hC hX'
  have hH : StepHypotheses σ j a rc := ⟨hP, hn, hC, hX'⟩
  have hFC := hF Ω w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hK σ j a rc hH
  obtain ⟨ch, hch⟩ := hCh Ω w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hK σ j a rc hH hFC
  obtain ⟨hM1, Ψ', hΨ', hψ', hpot⟩ := hX Ω w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hK σ j a rc hH hFC ch hch
  have hδ := valuation_exchangeIncrement_lt_one σ j a rc hC.1.1
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f10, f11, f12, f13, -⟩ := hFC
  let s0 : UniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ :=
    { κ := groundImage σ.toUniformizationState rc, ι := groundEquiv σ.toUniformizationState rc, ρ := max (w rc.δ₀) σ.ρ, hρ := max_lt hδ σ.hρ,
      hι := valuation_groundEquiv_sub_le σ.toUniformizationState rc hX'.2, triv := isTriviallyValued_groundImage _ _ hX'.2 hδ, ffin := isFFinite_groundImage _ _,
      l := imageAdjoinField σ.toUniformizationState rc, vff := f1, thick := f2, trdeg := f3, inF := f4, rr := f5, dd := f6,
      U := nextCoord σ.toUniformizationState rc, Uin := f7, dense := f8, hU := valuation_nextCoord_lt_one σ j a rc hC.1.1, ch := ch, Ψ := Ψ', hΨ := hΨ', hψ := hψ' }
  refine ⟨{ toUniformizationState := s0, thickU := f10, rrU := f11, ddU := f12, Utr := f13 }, ?_, hpot⟩
  obtain ⟨⟨⟨k, _, _, hRef, hal, hj1, hd, hcl, hbl, hb0, hwb, hdb, hHa, hL⟩, hc1, hc2, hc3⟩, hLc, hLb, -⟩ := hC
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := hL
  refine ⟨k, hc1, hM1, hRef, hal, hj1, hd, hcl, hbl, hb0, hwb, hdb, ⟨hc2, hLc⟩, ⟨hc3, hLb⟩, hHa,
    l1, l2, l3, l4, l5, l6, l7, mem_groundImage_iff σ.toUniformizationState rc, rfl, fun h => ?_, fun h => ?_, hch.1, hch.2.1, hch.2.2.1,
    hch.2.2.2.1, hch.2.2.2.2⟩
  · show nextCoord σ.toUniformizationState rc = _
    simp [nextCoord, h]
  · show nextCoord σ.toUniformizationState rc = _
    simp [nextCoord, h]

theorem twistedCaseSuccessorOfList_of_existsChartOverAlgebra (hF : HasNextFieldInvariantsOfStepHypotheses.{u} p) (hN : ExistsChartOverAlgebraWithMonomials.{u} p) (hX : ExpansionInNextCoord.{u} p) : TwistedCaseSuccessorOfList.{u} p :=
  twistedCaseSuccessorOfList_of_existsChart hF (existsChart_of_chartParametersNeZero hN chartParametersNeZero) hX

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeNextChart
