import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.ChainToZeroPotential
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.MonomialFractionClosure
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.AdicCompletionClosure
open scoped NNReal IntermediateField
open Polynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace HasseDerivationMonomialClosure.BoundaryCoordinates
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ClosedBallIdeal

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (R : Subring Ω) (hw : ∀ y : R, w (y : Ω) ≤ 1)
  {r : ℕ} (x : Fin r → Ω) (hx0 : ∀ i, x i ≠ 0)

theorem isMonomialInCompletion_inv {m : Ω} (hm : IsMonomialInCompletion w R x m) : IsMonomialInCompletion w R x m⁻¹ := by
  obtain ⟨e, he, he0, hei, a, rfl⟩ := hm
  refine ⟨e⁻¹, hei, inv_ne_zero he0, by simpa using he, -a, ?_⟩
  rw [mul_inv, ← Finset.prod_inv_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.neg_apply, zpow_neg]

include hw hx0 in
theorem isMonomialInCompletion_pow {m : Ω} (hm : IsMonomialInCompletion w R x m) (k : ℕ) : IsMonomialInCompletion w R x (m ^ k) := by
  induction k with
  | zero => simpa using isMonomialInCompletion_one w R x
  | succ k ih => rw [pow_succ]; exact isMonomialInCompletion_mul w R hw x hx0 ih hm

include hw hx0 in
theorem isMonomialInCompletion_zpow {m : Ω} (hm : IsMonomialInCompletion w R x m) (z : ℤ) : IsMonomialInCompletion w R x (m ^ z) := by
  cases z with
  | ofNat k => rw [Int.ofNat_eq_coe, zpow_natCast]; exact isMonomialInCompletion_pow w R hw x hx0 hm k
  | negSucc k => rw [zpow_negSucc]; exact isMonomialInCompletion_inv w R x (isMonomialInCompletion_pow w R hw x hx0 hm _)

include hw hx0 in
theorem isMonomialInCompletion_prod_zpow {k : ℕ} (y : Fin k → Ω) (hy : ∀ i, IsMonomialInCompletion w R x (y i)) (a : Fin k → ℤ) :
    IsMonomialInCompletion w R x (∏ i, y i ^ a i) :=
  Finset.prod_induction _ (IsMonomialInCompletion w R x) (fun _ _ ha hb => isMonomialInCompletion_mul w R hw x hx0 ha hb) (isMonomialInCompletion_one w R x)
    (fun i _ => isMonomialInCompletion_zpow w R hw x hx0 (hy i) (a i))

include hw hx0 in
theorem isMonomialInCompletion_prod_pow {k : ℕ} (y : Fin k → Ω) (hy : ∀ i, IsMonomialInCompletion w R x (y i)) (a : Fin k → ℕ) :
    IsMonomialInCompletion w R x (∏ i, y i ^ a i) :=
  Finset.prod_induction _ (IsMonomialInCompletion w R x) (fun _ _ ha hb => isMonomialInCompletion_mul w R hw x hx0 ha hb) (isMonomialInCompletion_one w R x)
    (fun i _ => isMonomialInCompletion_pow w R hw x hx0 (hy i) (a i))

include hw hx0 in
theorem isMonomialInCompletion_of_adicCompletion_subset (R₀ : Subring Ω) {r₀ : ℕ} (x₀ : Fin r₀ → Ω) (hRR : adicCompletion w R₀ ⊆ adicCompletion w R)
    (hx : ∀ i, IsMonomialInCompletion w R x (x₀ i)) {f : Ω} (hf : IsMonomialInCompletion w R₀ x₀ f) : IsMonomialInCompletion w R x f := by
  obtain ⟨e, he, he0, hei, a, rfl⟩ := hf
  exact isMonomialInCompletion_unit_mul w R hw x (isMonomialInCompletion_prod_zpow w R hw x hx0 x₀ hx a) (hRR he) he0 (hRR hei)

end

theorem exists_mul_pow_mem_of_mem_closure_union_div {Ω : Type u} [Field Ω] (T : Subring Ω) {b : Ω} (hb : b ∈ T) (hb0 : b ≠ 0) {s : Set Ω}
    (hs : s ⊆ T) {g : Ω} (hg : g ∈ Subring.closure ((T : Set Ω) ∪ (fun a => a / b) '' s)) :
    ∃ k : ℕ, g * b ^ k ∈ T := by
  induction hg using Subring.closure_induction with
  | mem z hz =>
    rcases hz with hz | ⟨a, ha, rfl⟩
    · exact ⟨0, by simpa using hz⟩
    · exact ⟨1, by rw [pow_one, div_mul_cancel₀ _ hb0]; exact hs ha⟩
  | zero => exact ⟨0, by simp⟩
  | one => exact ⟨0, by simp⟩
  | add z y _ _ hz hy =>
    obtain ⟨k1, h1⟩ := hz
    obtain ⟨k2, h2⟩ := hy
    refine ⟨k1 + k2, ?_⟩
    have : (z + y) * b ^ (k1 + k2) = z * b ^ k1 * b ^ k2 + y * b ^ k2 * b ^ k1 := by ring
    rw [this]
    exact T.add_mem (T.mul_mem h1 (T.pow_mem hb _)) (T.mul_mem h2 (T.pow_mem hb _))
  | neg z _ hz =>
    obtain ⟨k, h⟩ := hz
    exact ⟨k, by rw [neg_mul]; exact T.neg_mem h⟩
  | mul z y _ _ hz hy =>
    obtain ⟨k1, h1⟩ := hz
    obtain ⟨k2, h2⟩ := hy
    refine ⟨k1 + k2, ?_⟩
    have : (z * y) * b ^ (k1 + k2) = (z * b ^ k1) * (y * b ^ k2) := by ring
    rw [this]; exact T.mul_mem h1 h2

theorem exists_mul_pow_mem_of_mem_sup_adjoin_div {Ω : Type u} [Field Ω] {κ : Subfield Ω} {l : IntermediateField κ Ω} (A : Subalgebra κ l)
    {b : l} (hb0 : b ≠ 0) (s : Finset l) (hs : ∀ a ∈ s, a ∈ A) {g : l}
    (hg : g ∈ A ⊔ Algebra.adjoin κ ((fun a => a / b) '' (s : Set l))) (hb : b ∈ A) : ∃ k : ℕ, g * b ^ k ∈ A := by
  let P : Subalgebra κ l :=
    { carrier := {g | ∃ k : ℕ, g * b ^ k ∈ A}
      mul_mem' := by
        rintro z y ⟨k1, h1⟩ ⟨k2, h2⟩
        refine ⟨k1 + k2, ?_⟩
        have : (z * y) * b ^ (k1 + k2) = (z * b ^ k1) * (y * b ^ k2) := by ring
        rw [this]; exact A.mul_mem h1 h2
      one_mem' := ⟨0, by simpa using A.one_mem⟩
      add_mem' := by
        rintro z y ⟨k1, h1⟩ ⟨k2, h2⟩
        refine ⟨k1 + k2, ?_⟩
        have : (z + y) * b ^ (k1 + k2) = z * b ^ k1 * b ^ k2 + y * b ^ k2 * b ^ k1 := by ring
        rw [this]
        exact A.add_mem (A.mul_mem h1 (A.pow_mem hb _)) (A.mul_mem h2 (A.pow_mem hb _))
      zero_mem' := ⟨0, by simpa using A.zero_mem⟩
      algebraMap_mem' := fun c => ⟨0, by simpa using A.algebraMap_mem c⟩ }
  have hAP : A ≤ P := fun z hz => ⟨0, by simpa using hz⟩
  have hadj : Algebra.adjoin κ ((fun a => a / b) '' (s : Set l)) ≤ P := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨1, by rw [pow_one, div_mul_cancel₀ _ hb0]; exact hs a ha⟩
  exact (sup_le hAP hadj) hg

theorem mem_of_mem_localization_of_div_mem {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (R : Subring Ω) {r : ℕ} (x : Fin r → Ω)
    {κ : Subfield Ω} {l : IntermediateField κ Ω} (S B : Subalgebra κ l)
    (hloc : ∀ f : l, f ∈ S ↔ ∃ g ∈ B, ∃ h ∈ B, Desingularization.restrict w l h = 1 ∧ f = g / h) (Dset : Set Ω)
    (hS : ∀ f : l, f ∈ S → (f : Ω) ∈ adicCompletion w R) (hB : ∀ g : l, g ∈ B → (g : Ω) ∈ Dset)
    (hQ : ∀ f g : Ω, f ∈ Dset → g ∈ Dset → IsMonomialInCompletion w R x g → f / g ∈ adicCompletion w R → f / g ∈ Dset) :
    ∀ f : l, f ∈ S → (f : Ω) ∈ Dset := by
  intro f hf
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := (hloc f).mp hf
  have h1' : w (h : Ω) = 1 := h1
  have h0 : (h : Ω) ≠ 0 := fun h0 => by rw [h0, map_zero] at h1'; exact zero_ne_one h1'
  have hhS : h ∈ S := (hloc h).mpr ⟨h, hh, 1, B.one_mem, map_one _, (div_one h).symm⟩
  have hinvS : h⁻¹ ∈ S := (hloc _).mpr ⟨1, B.one_mem, h, hh, h1, (one_div h).symm⟩
  have hd : ((g / h : l) : Ω) = (g : Ω) / (h : Ω) := map_div₀ l.val g h
  have hi : ((h⁻¹ : l) : Ω) = (h : Ω)⁻¹ := map_inv₀ l.val h
  rw [hd]
  refine hQ _ _ (hB g hg) (hB h hh) ⟨(h : Ω), hS h hhS, h0, by rw [← hi]; exact hS _ hinvS, 0, by simp⟩ ?_
  rw [← hd]; exact hS _ hf

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem mem_centerRing_of_mem_ambientSubring {σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ} {f : Ω} (hf : f ∈ σ.ch.ambientSubring) : f ∈ σ.centerSubring :=
  Subring.subset_closure ⟨f, (le_sup_left : σ.ch.S.map σ.l.val ≤ σ.ch.S.map σ.l.val ⊔ Algebra.adjoin σ.κ {σ.U}) hf,
    1, Subalgebra.one_mem _, map_one w, (div_one f).symm⟩

theorem U_mem_centerRing (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) : σ.U ∈ σ.centerSubring :=
  Subring.subset_closure ⟨σ.U, (le_sup_right : Algebra.adjoin σ.κ {σ.U} ≤ σ.ch.S.map σ.l.val ⊔ Algebra.adjoin σ.κ {σ.U})
    (Algebra.subset_adjoin rfl), 1, Subalgebra.one_mem _, map_one w, (div_one _).symm⟩

end HasseDerivationMonomialClosure.BoundaryCoordinates

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open scoped NNReal IntermediateField
open Polynomial

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
namespace HasseDerivationMonomialClosure.BoundaryCoordinates
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ClosedBallIdeal

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

theorem boundary_mem_ambientSubring {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l) (i) : C.boundary p w i ∈ C.ambientSubring :=
  Subalgebra.mem_map.mpr ⟨((C.x i : C.S) : l), (C.x i).2, rfl⟩

theorem boundary_ne_zero {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l) (i) : C.boundary p w i ≠ 0 := by
  intro h
  apply C.chart.2.1.1 i
  show ((C.x i : C.S) : l) = 0
  exact Subtype.ext h

theorem adicCompletion_subset_monomialFractionClosure {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l)
    {κ' : Subfield Ω} {N : ℕ} {τ : Fin N → Ω} (d : RegularLocalChartData p w κ' τ) (A : Set Ω)
    (hCD : (C.ambientSubring : Set Ω) ⊆ monomialFractionClosure w A d.R.toSubring (fun i => ((d.x i : d.R) : Ω)))
    (hdx : ∀ i, w (C.boundary p w i) < 1 → C.boundary p w i / ∏ i, ((d.x i : d.R) : Ω) ∈ adicCompletion w d.R.toSubring)
    (hdy : ∀ i, w ((C.y i : C.S) : Ω) < 1 → ((C.y i : C.S) : Ω) / ∏ i, ((d.x i : d.R) : Ω) ∈ adicCompletion w d.R.toSubring) :
    adicCompletion w C.ambientSubring ⊆ monomialFractionClosure w A d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) := by
  have : IsLocalRing d.R := d.reg.toIsLocalRing
  have hwS : ∀ z : d.R.toSubring, w (z : Ω) ≤ 1 := fun z => (d.dom ⟨z.1, z.2⟩).1
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ≥0, c = Finset.univ.sup (fun k => w ((Fin.append d.x d.y k : d.R) : Ω)) :=
    ⟨_, rfl⟩
  have hmax : ∀ z : d.R, z ∈ IsLocalRing.maximalIdeal d.R → w (z : Ω) ≤ c := by
    intro z hz
    rw [← d.rsp.1] at hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      rw [hcdef]
      exact Finset.le_sup (f := fun k => w ((Fin.append d.x d.y k : d.R) : Ω)) (Finset.mem_univ k)
    | zero => simp
    | add x y _ _ hx hy => exact (w.map_add (x : Ω) y).trans (max_le hx hy)
    | smul a x _ hx =>
      show w ((a : Ω) * x) ≤ c
      rw [map_mul]; exact (mul_le_of_le_one_left zero_le (d.dom a).1).trans hx
  have hgm : ∀ k, Fin.append d.x d.y k ∈ IsLocalRing.maximalIdeal d.R := fun k =>
    d.rsp.1 ▸ Ideal.subset_span ⟨k, rfl⟩
  have hc : c < 1 := by
    rw [hcdef, Finset.sup_lt_iff zero_lt_one]
    intro k _; exact (d.dom _).2.mp (hgm k)
  have hI : spanValuationLtOne w d.R.toSubring ≤ closedBallIdeal w d.R.toSubring hwS c := by
    rw [Ideal.span_le]
    intro z hz
    exact hmax ⟨z.1, z.2⟩ ((d.dom ⟨z.1, z.2⟩).2.mpr hz)
  have hxm : ∀ i, w ((d.x i : d.R) : Ω) ≤ c := fun i => hmax _ (by
    have := hgm (Fin.castAdd d.c i); rwa [Fin.append_left] at this)
  let μS : d.R.toSubring := ⟨∏ i, ((d.x i : d.R) : Ω), Subring.prod_mem _ (fun i _ => (d.x i).2)⟩
  have hμI : μS ∈ spanValuationLtOne w d.R.toSubring := by
    apply Ideal.subset_span
    show w (∏ i, ((d.x i : d.R) : Ω)) < 1
    rw [map_prod]
    calc ∏ i, w ((d.x i : d.R) : Ω) ≤ ∏ _i : Fin d.r, c :=
          Finset.prod_le_prod₀ (fun _ _ => zero_le) (fun i _ => hxm i)
      _ = c ^ d.r := by simp
      _ < 1 := pow_lt_one₀ zero_le hc (Nat.pos_iff_ne_zero.mp d.rpos)
  have hμ0 : (∏ i, ((d.x i : d.R) : Ω)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => d.val.1 i)
  refine Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionSeries.adicCompletion_subset_monomialFractionClosure w d.R.toSubring C.ambientSubring (fun i => ((d.x i : d.R) : Ω)) hwS hc hI μS rfl hμI hμ0 hCD ?_
  intro f hf
  obtain ⟨hreg, _, _, _, hmaxC, hspan, _⟩ := C.regm
  have := hreg.toIsLocalRing
  obtain ⟨s, hs, hsf⟩ := Subalgebra.mem_map.mp f.2
  have hsf' : ((s : l) : Ω) = (f : Ω) := hsf
  let s' : C.S := ⟨s, hs⟩
  have hsw : Desingularization.restrict w l ((s' : C.S) : l) < 1 := by
    show w ((s : l) : Ω) < 1
    rw [hsf']; exact hf
  have hm : s' ∈ IsLocalRing.maximalIdeal C.S := (hmaxC s').mpr hsw
  rw [← hspan] at hm
  obtain ⟨cf, hcf⟩ := (Ideal.mem_span_range_iff_exists_fun).mp hm
  have hcoe : (f : Ω) = ∑ k, (((cf k : C.S) : l) : Ω) * ((((Fin.append C.x C.y k) : C.S) : l) : Ω) := by
    rw [← hsf']
    have : ((s' : C.S) : l) = ((∑ k, cf k * Fin.append C.x C.y k : C.S) : l) := by rw [hcf]
    have e2 : ((s : l) : Ω) = (((s' : C.S) : l) : Ω) := rfl
    rw [e2, this]
    push_cast
    rfl
  let H := completionSubring w d.R.toSubring hwS
  have hCH : ∀ g : C.S, (((g : C.S) : l) : Ω) ∈ H := fun g => (hCD (Subalgebra.mem_map.mpr ⟨g, g.2, rfl⟩)).1
  show (f : Ω) / _ ∈ H
  rw [hcoe, Finset.sum_div]
  refine H.sum_mem fun k _ => ?_
  rw [mul_div_assoc]
  refine H.mul_mem (hCH _) ?_
  have hzk : w ((((Fin.append C.x C.y k) : C.S) : l) : Ω) < 1 :=
    (hmaxC _).mp (hspan ▸ Ideal.subset_span ⟨k, rfl⟩)
  revert hzk
  refine Fin.addCases (motive := fun k => w ((((Fin.append C.x C.y k) : C.S) : l) : Ω) < 1 →
    ((((Fin.append C.x C.y k) : C.S) : l) : Ω) / (∏ i, ((d.x i : d.R) : Ω)) ∈ H) (fun i h => ?_) (fun i h => ?_) k
  · rw [Fin.append_left] at h ⊢; exact hdx i h
  · rw [Fin.append_right] at h ⊢; exact hdy i h

end HasseDerivationMonomialClosure.BoundaryCoordinates
end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open scoped NNReal IntermediateField
open Polynomial

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
namespace HasseDerivationMonomialClosure.BoundaryCoordinates
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ClosedBallIdeal

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

theorem coe_units_inv_mul {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l) (e : C.Sˣ) :
    ((((e⁻¹ : C.Sˣ) : C.S) : l) : Ω) * (((e : C.S) : l) : Ω) = 1 := by
  have h : ((e⁻¹ : C.Sˣ) : C.S) * (e : C.S) = 1 := e.inv_mul
  calc ((((e⁻¹ : C.Sˣ) : C.S) : l) : Ω) * (((e : C.S) : l) : Ω)
      = (((((e⁻¹ : C.Sˣ) : C.S) * (e : C.S) : C.S) : l) : Ω) := by push_cast; rfl
    _ = 1 := by rw [h]; simp

theorem localization_coe_mem_ambientSubring {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l) (z : C.S) :
    (((z : C.S) : l) : Ω) ∈ C.ambientSubring :=
  Subalgebra.mem_map.mpr ⟨(z : l), z.2, rfl⟩

theorem isMonomialInCompletion_of_isMonomialInChart {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l) (R : Subring Ω)
    (hw : ∀ y : R, w (y : Ω) ≤ 1) {r : ℕ} (x : Fin r → Ω) (hx0 : ∀ i, x i ≠ 0)
    (hCR : ∀ f ∈ C.ambientSubring, f ∈ adicCompletion w R) (hbd : ∀ i, IsMonomialInCompletion w R x (C.boundary p w i)) {g : Ω} (hg : IsMonomialInChart p w C g) :
    IsMonomialInCompletion w R x g := by
  obtain ⟨gl, rfl, e, a, hge⟩ := hg
  have h1 : (gl : Ω) = (((e : C.S) : l) : Ω) * ∏ i, C.boundary p w i ^ a i := by rw [hge]; push_cast; rfl
  rw [h1]
  have hmul := coe_units_inv_mul C e
  have he0 : (((e : C.S) : l) : Ω) ≠ 0 := right_ne_zero_of_mul_eq_one hmul
  have heinv := eq_inv_of_mul_eq_one_left hmul
  exact isMonomialInCompletion_unit_mul w R hw x (isMonomialInCompletion_prod_zpow w R hw x hx0 _ hbd a) (hCR _ (localization_coe_mem_ambientSubring C _)) he0
    (by rw [← heinv]; exact hCR _ (localization_coe_mem_ambientSubring C _))

end HasseDerivationMonomialClosure.BoundaryCoordinates

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open scoped NNReal IntermediateField
open Polynomial

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
namespace HasseDerivationMonomialClosure.BoundaryCoordinates
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ClosedBallIdeal

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem valuationHasSum_unique {a : ℕ → Ω} {s s' : Ω} (hs : ValuationHasSum w a s) (hs' : ValuationHasSum w a s') : s = s' := by
  by_contra hne
  have hε : 0 < w (s - s') := (Valuation.pos_iff w).2 (sub_ne_zero.mpr hne)
  obtain ⟨N1, h1⟩ := hs _ hε
  obtain ⟨N2, h2⟩ := hs' _ hε
  have a1 := h1 (max N1 N2) (le_max_left _ _)
  have a2 := h2 (max N1 N2) (le_max_right _ _)
  have e : s - s' = (s - ∑ j ∈ Finset.range (max N1 N2), a j) - (s' - ∑ j ∈ Finset.range (max N1 N2), a j) := by ring
  have := w.map_sub (s - ∑ j ∈ Finset.range (max N1 N2), a j) (s' - ∑ j ∈ Finset.range (max N1 N2), a j)
  rw [← e] at this
  exact lt_irrefl _ (this.trans_lt (max_lt a1 a2))

theorem valuationHasSum_of_eventually_const {a : ℕ → Ω} {t : Ω} (N : ℕ) (h : ∀ M, N ≤ M → ∑ j ∈ Finset.range M, a j = t) : ValuationHasSum w a t := by
  intro ε hε
  exact ⟨N, fun M hM => by rw [h M hM, sub_self, map_zero]; exact hε⟩

theorem valuationHasSum_sub_first_le {a : ℕ → Ω} {s : Ω} (hs : ValuationHasSum w a s) (B : ℝ≥0) (hB : ∀ i, 1 ≤ i → w (a i) ≤ B) :
    w (s - a 0) ≤ B := by
  by_contra hlt
  push Not at hlt
  have hε : 0 < w (s - a 0) := lt_of_le_of_lt zero_le hlt
  obtain ⟨N, hN⟩ := hs _ hε
  have h1 := hN (max N 1) (le_max_left _ _)
  have hsum : ∑ j ∈ Finset.range (max N 1), a j = a 0 + ∑ j ∈ Finset.Ico 1 (max N 1), a j := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  have h2 : w (∑ j ∈ Finset.Ico 1 (max N 1), a j) ≤ B :=
    Valuation.map_sum_le w fun i hi => hB i (Finset.mem_Ico.mp hi).1
  have e : s - a 0 = (s - ∑ j ∈ Finset.range (max N 1), a j) + ∑ j ∈ Finset.Ico 1 (max N 1), a j := by
    rw [hsum]; ring
  have := w.map_add (s - ∑ j ∈ Finset.range (max N 1), a j) (∑ j ∈ Finset.Ico 1 (max N 1), a j)
  rw [← e] at this
  exact lt_irrefl _ (this.trans_lt (max_lt h1 (h2.trans_lt hlt)))

end

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

theorem mem_monomialFractionClosure_of_valuationHasSum {κ' : Subfield Ω} {N : ℕ} {τ : Fin N → Ω} (d : RegularLocalChartData p w κ' τ) (A : Subring Ω)
    (hA : (A : Set Ω) ⊆ adicCompletion w d.R.toSubring) (hcv : ThickLocalUniformization.IsCompleteValuation w) (a : ℕ → Ω)
    (ha : ∀ i, a i ∈ monomialFractionClosure w (A : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω))) (ε : Ω)
    (hεD : ε ∈ monomialFractionClosure w (A : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω)))
    (hεμ : ε / ∏ i, ((d.x i : d.R) : Ω) ∈ adicCompletion w d.R.toSubring) (s : Ω) (hs : ValuationHasSum w (fun i => a i * ε ^ i) s) :
    s ∈ monomialFractionClosure w (A : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) := by
  have : IsLocalRing d.R := d.reg.toIsLocalRing
  have hwS : ∀ z : d.R.toSubring, w (z : Ω) ≤ 1 := fun z => (d.dom ⟨z.1, z.2⟩).1
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ≥0, c = Finset.univ.sup (fun k => w ((Fin.append d.x d.y k : d.R) : Ω)) :=
    ⟨_, rfl⟩
  have hmax : ∀ z : d.R, z ∈ IsLocalRing.maximalIdeal d.R → w (z : Ω) ≤ c := by
    intro z hz
    rw [← d.rsp.1] at hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      rw [hcdef]
      exact Finset.le_sup (f := fun k => w ((Fin.append d.x d.y k : d.R) : Ω)) (Finset.mem_univ k)
    | zero => simp
    | add x y _ _ hx hy => exact (w.map_add (x : Ω) y).trans (max_le hx hy)
    | smul a x _ hx =>
      show w ((a : Ω) * x) ≤ c
      rw [map_mul]; exact (mul_le_of_le_one_left zero_le (d.dom a).1).trans hx
  have hgm : ∀ k, Fin.append d.x d.y k ∈ IsLocalRing.maximalIdeal d.R := fun k =>
    d.rsp.1 ▸ Ideal.subset_span ⟨k, rfl⟩
  have hc : c < 1 := by
    rw [hcdef, Finset.sup_lt_iff zero_lt_one]
    intro k _; exact (d.dom _).2.mp (hgm k)
  have hI : spanValuationLtOne w d.R.toSubring ≤ closedBallIdeal w d.R.toSubring hwS c := by
    rw [Ideal.span_le]
    intro z hz
    exact hmax ⟨z.1, z.2⟩ ((d.dom ⟨z.1, z.2⟩).2.mpr hz)
  let μS : d.R.toSubring := ⟨∏ i, ((d.x i : d.R) : Ω), Subring.prod_mem _ (fun i _ => (d.x i).2)⟩
  have hμI : μS ∈ spanValuationLtOne w d.R.toSubring := by
    apply Ideal.subset_span
    show w (∏ i, ((d.x i : d.R) : Ω)) < 1
    exact regularLocalChartData_valuation_prod_lt_one d
  have hμ0 : (∏ i, ((d.x i : d.R) : Ω)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => d.val.1 i)
  set μ := ∏ i, ((d.x i : d.R) : Ω) with hμdef
  have hwμ : 0 < w μ := (Valuation.pos_iff w).2 hμ0
  obtain ⟨Ds, hDs, -⟩ := existsSubringClosure p Ω w hcv κ' τ d A hA
  have hDs' : ∀ z, z ∈ Ds ↔ z ∈ monomialFractionClosure w (A : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) := by
    intro z; rw [← hDs]; rfl
  set g : ℕ → Ω := fun J => ∑ i ∈ Finset.range J, a i * ε ^ i with hg
  have haH : ∀ i, a i ∈ adicCompletion w d.R.toSubring := fun i => (ha i).1
  let H := completionSubring w d.R.toSubring hwS
  have htail : ∀ J, (s - g J) / μ ^ J ∈ adicCompletion w d.R.toSubring := by
    intro J
    refine AdicCompletionSeries.series_mem_adicCompletion w d.R.toSubring hwS hc hI μS hμI (fun k => a (J + k) * (ε / μ) ^ (J + k))
      (fun k => H.mul_mem (haH _) (H.pow_mem hεμ _)) _ ?_
    have hsum : ∀ M, ∑ k ∈ Finset.range M, (μS : Ω) ^ k * (a (J + k) * (ε / μ) ^ (J + k)) = (g (J + M) - g J) / μ ^ J := by
      intro M
      induction M with
      | zero => simp [hg]
      | succ M ih =>
        rw [Finset.sum_range_succ, ih, show J + (M + 1) = J + M + 1 from rfl]
        simp only [hg, Finset.sum_range_succ]
        show _ + μ ^ M * _ = _
        rw [div_pow, pow_add μ J M]
        field_simp
        ring
    intro ε' hε'
    have hε'' : 0 < ε' * w μ ^ J := mul_pos hε' (pow_pos hwμ J)
    obtain ⟨N₀, hN₀⟩ := hs _ hε''
    refine ⟨N₀, fun M hM => ?_⟩
    rw [hsum M]
    have e2 : (s - g J) / μ ^ J - (g (J + M) - g J) / μ ^ J = (s - g (J + M)) / μ ^ J := by ring
    rw [e2, map_div₀, map_pow, div_lt_iff₀ (pow_pos hwμ J)]
    exact hN₀ (J + M) (hM.trans (Nat.le_add_left _ _))
  have hsH : s ∈ adicCompletion w d.R.toSubring := by simpa [hg] using htail 0
  refine closureIsAdicallyClosed p Ω w hcv κ' τ d A hA s g hsH (fun J => ?_) htail
  refine (hDs' _).mp (Ds.sum_mem fun i _ => Ds.mul_mem ((hDs' _).mpr (ha i)) (Ds.pow_mem ((hDs' _).mpr hεD) i))

end HasseDerivationMonomialClosure.BoundaryCoordinates
end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open scoped NNReal IntermediateField
open Polynomial

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
namespace HasseDerivationMonomialClosure.BoundaryCoordinates
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ClosedBallIdeal

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

theorem mem_adicCompletion_of_tendsto_boundaryProd_series {κ' : Subfield Ω} {N : ℕ} {τ : Fin N → Ω} (d : RegularLocalChartData p w κ' τ) (e : ℕ → Ω)
    (he : ∀ k, e k ∈ adicCompletion w d.R.toSubring) (F : Ω)
    (hF : ∀ ε : ℝ≥0, 0 < ε → ∃ N₀, ∀ M, N₀ ≤ M → w (F - ∑ k ∈ Finset.range M, d.boundaryProd ^ k * e k) < ε) :
    F ∈ adicCompletion w d.R.toSubring := by
  have : IsLocalRing d.R := d.reg.toIsLocalRing
  have hwS : ∀ z : d.R.toSubring, w (z : Ω) ≤ 1 := fun z => (d.dom ⟨z.1, z.2⟩).1
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ≥0, c = Finset.univ.sup (fun k => w ((Fin.append d.x d.y k : d.R) : Ω)) :=
    ⟨_, rfl⟩
  have hmax : ∀ z : d.R, z ∈ IsLocalRing.maximalIdeal d.R → w (z : Ω) ≤ c := by
    intro z hz
    rw [← d.rsp.1] at hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      rw [hcdef]
      exact Finset.le_sup (f := fun k => w ((Fin.append d.x d.y k : d.R) : Ω)) (Finset.mem_univ k)
    | zero => simp
    | add x y _ _ hx hy => exact (w.map_add (x : Ω) y).trans (max_le hx hy)
    | smul a x _ hx =>
      show w ((a : Ω) * x) ≤ c
      rw [map_mul]; exact (mul_le_of_le_one_left zero_le (d.dom a).1).trans hx
  have hgm : ∀ k, Fin.append d.x d.y k ∈ IsLocalRing.maximalIdeal d.R := fun k =>
    d.rsp.1 ▸ Ideal.subset_span ⟨k, rfl⟩
  have hc : c < 1 := by
    rw [hcdef, Finset.sup_lt_iff zero_lt_one]
    intro k _; exact (d.dom _).2.mp (hgm k)
  have hI : spanValuationLtOne w d.R.toSubring ≤ closedBallIdeal w d.R.toSubring hwS c := by
    rw [Ideal.span_le]
    intro z hz
    exact hmax ⟨z.1, z.2⟩ ((d.dom ⟨z.1, z.2⟩).2.mpr hz)
  let μS : d.R.toSubring := ⟨∏ i, ((d.x i : d.R) : Ω), Subring.prod_mem _ (fun i _ => (d.x i).2)⟩
  have hμI : μS ∈ spanValuationLtOne w d.R.toSubring := by
    apply Ideal.subset_span
    show w (∏ i, ((d.x i : d.R) : Ω)) < 1
    exact regularLocalChartData_valuation_prod_lt_one d
  exact AdicCompletionSeries.series_mem_adicCompletion w d.R.toSubring hwS hc hI μS hμI e he F hF

theorem sub_partialSum_div_boundaryProd_pow_mem_adicCompletion {κ' : Subfield Ω} {N : ℕ} {τ : Fin N → Ω} (d : RegularLocalChartData p w κ' τ) (a : ℕ → Ω)
    (ha : ∀ i, a i ∈ adicCompletion w d.R.toSubring) (ε : Ω) (hεμ : ε / d.boundaryProd ∈ adicCompletion w d.R.toSubring) (s : Ω)
    (hs : ValuationHasSum w (fun i => a i * ε ^ i) s) (J : ℕ) :
    (s - ∑ i ∈ Finset.range J, a i * ε ^ i) / d.boundaryProd ^ J ∈ adicCompletion w d.R.toSubring := by
  have hμ0 : d.boundaryProd ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => regularLocalChartData_boundaryCoord_ne_zero d i
  have hwμ : 0 < w d.boundaryProd := (Valuation.pos_iff w).2 hμ0
  let H := completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d)
  set g : ℕ → Ω := fun J => ∑ i ∈ Finset.range J, a i * ε ^ i with hg
  refine mem_adicCompletion_of_tendsto_boundaryProd_series d (fun k => a (J + k) * (ε / d.boundaryProd) ^ (J + k))
    (fun k => H.mul_mem (ha _) (H.pow_mem hεμ _)) _ ?_
  have hsum : ∀ M, ∑ k ∈ Finset.range M, d.boundaryProd ^ k * (a (J + k) * (ε / d.boundaryProd) ^ (J + k)) = (g (J + M) - g J) / d.boundaryProd ^ J := by
    intro M
    induction M with
    | zero => simp [hg]
    | succ M ih =>
      rw [Finset.sum_range_succ, ih, show J + (M + 1) = J + M + 1 from rfl]
      simp only [hg, Finset.sum_range_succ]
      rw [div_pow, pow_add d.boundaryProd J M]
      field_simp
      ring
  intro ε' hε'
  obtain ⟨N₀, hN₀⟩ := hs _ (mul_pos hε' (pow_pos hwμ J))
  refine ⟨N₀, fun M hM => ?_⟩
  rw [hsum M]
  have e2 : (s - g J) / d.boundaryProd ^ J - (g (J + M) - g J) / d.boundaryProd ^ J = (s - g (J + M)) / d.boundaryProd ^ J := by ring
  rw [e2, map_div₀, map_pow, div_lt_iff₀ (pow_pos hwμ J)]
  exact hN₀ (J + M) (hM.trans (Nat.le_add_left _ _))

theorem geomSum₂_div_mem_of_two_le (H : Subring Ω) {X Y μ : Ω} (hX : X ∈ H) (hY : Y ∈ H) (hXμ : X / μ ∈ H) (hYμ : Y / μ ∈ H)
    {i : ℕ} (hi : 2 ≤ i) : (∑ j ∈ Finset.range i, X ^ j * Y ^ (i - 1 - j)) / μ ∈ H := by
  rw [Finset.sum_div]
  refine H.sum_mem fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · obtain ⟨m, hm⟩ : ∃ m, i - 1 - 0 = m + 1 := ⟨i - 2, by omega⟩
    rw [hm, pow_zero, one_mul, pow_succ, mul_div_assoc]
    exact H.mul_mem (H.pow_mem hY _) hYμ
  · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    rw [pow_succ, mul_assoc, mul_comm X, ← mul_assoc, mul_div_assoc]
    exact H.mul_mem (H.mul_mem (H.pow_mem hX _) (H.pow_mem hY _)) hXμ

end HasseDerivationMonomialClosure.BoundaryCoordinates
end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open scoped NNReal IntermediateField
open Polynomial

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
namespace HasseDerivationMonomialClosure.BoundaryCoordinates

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

theorem boundary_ne_param  {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l) (i) (k) :
    C.boundary p w i ≠ ((C.y k : C.S) : Ω) := by
  classical
  intro h
  obtain ⟨hreg, _, _, _, _, hspan, hdim⟩ := C.regm
  have := hreg.toIsLocalRing
  set z := Fin.append C.x C.y with hz
  have hxy : C.x i = C.y k := Subtype.ext (Subtype.ext h)
  have hne : Fin.castAdd C.c i ≠ Fin.natAdd (Desingularization.rationalRank (Desingularization.restrict w l)) k := by
    intro h'
    have := congrArg Fin.val h'
    simp at this
    omega
  have hzz : z (Fin.castAdd C.c i) = z (Fin.natAdd (Desingularization.rationalRank (Desingularization.restrict w l)) k) := by
    simp [hz, Fin.append_left, Fin.append_right, hxy]
  have hcard : (Finset.univ.image z).card < Desingularization.rationalRank (Desingularization.restrict w l) + C.c := by
    have h1 : (Finset.univ.image z).card ≤ (Finset.univ : Finset (Fin (Desingularization.rationalRank (Desingularization.restrict w l) + C.c))).card :=
      Finset.card_image_le
    have h2 : (Finset.univ.image z).card ≠ (Finset.univ : Finset (Fin (Desingularization.rationalRank (Desingularization.restrict w l) + C.c))).card := by
      intro h2
      have hinj := Finset.card_image_iff.mp h2
      exact hne (hinj (Finset.mem_coe.mpr (Finset.mem_univ _)) (Finset.mem_coe.mpr (Finset.mem_univ _)) hzz)
    simp only [Finset.card_univ, Fintype.card_fin] at h1 h2
    omega
  have hsp : Ideal.span ((Finset.univ.image z : Finset C.S) : Set C.S) = IsLocalRing.maximalIdeal C.S := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hspan]
  have hsub : ((Finset.univ.image z : Finset C.S) : Set C.S) ⊆ IsLocalRing.maximalIdeal C.S := by
    rw [← hsp]; exact Ideal.subset_span
  have h1 := ringKrullDim_le_ringKrullDim_quotient_add_card (Finset.univ.image z)
    (by simpa only [IsLocalRing.ringJacobson_eq_maximalIdeal] using hsub)
  rw [hsp, hdim] at h1
  have h0 : ringKrullDim (C.S ⧸ IsLocalRing.maximalIdeal C.S) = 0 :=
    ringKrullDim_eq_zero_of_isField ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp inferInstance)
  rw [h0, zero_add] at h1
  have h2 : Desingularization.rationalRank (Desingularization.restrict w l) + C.c ≤ (Finset.univ.image z).card := by exact_mod_cast h1
  omega

theorem boundary_ne_residueCoord {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l) (i : Fin (Desingularization.rationalRank (Desingularization.restrict w l))) (j : Fin C.s) :
    C.boundary p w i ≠ (((C.W j : C.S) : l) : Ω) := by
  classical
  intro h
  have hxW : C.x i = C.W j := Subtype.ext (Subtype.ext h)
  obtain ⟨hreg, _, _, _, hmax, hspan, _⟩ := C.regm
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hxm : C.x i ∈ IsLocalRing.maximalIdeal C.S := by
    rw [← hspan]
    exact Ideal.subset_span ⟨Fin.castAdd C.c i, by simp [Fin.append_left]⟩
  have hlt : Desingularization.restrict w l ((C.x i : C.S) : l) < 1 := (hmax _).mp hxm
  let I0 : Fin C.s → Fin p := fun k => if k = j then ⟨1, hp1⟩ else ⟨0, by omega⟩
  let a : (Fin C.s → Fin p) → C.S := fun I => if I = I0 then 1 else 0
  have hres := C.resInd a ⟨I0, by simp [a]⟩
  have hsum : (∑ I, (∏ k, ((C.W k : C.S) : l) ^ (I k : ℕ)) * ((a I : C.S) : l) ^ p) = ((C.W j : C.S) : l) := by
    rw [Finset.sum_eq_single I0]
    · simp only [a, if_pos rfl]
      rw [Finset.prod_eq_single j]
      · simp [I0]
      · intro k _ hk; simp [I0, hk]
      · simp
    · intro I _ hI; simp [a, hI, (Fact.out : p.Prime).ne_zero]
    · simp
  rw [hsum, ← hxW] at hres
  exact absurd hres (ne_of_lt hlt)

end HasseDerivationMonomialClosure.BoundaryCoordinates
end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open scoped NNReal IntermediateField
open Polynomial

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
namespace HasseDerivationMonomialClosure.BoundaryCoordinates
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ClosedBallIdeal

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

theorem prod_zpow_eq_div_prod_pow_toNat {r : ℕ} (x : Fin r → Ω) (hx : ∀ i, x i ≠ 0) (a : Fin r → ℤ) :
    ∏ i, x i ^ a i = (∏ i, x i ^ (a i).toNat) / ∏ i, x i ^ (-a i).toNat := by
  rw [eq_div_iff (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hx i)), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hx i)]
  congr 1; omega

theorem zpow_eq_pow_toNat_div_pow_neg_toNat {x : Ω} (hx : x ≠ 0) (b : ℤ) : x ^ b = x ^ b.toNat / x ^ (-b).toNat := by
  rw [eq_div_iff (pow_ne_zero _ hx), ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hx]
  congr 1; omega

theorem mem_of_isDenRefinement {κ : Subfield Ω} {l : IntermediateField κ Ω} (C C' : CoordinateChart p w κ l)
    (href : C.IsDenRefinement p w C') (R : Subring Ω) {r : ℕ} (x : Fin r → Ω) (hw : ∀ y : R, w (y : Ω) ≤ 1)
    (hx0 : ∀ i, x i ≠ 0) (Ds : Subring Ω)
    (hQs : ∀ f g : Ω, f ∈ (Ds : Set Ω) → g ∈ (Ds : Set Ω) → IsMonomialInCompletion w R x g → f / g ∈ adicCompletion w R →
      f / g ∈ (Ds : Set Ω))
    (hCD : ∀ f ∈ C.ambientSubring, f ∈ Ds) (hC'H : ∀ f ∈ C'.ambientSubring, f ∈ adicCompletion w R)
    (hmono : ∀ g, IsMonomialInChart p w C' g → IsMonomialInCompletion w R x g) : ∀ f ∈ C'.ambientSubring, f ∈ Ds := by
  obtain ⟨-, ⟨s, b, hsA, hbA, hbm', hBle, hloc⟩, -⟩ := href
  have hSph : ∀ g : l, g ∈ C'.S → (g : Ω) ∈ adicCompletion w R :=
    fun g hg => hC'H _ (Subalgebra.mem_map.mpr ⟨g, hg, rfl⟩)
  have hbM : IsMonomialInCompletion w R x (b : Ω) := hmono _ ⟨b, rfl, hbm'⟩
  have hb0' : b ≠ 0 := fun h0 => ne_zero_of_isMonomialInCompletion w _ _ hx0 hbM (by rw [h0]; rfl)
  have hBD : ∀ z : l, z ∈ C.B → (z : Ω) ∈ Ds := by
    intro z hz
    have hzS : z ∈ C.S := (C.loc z).mpr ⟨z, hz, 1, C.B.one_mem, map_one _, (div_one z).symm⟩
    exact hCD _ (Subalgebra.mem_map.mpr ⟨z, hzS, rfl⟩)
  have hBn : ∀ g : l, g ∈ C.B ⊔ Algebra.adjoin κ ((fun a => a / b) '' (s : Set l)) → (g : Ω) ∈ Ds := by
    intro g hg
    obtain ⟨k, hk⟩ := exists_mul_pow_mem_of_mem_sup_adjoin_div C.B hb0' s hsA hg hbA
    have hgS : g ∈ C'.S := (hloc g).mpr ⟨g, hg, 1, Subalgebra.one_mem _, map_one _, (div_one g).symm⟩
    have he : (g : Ω) = ((g * b ^ k : l) : Ω) / (b : Ω) ^ k := by
      show (g : Ω) = l.val (g * b ^ k) / l.val b ^ k
      rw [map_mul, map_pow]
      show (g : Ω) = (g : Ω) * (b : Ω) ^ k / (b : Ω) ^ k
      rw [mul_div_assoc, div_self (pow_ne_zero _ (fun h => hb0' (Subtype.ext h))), mul_one]
    rw [he]
    refine hQs _ _ (hBD _ hk) ?_ (isMonomialInCompletion_pow w _ hw _ hx0 hbM k) ?_
    · have := hBD _ (C.B.pow_mem hbA k)
      have e2 : ((b ^ k : l) : Ω) = (b : Ω) ^ k := map_pow l.val b k
      rw [e2] at this; exact this
    · rw [← he]; exact hSph _ hgS
  intro f hf
  obtain ⟨g, hg, rfl⟩ := Subalgebra.mem_map.mp hf
  exact mem_of_mem_localization_of_div_mem w R x C'.S _ hloc (Ds : Set Ω) hSph hBn hQs g hg

theorem mem_of_baseLeMonomialFractionRing {κ : Subfield Ω} {l : IntermediateField κ Ω} (C' : CoordinateChart p w κ l) (A : Set Ω)
    (R : Subring Ω) {r : ℕ} (x : Fin r → Ω) (hw : ∀ y : R, w (y : Ω) ≤ 1) (hx0 : ∀ i, x i ≠ 0) (Ds : Subring Ω)
    (hQs : ∀ f g : Ω, f ∈ (Ds : Set Ω) → g ∈ (Ds : Set Ω) → IsMonomialInCompletion w R x g → f / g ∈ adicCompletion w R →
      f / g ∈ (Ds : Set Ω))
    (hAD : A ⊆ (Ds : Set Ω)) (hDen : BaseLeMonomialFractionRing p w A C') (hC'H : ∀ f ∈ C'.ambientSubring, f ∈ adicCompletion w R)
    (hmono : ∀ g, IsMonomialInChart p w C' g → IsMonomialInCompletion w R x g) : ∀ f ∈ C'.ambientSubring, f ∈ Ds := by
  obtain ⟨s', b', hs', hb', ⟨bl, hbl, hblm⟩, hB'⟩ := hDen
  set T := Subring.closure A with hT
  have hTLeDs : T ≤ Ds := Subring.closure_le.mpr hAD
  have hS'h : ∀ g : l, g ∈ C'.S → (g : Ω) ∈ adicCompletion w R :=
    fun g hg => hC'H _ (Subalgebra.mem_map.mpr ⟨g, hg, rfl⟩)
  have hb'M : IsMonomialInCompletion w R x b' := hmono _ ⟨bl, hbl, hblm⟩
  have hb'0 : b' ≠ 0 := fun h0 => ne_zero_of_isMonomialInCompletion w _ _ hx0 hb'M h0
  have hB'D : ∀ g : l, g ∈ C'.B → (g : Ω) ∈ Ds := by
    intro g hg
    have hgS : g ∈ C'.S := (C'.loc g).mpr ⟨g, hg, 1, C'.B.one_mem, map_one _, (div_one g).symm⟩
    have hgc : (g : Ω) ∈ Subring.closure ((T : Set Ω) ∪ (fun a => a / b') '' (s' : Set Ω)) :=
      Subring.closure_mono (Set.union_subset_union_left _ Subring.subset_closure)
        (hB' (Subalgebra.mem_map.mpr ⟨g, hg, rfl⟩))
    obtain ⟨k, hk⟩ := exists_mul_pow_mem_of_mem_closure_union_div T hb' hb'0 (fun a ha => hs' a ha) hgc
    have he : (g : Ω) = ((g : Ω) * b' ^ k) / b' ^ k := by
      rw [mul_div_assoc, div_self (pow_ne_zero _ hb'0), mul_one]
    rw [he]
    refine hQs _ _ (hTLeDs hk) (hTLeDs (T.pow_mem hb' k)) (isMonomialInCompletion_pow w _ hw _ hx0 hb'M k) ?_
    rw [← he]; exact hS'h _ hgS
  intro f hf
  obtain ⟨g, hg, rfl⟩ := Subalgebra.mem_map.mp hf
  exact mem_of_mem_localization_of_div_mem w R x C'.S C'.B C'.loc (Ds : Set Ω) hS'h hB'D hQs g hg

theorem isMonomialInCompletion_of_isMonomialInChart_of_hasseDeriv {κ' : Subfield Ω} {N : ℕ} {τ : Fin N → Ω} (d : RegularLocalChartData p w κ' τ)
    {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l)
    {wc : Ω} {wlog : Bool} {DD : ℕ → Ω → Ω} (hH : IsHasseDerivationAlong p w C wc wlog DD) {δ U' : Ω} {sig : Ω → Ω}
    (hsigS : ∀ g ∈ C.ambientSubring, ValuationHasSum w (fun i => DD i g * δ ^ i) (sig g))
    (hU2 : wlog = true → U' = wc / sig wc - 1)
    (hU'H : U' ∈ adicCompletion w d.R.toSubring) (hU'1 : w U' < 1)
    (hCH : ∀ f ∈ C.ambientSubring, f ∈ adicCompletion w d.R.toSubring)
    (hsbd : ∀ i, IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) (sig (C.boundary p w i))) :
    ∀ g, IsMonomialInChart p w C g → IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) g := by
  have hw := regularLocalChartData_valuation_le_one d
  have hx0 := regularLocalChartData_boundaryCoord_ne_zero d
  let Hs := completionSubring w d.R.toSubring hw
  refine fun g hg => isMonomialInCompletion_of_isMonomialInChart C d.R.toSubring hw _ hx0 hCH (fun i => ?_) hg
  have hsM := hsbd i
  by_cases ht : C.boundary p w i = wc
  · have hwl : wlog = true := by
      rcases hH.2.2.2.1 with ⟨h, _⟩ | ⟨_, ⟨j, hj⟩ | ⟨j, hj⟩⟩
      · exact h
      · exact absurd (ht.trans hj) (boundary_ne_param C i j)
      · exact absurd (ht.trans hj) (boundary_ne_residueCoord C i j)
    have hs0 : sig (C.boundary p w i) ≠ 0 := ne_zero_of_isMonomialInCompletion w _ _ hx0 hsM
    have hU1' : w (1 + U') = 1 := Valuation.map_one_add_of_lt w hU'1
    have hu : 1 + U' ∈ adicCompletion w d.R.toSubring := Hs.add_mem Hs.one_mem hU'H
    have hui := inv_mem_adicCompletion w (regularLocalChartData_inv_mem_of_valuation_eq_one d) hu hU1'
    have hu0 : 1 + U' ≠ 0 := fun h0 => by rw [h0, map_zero] at hU1'; exact zero_ne_one hU1'
    have heq : C.boundary p w i = (1 + U') * sig (C.boundary p w i) := by
      have hU := hU2 hwl
      rw [← ht] at hU
      rw [hU, show (1 : Ω) + (C.boundary p w i / sig (C.boundary p w i) - 1) = C.boundary p w i / sig (C.boundary p w i) by ring,
        div_mul_cancel₀ _ hs0]
    rw [heq]
    exact isMonomialInCompletion_unit_mul w _ hw _ hsM hu hu0 hui
  · have hmem := boundary_mem_ambientSubring C i
    have hsig : sig (C.boundary p w i) = C.boundary p w i := by
      refine valuationHasSum_unique w (hsigS _ hmem) (valuationHasSum_of_eventually_const w 1 fun M hM => ?_)
      induction M, hM using Nat.le_induction with
      | base => simp [hH.1 _ (mem_adicCompletion_of_mem w _ hmem)]
      | succ M hM ih =>
        rw [Finset.sum_range_succ, ih, hH.2.2.2.2.1 M hM _ ht (Or.inl ⟨i, rfl⟩), zero_mul, add_zero]
    rw [← hsig]; exact hsM

theorem coord_div_boundaryProd_mem_adicCompletion {κ' : Subfield Ω} {N : ℕ} {τ : Fin N → Ω} (d : RegularLocalChartData p w κ' τ)
    {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l)
    {wc : Ω} {wlog : Bool} {DD : ℕ → Ω → Ω} (hH : IsHasseDerivationAlong p w C wc wlog DD) {δ U' : Ω} {sig : Ω → Ω}
    (hsigS : ∀ g ∈ C.ambientSubring, ValuationHasSum w (fun i => DD i g * δ ^ i) (sig g))
    (hU1 : wlog = false → U' = wc - sig wc) (hU2 : wlog = true → U' = wc / sig wc - 1)
    (hU'H : U' ∈ adicCompletion w d.R.toSubring) (hU'1 : w U' < 1) (hUμ : U' / d.boundaryProd ∈ adicCompletion w d.R.toSubring)
    {t : Ω} (htR : t ∈ C.ambientSubring)
    (htc : (∃ i, t = C.boundary p w i) ∨ (∃ i, t = ((C.y i : C.S) : Ω)) ∨ (∃ i, t = ((C.W i : C.S) : Ω)))
    (hpair : w (sig t) < 1 → sig t / d.boundaryProd ∈ adicCompletion w d.R.toSubring) (ht1 : w t < 1) :
    t / d.boundaryProd ∈ adicCompletion w d.R.toSubring := by
  have hw := regularLocalChartData_valuation_le_one d
  let Hs := completionSubring w d.R.toSubring hw
  by_cases ht : t = wc
  · rcases Bool.eq_false_or_eq_true wlog with hwl | hwl
    · have hU := hU2 hwl
      rw [← ht] at hU
      have hU1' : w (1 + U') = 1 := Valuation.map_one_add_of_lt w hU'1
      have hs0 : sig t ≠ 0 := by
        intro h0
        rw [h0, div_zero, zero_sub] at hU
        rw [hU, Valuation.map_neg, map_one] at hU'1
        exact lt_irrefl _ hU'1
      have heq : t = (1 + U') * sig t := by
        rw [hU, show (1 : Ω) + (t / sig t - 1) = t / sig t by ring, div_mul_cancel₀ _ hs0]
      have hwt : w t = w (sig t) := by
        conv_lhs => rw [heq]
        rw [map_mul, hU1', one_mul]
      have e : t / d.boundaryProd = (1 + U') * (sig t / d.boundaryProd) := by
        conv_lhs => rw [heq]
        rw [mul_div_assoc]
      rw [e]
      exact Hs.mul_mem (Hs.add_mem Hs.one_mem hU'H) (hpair (by rw [← hwt]; exact ht1))
    · have hU := hU1 hwl
      rw [← ht] at hU
      have hst : sig t = t - U' := by rw [hU]; ring
      have hs1 : w (sig t) < 1 := by
        rw [hst]; exact lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt ht1 hU'1)
      have e : t / d.boundaryProd = sig t / d.boundaryProd + U' / d.boundaryProd := by rw [hst]; ring
      rw [e]; exact Hs.add_mem (hpair hs1) hUμ
  · have hsig : sig t = t := by
      refine valuationHasSum_unique w (hsigS t htR) (valuationHasSum_of_eventually_const w 1 fun M hM => ?_)
      induction M, hM using Nat.le_induction with
      | base => simp [hH.1 _ (mem_adicCompletion_of_mem w _ htR)]
      | succ M hM ih =>
        rw [Finset.sum_range_succ, ih, hH.2.2.2.2.1 M hM t ht htc, zero_mul, add_zero]
    have := hpair (by rw [hsig]; exact ht1)
    rwa [hsig] at this

theorem map_mem_monomialFractionClosure_of_isHasseDerivationAlong {κ' : Subfield Ω} {N : ℕ} {τ : Fin N → Ω} (d : RegularLocalChartData p w κ' τ) (A₀ : Subring Ω)
    (hA : (A₀ : Set Ω) ⊆ adicCompletion w d.R.toSubring) (hc : ThickLocalUniformization.IsCompleteValuation w)
    {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l)
    {wc : Ω} {wlog : Bool} {DD : ℕ → Ω → Ω} (hH : IsHasseDerivationAlong p w C wc wlog DD)
    {a' hl δ T U' β' : Ω} {sig : Ω → Ω} {q : ℕ}
    (ha' : a' ∈ C.ambientSubring) (hhdef : hl = DD 1 a') (hlR : hl ∈ C.ambientSubring) (hh0 : hl ≠ 0) (hwcR : wc ∈ C.ambientSubring)
    (hsigS : ∀ g ∈ C.ambientSubring, ValuationHasSum w (fun i => DD i g * δ ^ i) (sig g))
    (hTS : ValuationHasSum w (fun i => DD i a' * δ ^ i) (T ^ q)) (hδh : w δ < w hl)
    (hU1 : wlog = false → U' = wc - sig wc) (hU2 : wlog = true → U' = wc / sig wc - 1)
    (hU'H : U' ∈ adicCompletion w d.R.toSubring) (hU'1 : w U' < 1)
    (hσhH : sig hl ∈ adicCompletion w d.R.toSubring)
    (hσhM : IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) (sig hl))
    (hβm : IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) β') (hβw : w β' = w U')
    (hUβ : U' / β' ∈ adicCompletion w d.R.toSubring)
    (hNPh : sig hl ≠ 0 → w β' < w (sig hl) → β' / sig hl / d.boundaryProd ∈ adicCompletion w d.R.toSubring)
    (hSpHD : adicCompletion w C.ambientSubring ⊆ monomialFractionClosure w (A₀ : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω)))
    (hTLeDs : T ∈ monomialFractionClosure w (A₀ : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω))) :
    ∀ g ∈ C.ambientSubring, sig g ∈ monomialFractionClosure w (A₀ : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) := by
  have hw := regularLocalChartData_valuation_le_one d
  have hx0 := regularLocalChartData_boundaryCoord_ne_zero d
  let Hs := completionSubring w d.R.toSubring hw
  have hSpH : ∀ f ∈ adicCompletion w C.ambientSubring, f ∈ adicCompletion w d.R.toSubring := fun f hf => (hSpHD hf).1
  have hDDH : ∀ g ∈ C.ambientSubring, ∀ i, DD i g ∈ adicCompletion w C.ambientSubring := fun g hg i => hH.2.2.1 i g (mem_adicCompletion_of_mem w _ hg)
  have hDD0 : ∀ g ∈ C.ambientSubring, DD 0 g = g := fun g hg => hH.1 g (mem_adicCompletion_of_mem w _ hg)
  have hhH : w hl ≤ 1 := valuation_le_one_of_mem_adicCompletion w _ hw (hSpH _ (mem_adicCompletion_of_mem w _ hlR))
  have hδ1 : w δ < 1 := hδh.trans_le hhH
  have hsigh : w (sig hl) = w hl := by
    have hb := valuationHasSum_sub_first_le w (hsigS hl hlR) (w δ) (fun i hi => by
      rw [map_mul, map_pow]
      calc w (DD i hl) * w δ ^ i ≤ 1 * w δ ^ 1 := by
            refine mul_le_mul' (valuation_le_one_of_mem_adicCompletion w _ hw (hSpH _ (hDDH hl hlR i))) ?_
            exact pow_le_pow_of_le_one zero_le hδ1.le hi
        _ = w δ := by simp)
    simp only [pow_zero, mul_one, hDD0 hl hlR] at hb
    exact w.map_eq_of_sub_lt (hb.trans_lt hδh)
  have hsig0 : sig hl ≠ 0 := by
    intro h0; rw [h0, map_zero] at hsigh; exact hh0 ((map_eq_zero w).mp hsigh.symm)
  have hsigwc : sig wc = wc + DD 1 wc * δ := by
    refine valuationHasSum_unique w (hsigS wc hwcR) (valuationHasSum_of_eventually_const w 2 fun M hM => ?_)
    induction M, hM using Nat.le_induction with
    | base => simp [Finset.sum_range_succ, hDD0 wc hwcR]
    | succ M hM ih => rw [Finset.sum_range_succ, ih, hH.2.2.2.2.2.2 M hM, zero_mul, add_zero]
  have h1δ : w (1 + δ) = 1 := Valuation.map_one_add_of_lt w hδ1
  have h1δ0 : 1 + δ ≠ 0 := fun h0 => by rw [h0, map_zero] at h1δ; exact zero_ne_one h1δ
  have hUδ : (wlog = false ∧ U' = -δ) ∨ (wlog = true ∧ U' = -δ / (1 + δ)) := by
    have hD1 := hH.2.2.2.2.2.1
    rcases Bool.eq_false_or_eq_true wlog with hwl | hwl
    · right; refine ⟨hwl, ?_⟩
      obtain ⟨i, hi⟩ : ∃ i, wc = C.boundary p w i := by
        rcases hH.2.2.2.1 with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · rw [hwl] at h; exact absurd h (by decide)
      have hwc0 : wc ≠ 0 := by rw [hi]; exact boundary_ne_zero C i
      rw [hU2 hwl, hsigwc, hD1, hwl]
      simp only [if_true]
      field_simp
      ring
    · left; refine ⟨hwl, ?_⟩
      rw [hU1 hwl, hsigwc, hD1, hwl]; simp
  have hwU : w U' = w δ := by
    rcases hUδ with ⟨_, h⟩ | ⟨_, h⟩
    · rw [h, Valuation.map_neg]
    · rw [h, map_div₀, Valuation.map_neg, h1δ, div_one]
  have hβ0 : β' ≠ 0 := ne_zero_of_isMonomialInCompletion w _ _ hx0 hβm
  have hβs : β' / sig hl / d.boundaryProd ∈ adicCompletion w d.R.toSubring := hNPh hsig0 (by rw [hβw, hwU, hsigh]; exact hδh)
  have hμ0 : d.boundaryProd ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => regularLocalChartData_boundaryCoord_ne_zero d i
  have hμR : d.boundaryProd ∈ d.R.toSubring := Subring.prod_mem _ fun i _ => regularLocalChartData_boundaryCoord_mem d i
  obtain ⟨Ds, hDs, -⟩ := existsSubringClosure p Ω w hc κ' τ d A₀ hA
  have hDs' : ∀ z, z ∈ Ds ↔ z ∈ monomialFractionClosure w (A₀ : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) := by
    intro z; rw [← hDs]; rfl
  have hQ := divMonomialMemClosure p Ω w hc κ' τ d A₀ hA
  have hU1'' : w (1 + U') = 1 := Valuation.map_one_add_of_lt w hU'1
  have hinvU := inv_mem_adicCompletion w (regularLocalChartData_inv_mem_of_valuation_eq_one d) (Hs.add_mem Hs.one_mem hU'H) hU1''
  set σh := sig hl with hσhdef
  have hUμs : U' / (d.boundaryProd * σh) ∈ adicCompletion w d.R.toSubring := by
    have e : U' / (d.boundaryProd * σh) = U' / β' * (β' / σh / d.boundaryProd) := by field_simp
    rw [e]; exact Hs.mul_mem hUβ hβs
  have hδμs : δ / (d.boundaryProd * σh) ∈ adicCompletion w d.R.toSubring := by
    rcases hUδ with ⟨_, h⟩ | ⟨_, h⟩
    · have : δ = -U' := by rw [h, neg_neg]
      rw [this, neg_div]; exact Hs.neg_mem hUμs
    · have hU10 : 1 + U' ≠ 0 := fun h0 => by rw [h0, map_zero] at hU1''; exact zero_ne_one hU1''
      have : δ / (d.boundaryProd * σh) = -(U' / (d.boundaryProd * σh)) * (1 + U')⁻¹ := by
        rw [h] at hU10 ⊢
        field_simp
        ring
      rw [this]; exact Hs.mul_mem (Hs.neg_mem hUμs) hinvU
  set ε₂ := δ / (d.boundaryProd * σh) with hε₂
  have hδeq : δ = d.boundaryProd * σh * ε₂ := by rw [hε₂]; field_simp
  have hwμσ : 0 < w (d.boundaryProd * σh) := (Valuation.pos_iff w).2 (mul_ne_zero hμ0 hsig0)
  have hF1 : (σh - hl) / (d.boundaryProd * σh) ∈ adicCompletion w d.R.toSubring := by
    refine mem_adicCompletion_of_tendsto_boundaryProd_series d (fun k => DD (k + 1) hl * σh ^ k * ε₂ ^ (k + 1))
      (fun k => Hs.mul_mem (Hs.mul_mem (hSpH _ (hDDH hl hlR _)) (Hs.pow_mem hσhH _)) (Hs.pow_mem hδμs _)) _ ?_
    have hsum : ∀ M, ∑ k ∈ Finset.range M, d.boundaryProd ^ k * (DD (k + 1) hl * σh ^ k * ε₂ ^ (k + 1)) =
        (∑ i ∈ Finset.range (M + 1), DD i hl * δ ^ i - hl) / (d.boundaryProd * σh) := by
      intro M
      rw [Finset.sum_range_succ', pow_zero, mul_one, hDD0 hl hlR, add_sub_cancel_right, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hδeq]; field_simp; ring
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hsigS hl hlR _ (mul_pos hε hwμσ)
    refine ⟨N₀, fun M hM => ?_⟩
    rw [hsum M]
    have e2 : (σh - hl) / (d.boundaryProd * σh) - (∑ i ∈ Finset.range (M + 1), DD i hl * δ ^ i - hl) / (d.boundaryProd * σh) =
        (σh - ∑ i ∈ Finset.range (M + 1), DD i hl * δ ^ i) / (d.boundaryProd * σh) := by ring
    rw [e2, map_div₀, div_lt_iff₀ hwμσ]
    exact hN₀ (M + 1) (by omega)
  obtain ⟨hinvF, hneF⟩ := inv_one_add_mul_mem_adicCompletion w _ hw (regularLocalChartData_inv_mem_of_valuation_eq_one d) (Hs.neg_mem hF1) ⟨d.boundaryProd, hμR⟩ (regularLocalChartData_valuation_prod_lt_one d)
  have hhσ : hl = (1 + d.boundaryProd * -((σh - hl) / (d.boundaryProd * σh))) * σh := by field_simp; ring
  have hu : (1 + d.boundaryProd * -((σh - hl) / (d.boundaryProd * σh))) = hl / σh := by rw [eq_div_iff hsig0]; exact hhσ.symm
  have hhM : IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) hl := by
    have := isMonomialInCompletion_unit_mul w _ hw _ hσhM (Hs.add_mem Hs.one_mem (Hs.mul_mem (mem_adicCompletion_of_mem w _ hμR) (Hs.neg_mem hF1)))
      hneF hinvF
    rwa [← hhσ] at this
  set X := δ / hl with hXdef
  have hXμ : X / d.boundaryProd ∈ adicCompletion w d.R.toSubring := by
    have e : X / d.boundaryProd = ε₂ * (1 + d.boundaryProd * -((σh - hl) / (d.boundaryProd * σh)))⁻¹ := by
      rw [hu, inv_div, hXdef, hε₂]; field_simp
    rw [e]; exact Hs.mul_mem hδμs hinvF
  let e : ℕ → Ω := fun i => if i = 0 then 0 else if i = 1 then 1 else DD i a' * hl ^ (i - 2)
  have hDDa : ∀ i, DD i a' ∈ adicCompletion w C.ambientSubring := fun i => hH.2.2.1 i a' (mem_adicCompletion_of_mem w _ ha')
  have hlD : hl ∈ Ds := (hDs' _).mpr (hSpHD (mem_adicCompletion_of_mem w _ hlR))
  have heH : ∀ i, e i ∈ adicCompletion w d.R.toSubring := by
    intro i; simp only [e]; split_ifs
    · exact Hs.zero_mem
    · exact Hs.one_mem
    · exact Hs.mul_mem (hSpH _ (hDDa i)) (Hs.pow_mem (hSpH _ (mem_adicCompletion_of_mem w _ hlR)) _)
  have heD : ∀ i, e i ∈ Ds := by
    intro i; simp only [e]; split_ifs
    · exact Ds.zero_mem
    · exact Ds.one_mem
    · exact Ds.mul_mem ((hDs' _).mpr (hSpHD (hDDa i))) (Ds.pow_mem hlD _)
  have hDa0 : DD 0 a' = a' := hH.1 a' (mem_adicCompletion_of_mem w _ ha')
  have hterm : ∀ i, e i * X ^ i = (if i = 0 then 0 else DD i a' * δ ^ i) / hl ^ 2 := by
    intro i
    rcases Nat.lt_or_ge i 2 with hi | hi
    · interval_cases i
      · simp [e]
      · simp only [e, hXdef, if_true, one_ne_zero, if_false]
        rw [← hhdef]
        field_simp
    · obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
      have h1 : e (m + 2) = DD (m + 2) a' * hl ^ m := by simp [e]
      rw [h1, if_neg (by omega), hXdef, div_pow, show hl ^ (m + 2) = hl ^ m * hl ^ 2 from pow_add _ m 2]
      field_simp
  set Γ := (T ^ q - a') / hl ^ 2 with hΓdef
  have hl2 : hl ^ 2 ≠ 0 := pow_ne_zero _ hh0
  have hpart : ∀ M, 1 ≤ M → ∑ i ∈ Finset.range M, e i * X ^ i =
      (∑ i ∈ Finset.range M, DD i a' * δ ^ i - a') / hl ^ 2 := by
    intro M hM
    obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
    simp only [hterm]
    rw [← Finset.sum_div]
    congr 1
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp [hDa0]
  have hΓS : ValuationHasSum w (fun i => e i * X ^ i) Γ := by
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hTS _ (mul_pos hε ((Valuation.pos_iff w).2 hl2))
    refine ⟨max N₀ 1, fun M hM => ?_⟩
    rw [hpart M (le_of_max_le_right hM), hΓdef]
    have e2 : (T ^ q - a') / hl ^ 2 - (∑ i ∈ Finset.range M, DD i a' * δ ^ i - a') / hl ^ 2
        = (T ^ q - ∑ i ∈ Finset.range M, DD i a' * δ ^ i) / hl ^ 2 := by ring
    rw [e2, map_div₀, div_lt_iff₀ ((Valuation.pos_iff w).2 hl2)]
    exact hN₀ M (le_of_max_le_left hM)
  have htail := sub_partialSum_div_boundaryProd_pow_mem_adicCompletion d e heH X hXμ Γ hΓS
  have hΓH : Γ ∈ adicCompletion w d.R.toSubring := by simpa using htail 0
  have hT1D' : T ∈ Ds := (hDs' _).mpr hTLeDs
  have ha'D : a' ∈ Ds := (hDs' _).mpr (hSpHD (mem_adicCompletion_of_mem w _ ha'))
  have hΓD : Γ ∈ Ds := (hDs' _).mpr (hQ _ _ ((hDs' _).mp (Ds.sub_mem (Ds.pow_mem hT1D' _) ha'D))
    ((hDs' _).mp (Ds.pow_mem hlD 2)) (isMonomialInCompletion_pow w _ hw _ hx0 hhM 2) hΓH)
  have hXH : X ∈ adicCompletion w d.R.toSubring := by
    have : X = X / d.boundaryProd * d.boundaryProd := by field_simp
    rw [this]; exact Hs.mul_mem hXμ (mem_adicCompletion_of_mem w _ hμR)
  have hΓμ : Γ / d.boundaryProd ∈ adicCompletion w d.R.toSubring := by
    have := htail 1
    simpa [e] using this
  let Y : ℕ → Ω := fun k => Nat.rec (0 : Ω) (fun k y => Γ - ∑ i ∈ Finset.Ico 2 (k + 2), e i * y ^ i) k
  have hYs : ∀ k, Y (k + 1) = Γ - ∑ i ∈ Finset.Ico 2 (k + 2), e i * Y k ^ i := fun k => rfl
  have hP : ∀ k, ∑ i ∈ Finset.range (k + 2), e i * X ^ i = X + ∑ i ∈ Finset.Ico 2 (k + 2), e i * X ^ i := by
    intro k
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    simp [e]
  have hY : ∀ k, Y k ∈ Ds ∧ Y k / d.boundaryProd ∈ adicCompletion w d.R.toSubring ∧ (X - Y k) / d.boundaryProd ^ k ∈ adicCompletion w d.R.toSubring := by
    intro k
    induction k with
    | zero =>
      refine ⟨Ds.zero_mem, ?_, ?_⟩
      · show (0 : Ω) / d.boundaryProd ∈ _
        rw [zero_div]; exact Hs.zero_mem
      · show (X - 0) / d.boundaryProd ^ 0 ∈ _
        rw [sub_zero, pow_zero, div_one]; exact hXH
    | succ k ih =>
      obtain ⟨hYD, hYμ, hXY⟩ := ih
      have hYH : Y k ∈ adicCompletion w d.R.toSubring := by
        have : Y k = Y k / d.boundaryProd * d.boundaryProd := by field_simp
        rw [this]; exact Hs.mul_mem hYμ (mem_adicCompletion_of_mem w _ hμR)
      refine ⟨?_, ?_, ?_⟩
      · rw [hYs]; exact Ds.sub_mem hΓD (Ds.sum_mem fun i _ => Ds.mul_mem (heD i) (Ds.pow_mem hYD i))
      · rw [hYs, sub_div, Finset.sum_div]
        refine Hs.sub_mem hΓμ (Hs.sum_mem fun i hi => ?_)
        obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by have := (Finset.mem_Ico.mp hi).1; omega⟩
        rw [pow_succ, ← mul_assoc, mul_div_assoc]
        exact Hs.mul_mem (Hs.mul_mem (heH _) (Hs.pow_mem hYH _)) hYμ
      · have key : X - Y (k + 1) = -(Γ - ∑ i ∈ Finset.range (k + 2), e i * X ^ i) -
            ∑ i ∈ Finset.Ico 2 (k + 2), e i * ((∑ j ∈ Finset.range i, X ^ j * Y k ^ (i - 1 - j)) * (X - Y k)) := by
          rw [hYs, hP]
          simp only [geom_sum₂_mul]
          simp only [mul_sub, Finset.sum_sub_distrib]
          ring
        rw [key, sub_div, neg_div, Finset.sum_div]
        refine Hs.sub_mem (Hs.neg_mem ?_) (Hs.sum_mem fun i hi => ?_)
        · have := htail (k + 2)
          have e3 : (Γ - ∑ i ∈ Finset.range (k + 2), e i * X ^ i) / d.boundaryProd ^ (k + 1) =
              (Γ - ∑ i ∈ Finset.range (k + 2), e i * X ^ i) / d.boundaryProd ^ (k + 2) * d.boundaryProd := by
            rw [pow_succ d.boundaryProd (k + 1)]; field_simp
          rw [e3]; exact Hs.mul_mem this (mem_adicCompletion_of_mem w _ hμR)
        · have hi2 := (Finset.mem_Ico.mp hi).1
          have e4 : e i * ((∑ j ∈ Finset.range i, X ^ j * Y k ^ (i - 1 - j)) * (X - Y k)) / d.boundaryProd ^ (k + 1) =
              e i * ((∑ j ∈ Finset.range i, X ^ j * Y k ^ (i - 1 - j)) / d.boundaryProd) * ((X - Y k) / d.boundaryProd ^ k) := by
            rw [pow_succ]; field_simp
          rw [e4]
          exact Hs.mul_mem (Hs.mul_mem (heH i) (geomSum₂_div_mem_of_two_le Hs hXH hYH hXμ hYμ hi2)) hXY
  have hXD : X ∈ monomialFractionClosure w (A₀ : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) :=
    closureIsAdicallyClosed p Ω w hc κ' τ d A₀ hA X Y hXH (fun k => (hDs' _).mp (hY k).1) (fun k => (hY k).2.2)
  have hδD : δ ∈ Ds := by
    have hδX : δ = X * hl := by rw [hXdef]; field_simp
    rw [hδX]; exact Ds.mul_mem ((hDs' _).mpr hXD) hlD
  have hδμ : δ / d.boundaryProd ∈ adicCompletion w d.R.toSubring := by
    have e3 : δ / d.boundaryProd = ε₂ * σh := by rw [hε₂]; field_simp
    rw [e3]; exact Hs.mul_mem hδμs hσhH
  intro g hg
  exact mem_monomialFractionClosure_of_valuationHasSum d A₀ hA hc (fun i => DD i g) (fun i => hSpHD (hDDH g hg i)) δ ((hDs' _).mp hδD) hδμ (sig g)
    (hsigS g hg)

end HasseDerivationMonomialClosure.BoundaryCoordinates
end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable {p : ℕ} [Fact p.Prime]

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.HasseDerivationMonomialClosure.BoundaryCoordinates Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ClosedBallIdeal in
theorem chartedClosureStableUnderStepKind_isRamifiedStepFull :
    ChartedClosureStableUnderStepKind.{u} p (@fun _ _ _ w _ _ _ _ _ _ σ σ' rc => IsRamifiedStepFull p w σ σ' rc) := by
  intro Ω _ _ _ w hc κ₀ K₀ n r₀ d₀ ψ hψ hE σ σ' rc hrel κ N τ d A₀ β β' βb hA hM1σ hM1' hM3 hM3' _ hNP hD
  classical
  have hrel' : IsRamifiedStepFull p w σ σ' rc := hrel
  obtain ⟨hk, -, hSpSub, -, -, -, href, -, -, ⟨-, hcR⟩, -, -, -, hζ1, ⟨ν, hζdef⟩, -, -, hxn, -, ⟨A, B, -, hU0⟩,
    hκS, -, -, -, -, -, -, -, -, -, S1, hS1, hS1ring, ⟨hrange, -⟩, hSpMono, hf0, hf1⟩ := hrel'
  obtain ⟨Ds, hDs, -⟩ := existsSubringClosure p Ω w hc κ τ d A₀ hA
  have hw := regularLocalChartData_valuation_le_one d
  have hx0 := regularLocalChartData_boundaryCoord_ne_zero d
  have hQ := divMonomialMemClosure p Ω w hc κ τ d A₀ hA
  have hDs' : ∀ z, z ∈ Ds ↔ z ∈ monomialFractionClosure w (A₀ : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) := by
    intro z; rw [← hDs]; rfl
  have hQs : ∀ f g : Ω, f ∈ (Ds : Set Ω) → g ∈ (Ds : Set Ω) → IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) g →
      f / g ∈ adicCompletion w d.R.toSubring → f / g ∈ (Ds : Set Ω) := by
    intro f g hf hg hgm hfg
    exact (hDs' _).mpr (hQ f g ((hDs' _).mp hf) ((hDs' _).mp hg) hgm hfg)
  let H := completionSubring w d.R.toSubring hw
  have hDH : ∀ z ∈ Ds, z ∈ adicCompletion w d.R.toSubring := fun z hz => ((hDs' z).mp hz).1
  have hR' : ∀ f ∈ σ'.ch.ambientSubring, f ∈ adicCompletion w d.R.toSubring :=
    fun f hf => hM1'.1 (mem_adicCompletion_of_mem w _ (mem_centerRing_of_mem_ambientSubring hf))
  have hmonoIn : ∀ {g : Ω}, IsMonomialInChart p w σ'.ch g → IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) g :=
    fun hg => isMonomialInCompletion_of_isMonomialInChart σ'.ch _ hw _ hx0 hR' hM1'.2 hg
  have hU'H : σ'.U ∈ adicCompletion w d.R.toSubring := hM1'.1 (mem_adicCompletion_of_mem w _ (U_mem_centerRing σ'.toUniformizationState))
  have hSpH : ∀ f ∈ rc.Sp.ambientSubring, f ∈ adicCompletion w d.R.toSubring := fun f hf => hM1'.1 (hSpSub hf)
  have hbdM : ∀ i, IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) (rc.Sp.boundary p w i) :=
    fun i => isMonomialInCompletion_of_adicCompletion_subset w _ hw _ hx0 σ'.centerSubring (σ'.ch.boundary p w) hM1'.1 hM1'.2 (hSpMono i)
  have hmonoSp : ∀ g, IsMonomialInChart p w rc.Sp g → IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) g :=
    fun g hg => isMonomialInCompletion_of_isMonomialInChart rc.Sp _ hw _ hx0 hSpH hbdM hg
  have hσchD : ∀ f ∈ σ.ch.ambientSubring, f ∈ Ds := fun f hf => (hDs' _).mpr (hD.1 hf)
  have hSpD : ∀ f ∈ rc.Sp.ambientSubring, f ∈ Ds :=
    mem_of_isDenRefinement σ.ch rc.Sp href.1 d.R.toSubring _ hw hx0 Ds hQs hσchD hSpH hmonoSp
  have hSpD' : (rc.Sp.ambientSubring : Set Ω) ⊆ monomialFractionClosure w (A₀ : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) :=
    fun f hf => (hDs' _).mp (hSpD f hf)
  have hSpHD : adicCompletion w rc.Sp.ambientSubring ⊆ monomialFractionClosure w (A₀ : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) := by
    refine adicCompletion_subset_monomialFractionClosure rc.Sp d _ hSpD' (fun i h => ?_) (fun i h => ?_)
    · have := (hNP (rc.Sp.boundary p w i, 1) (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))) one_ne_zero).2 (by simpa using h)
      simpa [RegularLocalChartData.boundaryProd] using this
    · have := (hNP (((rc.Sp.y i : rc.Sp.S) : Ω), 1) (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)))) one_ne_zero).2
        (by simpa using h)
      simpa [RegularLocalChartData.boundaryProd] using this
  have hcD : rc.c ∈ Ds := hSpD _ hcR
  have hUD : σ.U ∈ Ds := (hDs' _).mpr hD.2
  have hU0D : σ.U - rc.c ∈ Ds := Ds.sub_mem hUD hcD
  have hζ0 : rc.ζ ≠ 0 := fun h => by rw [h, map_zero] at hζ1; exact zero_ne_one hζ1
  have hζA : rc.ζ ∈ (σ'.ch.S.map σ'.l.val ⊔ Algebra.adjoin σ'.κ {σ'.U}) := by
    cases hfold : rc.fold
    · obtain ⟨-, hc2, -, -, -, -, -, -, -, -, hU'⟩ := hf0 hfold
      have : rc.ζ = σ'.U + rc.c2 := by rw [hU']; ring
      rw [this]
      exact Subalgebra.add_mem _ ((le_sup_right : Algebra.adjoin σ'.κ {σ'.U} ≤ _) (Algebra.subset_adjoin rfl))
        ((le_sup_left : σ'.ch.S.map σ'.l.val ≤ _) hc2)
    · obtain ⟨S1p, hS1p, hrefp, hζl, hj1, ha1l, ha1R, hζa, hmin, hw1R, hH, hh1, hh1R, hwh1, hsigS, hsighom, hsig1, hTS, hδ1, hδh, hS1pR, hκ', hl', hU1, hU2, hsigR, hζR', hDen, hmbd, hmy, hmh⟩ := hf1 hfold
      exact (le_sup_left : σ'.ch.S.map σ'.l.val ≤ _) hζR'
  have hζR : rc.ζ ∈ σ'.centerSubring := Subring.subset_closure ⟨rc.ζ, hζA, 1, Subalgebra.one_mem _, map_one w, (div_one _).symm⟩
  have hζiR : rc.ζ⁻¹ ∈ σ'.centerSubring :=
    Subring.subset_closure ⟨1, Subalgebra.one_mem _, rc.ζ, hζA, hζ1, (one_div _).symm⟩
  have hζH : rc.ζ ∈ adicCompletion w d.R.toSubring := hM1'.1 (mem_adicCompletion_of_mem w _ hζR)
  have hζM : IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) rc.ζ := by
    have := isMonomialInCompletion_unit_mul w d.R.toSubring hw (fun i => ((d.x i : d.R) : Ω))
      (isMonomialInCompletion_one w d.R.toSubring (fun i => ((d.x i : d.R) : Ω))) hζH hζ0 (hM1'.1 (mem_adicCompletion_of_mem w _ hζiR))
    rwa [mul_one] at this
  have hbd0 : ∀ i, rc.Sp.boundary p w i ≠ 0 := fun i => boundary_ne_zero rc.Sp i
  have hbdD : ∀ i, rc.Sp.boundary p w i ∈ Ds := fun i => hSpD _ (boundary_mem_ambientSubring rc.Sp i)
  have hζD : rc.ζ ∈ Ds := by
    have e : rc.ζ = ((σ.U - rc.c) ^ rc.e * ∏ i, rc.Sp.boundary p w i ^ (-ν i).toNat) /
        ∏ i, rc.Sp.boundary p w i ^ (ν i).toNat := by
      rw [hζdef, prod_zpow_eq_div_prod_pow_toNat _ hbd0 ν, div_div_eq_mul_div]
    rw [e]
    refine hQs _ _ (Ds.mul_mem (Ds.pow_mem hU0D _) (Ds.prod_mem fun i _ => Ds.pow_mem (hbdD i) _))
      (Ds.prod_mem fun i _ => Ds.pow_mem (hbdD i) _) (isMonomialInCompletion_prod_pow w _ hw _ hx0 _ hbdM _) ?_
    rw [← e]; exact hζH
  have hS1H : ∀ f ∈ S1.ambientSubring, f ∈ adicCompletion w d.R.toSubring := by
    cases hfold : rc.fold
    · obtain ⟨-, -, -, -, -, hS1R, -⟩ := hf0 hfold
      exact fun f hf => hR' _ (hS1R hf)
    · obtain ⟨S1p, hS1p, hrefp, hζl, hj1, ha1l, ha1R, hζa, hmin, hw1R, hH, hh1, hh1R, hwh1, hsigS, hsighom, hsig1, hTS, hδ1, hδh, hS1pR, hκ', hl', hU1, hU2, hsigR, hζR', hDen, hmbd, hmy, hmh⟩ := hf1 hfold
      intro f hf
      obtain ⟨g, hg, rfl⟩ := Subalgebra.mem_map.mp hf
      exact hM1'.1 (hS1pR (Subalgebra.mem_map.mpr ⟨g, hrefp.1.1 hg, rfl⟩))
  have hxnM : ∀ k, IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) (rc.xn k) := by
    intro k
    obtain ⟨i, hi⟩ : rc.xn k ∈ Set.range (S1.boundary p w) := by rw [hrange]; exact ⟨k, rfl⟩
    rw [← hi]
    cases hfold : rc.fold
    · obtain ⟨-, -, -, -, -, -, -, hmbd, -⟩ := hf0 hfold
      exact hmonoIn (hmbd i)
    · obtain ⟨S1p, hS1p, hrefp, hζl, hj1, ha1l, ha1R, hζa, hmin, hw1R, hH, hh1, hh1R, hwh1, hsigS, hsighom, hsig1, hTS, hδ1, hδh, hS1pR, hκ', hl', hU1, hU2, hsigR, hζR', hDen, hmbd, hmy, hmh⟩ := hf1 hfold
      exact isMonomialInCompletion_of_isMonomialInChart_of_hasseDeriv d S1p hH hsigS hU2 hU'H σ'.hU (fun f hf => hM1'.1 (hS1pR hf)) (fun j => hmonoIn (hmbd j))
        _ ⟨((S1.x i : S1.S) : rc.l1), rfl, hrefp.1.2.2 i⟩
  have hU0M : IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) (σ.U - rc.c) := by
    rw [hU0]; exact isMonomialInCompletion_mul w _ hw _ hx0 (isMonomialInCompletion_prod_pow w _ hw _ hx0 _ hxnM A) (isMonomialInCompletion_zpow w _ hw _ hx0 hζM B)
  have hU00 : σ.U - rc.c ≠ 0 := ne_zero_of_isMonomialInCompletion w _ _ hx0 hU0M
  have hxnD : ∀ k, rc.xn k ∈ Ds := by
    intro k
    obtain ⟨a, b, hab⟩ := hxn k
    have e : rc.xn k = ((∏ i, rc.Sp.boundary p w i ^ (a i).toNat) * (σ.U - rc.c) ^ b.toNat) /
        ((∏ i, rc.Sp.boundary p w i ^ (-a i).toNat) * (σ.U - rc.c) ^ (-b).toNat) := by
      rw [hab, prod_zpow_eq_div_prod_pow_toNat _ hbd0 a, zpow_eq_pow_toNat_div_pow_neg_toNat hU00 b, div_mul_div_comm]
    have hxH : rc.xn k ∈ adicCompletion w d.R.toSubring := by
      obtain ⟨i, hi⟩ : rc.xn k ∈ Set.range (S1.boundary p w) := by rw [hrange]; exact ⟨k, rfl⟩
      rw [← hi]; exact hS1H _ (boundary_mem_ambientSubring S1 i)
    rw [e]
    refine hQs _ _ (Ds.mul_mem (Ds.prod_mem fun i _ => Ds.pow_mem (hbdD i) _) (Ds.pow_mem hU0D _))
      (Ds.mul_mem (Ds.prod_mem fun i _ => Ds.pow_mem (hbdD i) _) (Ds.pow_mem hU0D _))
      (isMonomialInCompletion_mul w _ hw _ hx0 (isMonomialInCompletion_prod_pow w _ hw _ hx0 _ hbdM _) (isMonomialInCompletion_pow w _ hw _ hx0 hU0M _)) ?_
    rw [← e]; exact hxH
  have hκSD : ∀ x ∈ rc.κS, x ∈ Ds := fun x hx => (hDs' _).mpr (hSpHD (hκS x hx))
  let P : Subalgebra rc.κS Ω :=
    { carrier := Ds
      mul_mem' := fun ha hb => Ds.mul_mem ha hb
      one_mem' := Ds.one_mem
      add_mem' := fun ha hb => Ds.add_mem ha hb
      zero_mem' := Ds.zero_mem
      algebraMap_mem' := fun c => hκSD _ c.2 }
  have hadj : Algebra.adjoin rc.κS (Set.range rc.xn ∪ Set.range (fun i => ((rc.Sp.y i : rc.Sp.S) : Ω))) ≤ P := by
    refine Algebra.adjoin_le ?_
    rintro z (⟨k, rfl⟩ | ⟨i, rfl⟩)
    · exact hxnD k
    · exact hSpD _ (localization_coe_mem_ambientSubring rc.Sp _)
  have hS1D : ∀ f ∈ S1.ambientSubring, f ∈ Ds := by
    intro f hf
    obtain ⟨g, hg, h, hh, hw1, rfl⟩ := (hS1ring f).mp hf
    have hgD : g ∈ Ds := hadj hg
    have hhD : h ∈ Ds := hadj hh
    have hhH : h ∈ adicCompletion w d.R.toSubring := hDH h hhD
    have hh0 : h ≠ 0 := fun h0 => by rw [h0, map_zero] at hw1; exact zero_ne_one hw1
    have hhM : IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) h := by
      have := isMonomialInCompletion_unit_mul w _ hw _ (isMonomialInCompletion_one w d.R.toSubring (fun i => ((d.x i : d.R) : Ω))) hhH hh0
        (inv_mem_adicCompletion w (regularLocalChartData_inv_mem_of_valuation_eq_one d) hhH hw1)
      rwa [mul_one] at this
    exact hQs _ _ hgD hhD hhM (hS1H _ hf)
  cases hfold : rc.fold
  · obtain ⟨-, hc2R, -, -, -, -, hDen, -, -, -, hU'⟩ := hf0 hfold
    have hchD : ∀ f ∈ σ'.ch.ambientSubring, f ∈ Ds := by
      refine mem_of_baseLeMonomialFractionRing σ'.ch _ d.R.toSubring _ hw hx0 Ds hQs ?_ hDen hR' (fun g hg => hmonoIn hg)
      intro z hz
      obtain ⟨gl, hgl, rfl⟩ := Subalgebra.mem_map.mp hz
      have hglS : gl ∈ S1.S := (S1.loc gl).mpr ⟨gl, hgl, 1, S1.B.one_mem, map_one _, (div_one gl).symm⟩
      exact hS1D _ (Subalgebra.mem_map.mpr ⟨gl, hglS, rfl⟩)
    refine ⟨fun f hf => (hDs' _).mp (hchD f hf), ?_⟩
    show σ'.U ∈ _
    rw [hU']
    exact (hDs' _).mp (Ds.sub_mem hζD (hchD _ hc2R))
  · obtain ⟨S1p, hS1p, hrefp, hζl, hj1, ha1l, ha1R, hζa, hmin, hw1R, hH, hh1, hh1R, hwh1, hsigS, hsighom, hsig1, hTS, hδ1, hδh, hS1pR, hκ', hl', hU1, hU2, hsigR, hζR', hDen, hmbd, hmy, hmh⟩ := hf1 hfold
    have hS1pH : ∀ f ∈ S1p.ambientSubring, f ∈ adicCompletion w d.R.toSubring := fun f hf => hM1'.1 (hS1pR hf)
    have hmonoS1p := isMonomialInCompletion_of_isMonomialInChart_of_hasseDeriv d S1p hH hsigS hU2 hU'H σ'.hU hS1pH (fun j => hmonoIn (hmbd j))
    have hS1pD : ∀ f ∈ S1p.ambientSubring, f ∈ Ds :=
      mem_of_isDenRefinement S1 S1p hrefp.1 d.R.toSubring _ hw hx0 Ds hQs hS1D hS1pH hmonoS1p
    obtain ⟨hβm, hβw, hUβ⟩ := hM3'
    have hβ0 : β' ≠ 0 := ne_zero_of_isMonomialInCompletion w _ _ hx0 hβm
    have hβμ : β' / d.boundaryProd ∈ adicCompletion w d.R.toSubring := by
      have := (hNP (β', 1) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) one_ne_zero).2
        (by rw [map_one, hβw]; exact σ'.hU)
      rwa [div_one] at this
    have hUμ : σ'.U / d.boundaryProd ∈ adicCompletion w d.R.toSubring := by
      have e : σ'.U / d.boundaryProd = σ'.U / β' * (β' / d.boundaryProd) := by field_simp
      rw [e]; exact H.mul_mem hUβ hβμ
    have hpairS1p : ∀ t, ((∃ i, t = S1p.boundary p w i) ∨ ∃ i, t = ((S1p.y i : S1p.S) : Ω)) →
        w (rc.sig1 t) < 1 → rc.sig1 t / d.boundaryProd ∈ adicCompletion w d.R.toSubring := by
      rintro t (⟨i, rfl⟩ | ⟨i, rfl⟩) ht
      · have := (hNP (rc.sig1 (S1p.boundary p w i), 1) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hk, Or.inr ⟨S1, hS1, Or.inr (Or.inr ⟨hfold, Or.inr ⟨S1p, hS1p, Or.inl ⟨i, rfl⟩⟩⟩)⟩⟩)))))))) one_ne_zero).2
          (by rwa [map_one])
        rwa [div_one] at this
      · have := (hNP (rc.sig1 ((S1p.y i : S1p.S) : Ω), 1) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨hk, Or.inr ⟨S1, hS1, Or.inr (Or.inr ⟨hfold, Or.inr ⟨S1p, hS1p, Or.inr ⟨i, rfl⟩⟩⟩)⟩⟩))))))))
          one_ne_zero).2 (by rwa [map_one])
        rwa [div_one] at this
    have hS1pD' : (S1p.ambientSubring : Set Ω) ⊆ monomialFractionClosure w (A₀ : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) :=
      fun f hf => (hDs' _).mp (hS1pD f hf)
    have hS1pHD : adicCompletion w S1p.ambientSubring ⊆ monomialFractionClosure w (A₀ : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) := by
      refine adicCompletion_subset_monomialFractionClosure S1p d _ hS1pD' (fun i h => ?_) (fun i h => ?_)
      · exact coord_div_boundaryProd_mem_adicCompletion d S1p hH hsigS hU1 hU2 hU'H σ'.hU hUμ (boundary_mem_ambientSubring S1p i) (Or.inl ⟨i, rfl⟩)
          (hpairS1p _ (Or.inl ⟨i, rfl⟩)) h
      · exact coord_div_boundaryProd_mem_adicCompletion d S1p hH hsigS hU1 hU2 hU'H σ'.hU hUμ (localization_coe_mem_ambientSubring S1p _) (Or.inr (Or.inl ⟨i, rfl⟩))
          (hpairS1p _ (Or.inr ⟨i, rfl⟩)) h
    have hh10 : rc.h1 ≠ 0 := fun h0 => by rw [h0, map_zero] at hwh1; exact zero_ne_one hwh1
    have hNPh : rc.sig1 rc.h1 ≠ 0 → w β' < w (rc.sig1 rc.h1) →
        β' / rc.sig1 rc.h1 / d.boundaryProd ∈ adicCompletion w d.R.toSubring := fun h0 hlt =>
      (hNP (β', rc.sig1 rc.h1) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hk, Or.inr ⟨S1, hS1, Or.inr (Or.inr ⟨hfold, Or.inl rfl⟩)⟩⟩)))))))) h0).2 hlt
    have hsigD : ∀ g ∈ S1p.ambientSubring, rc.sig1 g ∈ Ds := fun g hg => (hDs' _).mpr
      (map_mem_monomialFractionClosure_of_isHasseDerivationAlong d A₀ hA hc S1p hH ha1R hh1 hh1R hh10 hw1R hsigS hTS (by rw [hwh1]; exact hδ1) hU1 hU2 hU'H σ'.hU
        (hR' _ (hsigR (Set.mem_image_of_mem _ hh1R))) (hmonoIn hmh) hβm hβw hUβ hNPh hS1pHD ((hDs' _).mp hζD) g hg)
    have hchD : ∀ f ∈ σ'.ch.ambientSubring, f ∈ Ds := by
      refine mem_of_baseLeMonomialFractionRing σ'.ch _ d.R.toSubring _ hw hx0 Ds hQs ?_ hDen hR' (fun g hg => hmonoIn hg)
      rintro z (⟨g, hg, rfl⟩ | hz)
      · obtain ⟨gl, hgl, rfl⟩ := Subalgebra.mem_map.mp hg
        have hglS : gl ∈ S1p.S := (S1p.loc gl).mpr ⟨gl, hgl, 1, S1p.B.one_mem, map_one _, (div_one gl).symm⟩
        exact hsigD _ (Subalgebra.mem_map.mpr ⟨gl, hglS, rfl⟩)
      · rw [Set.mem_singleton_iff.mp hz]; exact hζD
    refine ⟨fun f hf => (hDs' _).mp (hchD f hf), ?_⟩
    show σ'.U ∈ _
    rcases Bool.eq_false_or_eq_true rc.w1log with hwl | hwl
    · obtain ⟨i, hi⟩ : ∃ i, rc.w1 = S1p.boundary p w i := by
        rcases hH.2.2.2.1 with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · rw [hwl] at h; exact absurd h (by decide)
      have hm : IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) (rc.sig1 rc.w1) := by
        rw [hi]; exact hmonoIn (hmbd i)
      have hqH : rc.w1 / rc.sig1 rc.w1 ∈ adicCompletion w d.R.toSubring := by
        have : rc.w1 / rc.sig1 rc.w1 = σ'.U + 1 := by rw [hU2 hwl]; ring
        rw [this]; exact H.add_mem hU'H H.one_mem
      rw [hU2 hwl]
      exact (hDs' _).mp (Ds.sub_mem (hQs _ _ (hS1pD _ hw1R) (hsigD _ hw1R) hm hqH) Ds.one_mem)
    · rw [hU1 hwl]
      exact (hDs' _).mp (Ds.sub_mem (hS1pD _ hw1R) (hsigD _ hw1R))

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
