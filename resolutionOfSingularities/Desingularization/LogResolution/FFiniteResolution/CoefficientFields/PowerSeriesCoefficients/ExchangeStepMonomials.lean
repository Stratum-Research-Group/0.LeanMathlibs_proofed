import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.ChainToZeroPotential
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.MonomialFractionClosure
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.AdicCompletionClosure
open scoped NNReal IntermediateField
open Polynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace ExchangeStepMonomialClosure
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

theorem exists_mul_pow_mem_of_mem_closure_div {Ω : Type u} [Field Ω] (T : Subring Ω) {b : Ω} (hb : b ∈ T) (hb0 : b ≠ 0) {s : Set Ω}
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

theorem mem_of_mem_chart_ambientSubring {σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ} {f : Ω} (hf : f ∈ σ.ch.ambientSubring) : f ∈ σ.centerSubring :=
  Subring.subset_closure ⟨f, (le_sup_left : σ.ch.S.map σ.l.val ≤ σ.ch.S.map σ.l.val ⊔ Algebra.adjoin σ.κ {σ.U}) hf,
    1, Subalgebra.one_mem _, map_one w, (div_one f).symm⟩

theorem U_mem_centerRing (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) : σ.U ∈ σ.centerSubring :=
  Subring.subset_closure ⟨σ.U, (le_sup_right : Algebra.adjoin σ.κ {σ.U} ≤ σ.ch.S.map σ.l.val ⊔ Algebra.adjoin σ.κ {σ.U})
    (Algebra.subset_adjoin rfl), 1, Subalgebra.one_mem _, map_one w, (div_one _).symm⟩

end ExchangeStepMonomialClosure

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open scoped NNReal IntermediateField
open Polynomial

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
namespace ExchangeStepMonomialClosure
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ClosedBallIdeal

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

theorem boundary_mem_ambientSubring {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l) (i) : C.boundary p w i ∈ C.ambientSubring :=
  Subalgebra.mem_map.mpr ⟨((C.x i : C.S) : l), (C.x i).2, rfl⟩

theorem boundary_ne_zero {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l) (i) : C.boundary p w i ≠ 0 := by
  intro h
  apply C.chart.2.1.1 i
  show ((C.x i : C.S) : l) = 0
  exact Subtype.ext h

theorem adicCompletion_ambientSubring_subset_monomialFractionClosure {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l)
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
  refine AdicCompletionSeries.adicCompletion_subset_monomialFractionClosure w d.R.toSubring C.ambientSubring (fun i => ((d.x i : d.R) : Ω)) hwS hc hI μS rfl hμI hμ0 hCD ?_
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

theorem mem_monomialFractionClosure_of_isMonomialInChart {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l)
    {κ' : Subfield Ω} {N : ℕ} {τ : Fin N → Ω} (d : RegularLocalChartData p w κ' τ) (A : Subring Ω)
    (hA : (A : Set Ω) ⊆ adicCompletion w d.R.toSubring) (hc : ThickLocalUniformization.IsCompleteValuation w)
    (hCD : (C.ambientSubring : Set Ω) ⊆ monomialFractionClosure w (A : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω)))
    (hbdM : ∀ i, IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) (C.boundary p w i))
    {g : Ω} (hg : IsMonomialInChart p w C g) (hgH : g ∈ adicCompletion w d.R.toSubring) :
    g ∈ monomialFractionClosure w (A : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) := by
  obtain ⟨gl, rfl, e, a, hge⟩ := hg
  set m := ∏ i, C.boundary p w i ^ (-a i).toNat with hmdef
  have hmR : m ∈ C.ambientSubring := Subring.prod_mem _ fun i _ => Subring.pow_mem _ (boundary_mem_ambientSubring C i) _
  have hm0 : m ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (boundary_ne_zero C i)
  have hgm : (gl : Ω) * m = (((e : C.S) : l) : Ω) * ∏ i, C.boundary p w i ^ (a i).toNat := by
    have h1 : (gl : Ω) = (((e : C.S) : l) : Ω) * ∏ i, C.boundary p w i ^ a i := by
      rw [hge]; push_cast; rfl
    rw [h1, hmdef, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (boundary_ne_zero C i)]
    congr 1
    omega
  have hgmR : (gl : Ω) * m ∈ C.ambientSubring := by
    rw [hgm]
    refine Subring.mul_mem _ (Subalgebra.mem_map.mpr ⟨((e : C.S) : l), (e : C.S).2, rfl⟩) ?_
    exact Subring.prod_mem _ fun i _ => Subring.pow_mem _ (boundary_mem_ambientSubring C i) _
  have he : (gl : Ω) = ((gl : Ω) * m) / m := by field_simp
  have hmM : IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) m :=
    isMonomialInCompletion_prod_pow w _ (regularLocalChartData_valuation_le_one d) _ (regularLocalChartData_boundaryCoord_ne_zero d) _ hbdM _
  rw [he]
  exact divMonomialMemClosure p Ω w hc κ' τ d A hA _ _ (hCD hgmR) (hCD hmR) hmM (he ▸ hgH)

end ExchangeStepMonomialClosure
end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open scoped NNReal IntermediateField
open Polynomial

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
namespace ExchangeStepMonomialClosure
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ClosedBallIdeal

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

theorem coe_unit_inv_mul_coe {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l) (e : C.Sˣ) :
    ((((e⁻¹ : C.Sˣ) : C.S) : l) : Ω) * (((e : C.S) : l) : Ω) = 1 := by
  have h : ((e⁻¹ : C.Sˣ) : C.S) * (e : C.S) = 1 := e.inv_mul
  calc ((((e⁻¹ : C.Sˣ) : C.S) : l) : Ω) * (((e : C.S) : l) : Ω)
      = (((((e⁻¹ : C.Sˣ) : C.S) * (e : C.S) : C.S) : l) : Ω) := by push_cast; rfl
    _ = 1 := by rw [h]; simp

theorem coe_localization_mem_ambientSubring {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l) (z : C.S) :
    (((z : C.S) : l) : Ω) ∈ C.ambientSubring :=
  Subalgebra.mem_map.mpr ⟨(z : l), z.2, rfl⟩

theorem isMonomialInCompletion_of_isMonomialInChart {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l) (R : Subring Ω)
    (hw : ∀ y : R, w (y : Ω) ≤ 1) {r : ℕ} (x : Fin r → Ω) (hx0 : ∀ i, x i ≠ 0)
    (hCR : ∀ f ∈ C.ambientSubring, f ∈ adicCompletion w R) (hbd : ∀ i, IsMonomialInCompletion w R x (C.boundary p w i)) {g : Ω} (hg : IsMonomialInChart p w C g) :
    IsMonomialInCompletion w R x g := by
  obtain ⟨gl, rfl, e, a, hge⟩ := hg
  have h1 : (gl : Ω) = (((e : C.S) : l) : Ω) * ∏ i, C.boundary p w i ^ a i := by rw [hge]; push_cast; rfl
  rw [h1]
  have hmul := coe_unit_inv_mul_coe C e
  have he0 : (((e : C.S) : l) : Ω) ≠ 0 := right_ne_zero_of_mul_eq_one hmul
  have heinv := eq_inv_of_mul_eq_one_left hmul
  exact isMonomialInCompletion_unit_mul w R hw x (isMonomialInCompletion_prod_zpow w R hw x hx0 _ hbd a) (hCR _ (coe_localization_mem_ambientSubring C _)) he0
    (by rw [← heinv]; exact hCR _ (coe_localization_mem_ambientSubring C _))

theorem isMonomialInChart_boundary {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l) (i) : IsMonomialInChart p w C (C.boundary p w i) := by
  refine ⟨((C.x i : C.S) : l), rfl, 1, Pi.single i 1, ?_⟩
  simp [Pi.single_apply, Finset.prod_ite_eq']

end ExchangeStepMonomialClosure

variable (p : ℕ) [Fact p.Prime]

def ExchangeMapMemClosure : Prop :=
  ForallStateContext.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ σ' : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState),
    IsExchangeStepFull p w σ σ' rc → ∀ (κ : Subfield Ω) (N : ℕ) (τ : Fin N → Ω) (d : RegularLocalChartData p w κ τ) (A₀ : Subring Ω) (β' : Ω),
      (A₀ : Set Ω) ⊆ adicCompletion w d.R.toSubring → RefinesStateBoundary d σ'.toUniformizationState → IsMonomialFactorOfU d σ'.toUniformizationState β' →
      QuotientsOfPairsIntegral d {pr | ∃ hl : rc.Sp.ambientSubring, (hl : Ω) = rc.h ∧ pr = (β', rc.sig hl)} →
      adicCompletion w rc.Sp.ambientSubring ⊆ monomialFractionClosure w (A₀ : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) →
      (∀ g, IsMonomialInChart p w rc.Sp g → IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) g) →
      (σ.U - rc.c) / rc.b ∈ monomialFractionClosure w (A₀ : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) →
      ∀ g : rc.Sp.ambientSubring, rc.sig g ∈ monomialFractionClosure w (A₀ : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω))

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open scoped NNReal IntermediateField
open Polynomial

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
namespace ExchangeStepMonomialClosure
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

theorem valuationHasSum_of_eventually_eq {a : ℕ → Ω} {t : Ω} (N : ℕ) (h : ∀ M, N ≤ M → ∑ j ∈ Finset.range M, a j = t) : ValuationHasSum w a t := by
  intro ε hε
  exact ⟨N, fun M hM => by rw [h M hM, sub_self, map_zero]; exact hε⟩

theorem valuation_sub_apply_zero_le {a : ℕ → Ω} {s : Ω} (hs : ValuationHasSum w a s) (B : ℝ≥0) (hB : ∀ i, 1 ≤ i → w (a i) ≤ B) :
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

end ExchangeStepMonomialClosure
end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open scoped NNReal IntermediateField
open Polynomial

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

def ExchangeIncrementMemClosure : Prop :=
  ForallStateContext.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ σ' : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState),
    IsExchangeStepFull p w σ σ' rc → ∀ (κ : Subfield Ω) (N : ℕ) (τ : Fin N → Ω) (d : RegularLocalChartData p w κ τ) (A₀ : Subring Ω) (β' : Ω),
      (A₀ : Set Ω) ⊆ adicCompletion w d.R.toSubring → RefinesStateBoundary d σ'.toUniformizationState → IsMonomialFactorOfU d σ'.toUniformizationState β' →
      QuotientsOfPairsIntegral d {pr | ∃ hl : rc.Sp.ambientSubring, (hl : Ω) = rc.h ∧ pr = (β', rc.sig hl)} →
      adicCompletion w rc.Sp.ambientSubring ⊆ monomialFractionClosure w (A₀ : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) →
      (∀ g, IsMonomialInChart p w rc.Sp g → IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) g) →
      (σ.U - rc.c) / rc.b ∈ monomialFractionClosure w (A₀ : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) →
      rc.δ₀ ∈ monomialFractionClosure w (A₀ : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω))

variable {p}

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeStepMonomialClosure Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ClosedBallIdeal in
theorem exchangeMapMemClosure_of_exchangeIncrementMemClosure (hΔ : ExchangeIncrementMemClosure.{u} p) : ExchangeMapMemClosure.{u} p := by
  intro Ω _ _ _ w hc κ₀ K₀ n r₀ d₀ ψ hψ hE σ σ' rc hrel κ N τ d A₀ β' hA hM1' hM3' hNPh hSpHD hmonoSp hT1D
  have hδD := hΔ Ω w hc κ₀ K₀ n r₀ d₀ ψ hψ hE σ σ' rc hrel κ N τ d A₀ β' hA hM1' hM3' hNPh hSpHD hmonoSp hT1D
  have hrel' : IsExchangeStepFull p w σ σ' rc := hrel
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hH, hlet⟩ := hrel'
  obtain ⟨ha', hhdef, hh0, hsigS, _, hδh, _, _, _, hU1, hU2, hsigR, _, _, _, ⟨hl, hlh, _⟩⟩ := hlet
  have hw := regularLocalChartData_valuation_le_one d
  let Hs := completionSubring w d.R.toSubring hw
  have hSpH : ∀ f ∈ adicCompletion w rc.Sp.ambientSubring, f ∈ adicCompletion w d.R.toSubring := fun f hf => (hSpHD hf).1
  have hR' : ∀ f ∈ σ'.ch.ambientSubring, f ∈ adicCompletion w d.R.toSubring :=
    fun f hf => hM1'.1 (mem_adicCompletion_of_mem w _ (mem_of_mem_chart_ambientSubring hf))
  have hDDH : ∀ (g : rc.Sp.ambientSubring) i, rc.DDw i g ∈ adicCompletion w rc.Sp.ambientSubring :=
    fun g i => hH.2.2.1 i g (mem_adicCompletion_of_mem w _ g.2)
  have hDD0 : ∀ g : rc.Sp.ambientSubring, rc.DDw 0 g = g := fun g => hH.1 g (mem_adicCompletion_of_mem w _ g.2)
  have hhH : w rc.h ≤ 1 := by
    rw [hhdef]; exact valuation_le_one_of_mem_adicCompletion w _ hw (hSpH _ (hH.2.2.1 1 _ (mem_adicCompletion_of_mem w _ ha')))
  have hδ1 : w rc.δ₀ < 1 := hδh.trans_le hhH
  have hsigh : w (rc.sig hl) = w rc.h := by
    have hb := valuation_sub_apply_zero_le w (hsigS hl) (w rc.δ₀) (fun i hi => by
      rw [map_mul, map_pow]
      calc w (rc.DDw i hl) * w rc.δ₀ ^ i ≤ 1 * w rc.δ₀ ^ 1 := by
            refine mul_le_mul' (valuation_le_one_of_mem_adicCompletion w _ hw (hSpH _ (hDDH hl i))) ?_
            exact pow_le_pow_of_le_one zero_le hδ1.le hi
        _ = w rc.δ₀ := by simp)
    simp only [pow_zero, mul_one, hDD0] at hb
    rw [← hlh]
    exact w.map_eq_of_sub_lt (hb.trans_lt (by rw [hlh]; exact hδh))
  have hsig0 : rc.sig hl ≠ 0 := by
    intro h0; rw [h0, map_zero] at hsigh; exact hh0 ((map_eq_zero w).mp hsigh.symm)
  have hsigwc : rc.sig rc.wc = rc.wc + rc.DDw 1 rc.wc * rc.δ₀ := by
    refine valuationHasSum_unique w (hsigS rc.wc) (valuationHasSum_of_eventually_eq w 2 fun M hM => ?_)
    induction M, hM using Nat.le_induction with
    | base => simp [Finset.sum_range_succ, hDD0]
    | succ M hM ih => rw [Finset.sum_range_succ, ih, hH.2.2.2.2.2.2 M hM, zero_mul, add_zero]
  have hU'H : σ'.U ∈ adicCompletion w d.R.toSubring := hM1'.1 (mem_adicCompletion_of_mem w _ (U_mem_centerRing σ'.toUniformizationState))
  have h1δ : w (1 + rc.δ₀) = 1 := Valuation.map_one_add_of_lt w hδ1
  have h1δ0 : 1 + rc.δ₀ ≠ 0 := fun h0 => by rw [h0, map_zero] at h1δ; exact zero_ne_one h1δ
  have hUδ : (rc.wlog = false ∧ σ'.U = -rc.δ₀) ∨ (rc.wlog = true ∧ σ'.U = -rc.δ₀ / (1 + rc.δ₀)) := by
    have hD1 := hH.2.2.2.2.2.1
    cases hwl : rc.wlog with
    | false =>
      left; refine ⟨rfl, ?_⟩
      rw [hU1 hwl, hsigwc, hD1, hwl]; simp
    | true =>
      right; refine ⟨rfl, ?_⟩
      obtain ⟨i, hi⟩ : ∃ i, (rc.wc : Ω) = rc.Sp.boundary p w i := by
        rcases hH.2.2.2.1 with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · rw [hwl] at h; exact absurd h (by decide)
      have hwc0 : (rc.wc : Ω) ≠ 0 := by rw [hi]; exact boundary_ne_zero rc.Sp i
      rw [hU2 hwl, hsigwc, hD1, hwl]
      simp only [if_true]
      field_simp
      ring
  have hwU : w σ'.U = w rc.δ₀ := by
    rcases hUδ with ⟨_, h⟩ | ⟨_, h⟩
    · rw [h, Valuation.map_neg]
    · rw [h, map_div₀, Valuation.map_neg, h1δ, div_one]
  obtain ⟨hβm, hβw, hUβ⟩ := hM3'
  have hβ0 : β' ≠ 0 := ne_zero_of_isMonomialInCompletion w _ _ (regularLocalChartData_boundaryCoord_ne_zero d) hβm
  have hβs : β' / rc.sig hl / d.boundaryProd ∈ adicCompletion w d.R.toSubring :=
    (hNPh (β', rc.sig hl) ⟨hl, hlh, rfl⟩ hsig0).2 (by
      show w β' < w (rc.sig hl)
      rw [hβw, hwU, hsigh]; exact hδh)
  have hμ0 : d.boundaryProd ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => regularLocalChartData_boundaryCoord_ne_zero d i
  have hUμ : σ'.U / d.boundaryProd ∈ adicCompletion w d.R.toSubring := by
    have e : σ'.U / d.boundaryProd = σ'.U / β' * (β' / rc.sig hl / d.boundaryProd) * rc.sig hl := by field_simp
    rw [e]
    exact Hs.mul_mem (Hs.mul_mem hUβ hβs) (hR' _ (hsigR ⟨hl, rfl⟩))
  have hδμ : rc.δ₀ / ∏ i, ((d.x i : d.R) : Ω) ∈ adicCompletion w d.R.toSubring := by
    show rc.δ₀ / d.boundaryProd ∈ _
    rcases hUδ with ⟨_, h⟩ | ⟨_, h⟩
    · have : rc.δ₀ = -σ'.U := by rw [h, neg_neg]
      rw [this, neg_div]; exact Hs.neg_mem hUμ
    · have hU1' : w (1 + σ'.U) = 1 := Valuation.map_one_add_of_lt w σ'.hU
      have hinv := inv_mem_adicCompletion w (regularLocalChartData_inv_mem_of_valuation_eq_one d) (Hs.add_mem Hs.one_mem hU'H) hU1'
      have hU10 : 1 + σ'.U ≠ 0 := fun h0 => by rw [h0, map_zero] at hU1'; exact zero_ne_one hU1'
      have : rc.δ₀ / d.boundaryProd = -(σ'.U / d.boundaryProd) * (1 + σ'.U)⁻¹ := by
        rw [h] at hU10 ⊢
        field_simp
        ring
      rw [this]; exact Hs.mul_mem (Hs.neg_mem hUμ) hinv
  intro g
  exact mem_monomialFractionClosure_of_valuationHasSum d A₀ hA hc (fun i => rc.DDw i g) (fun i => hSpHD (hDDH g i)) rc.δ₀ hδD hδμ (rc.sig g) (hsigS g)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open scoped NNReal IntermediateField
open Polynomial

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
namespace ExchangeStepMonomialClosure
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ClosedBallIdeal

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

theorem mem_adicCompletion_of_tendsto_series {κ' : Subfield Ω} {N : ℕ} {τ : Fin N → Ω} (d : RegularLocalChartData p w κ' τ) (e : ℕ → Ω)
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

theorem tail_div_boundaryProd_pow_mem_adicCompletion {κ' : Subfield Ω} {N : ℕ} {τ : Fin N → Ω} (d : RegularLocalChartData p w κ' τ) (a : ℕ → Ω)
    (ha : ∀ i, a i ∈ adicCompletion w d.R.toSubring) (ε : Ω) (hεμ : ε / d.boundaryProd ∈ adicCompletion w d.R.toSubring) (s : Ω)
    (hs : ValuationHasSum w (fun i => a i * ε ^ i) s) (J : ℕ) :
    (s - ∑ i ∈ Finset.range J, a i * ε ^ i) / d.boundaryProd ^ J ∈ adicCompletion w d.R.toSubring := by
  have hμ0 : d.boundaryProd ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => regularLocalChartData_boundaryCoord_ne_zero d i
  have hwμ : 0 < w d.boundaryProd := (Valuation.pos_iff w).2 hμ0
  let H := completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d)
  set g : ℕ → Ω := fun J => ∑ i ∈ Finset.range J, a i * ε ^ i with hg
  refine mem_adicCompletion_of_tendsto_series d (fun k => a (J + k) * (ε / d.boundaryProd) ^ (J + k))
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

theorem geom_sum₂_div_mem (H : Subring Ω) {X Y μ : Ω} (hX : X ∈ H) (hY : Y ∈ H) (hXμ : X / μ ∈ H) (hYμ : Y / μ ∈ H)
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

end ExchangeStepMonomialClosure
end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open scoped NNReal IntermediateField
open Polynomial

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable {p : ℕ} [Fact p.Prime]

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeStepMonomialClosure Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ClosedBallIdeal in
theorem exchangeIncrementMemClosure : ExchangeIncrementMemClosure.{u} p := by
  intro Ω _ _ _ w hc κ₀ K₀ n r₀ d₀ ψ hψ hE σ σ' rc hrel κ N τ d A₀ β' hA hM1' hM3' hNPh hSpHD hmonoSp hT1D
  have hrel' : IsExchangeStepFull p w σ σ' rc := hrel
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hH, hlet⟩ := hrel'
  obtain ⟨ha', hhdef, hh0, hsigS, hTS, hδh, _, _, _, hU1, hU2, hsigR, _, _, _, ⟨hl, hlh, hmh⟩⟩ := hlet
  have hw := regularLocalChartData_valuation_le_one d
  let Hs := completionSubring w d.R.toSubring hw
  have hSpH : ∀ f ∈ adicCompletion w rc.Sp.ambientSubring, f ∈ adicCompletion w d.R.toSubring := fun f hf => (hSpHD hf).1
  have hR' : ∀ f ∈ σ'.ch.ambientSubring, f ∈ adicCompletion w d.R.toSubring :=
    fun f hf => hM1'.1 (mem_adicCompletion_of_mem w _ (mem_of_mem_chart_ambientSubring hf))
  have hDDH : ∀ (g : rc.Sp.ambientSubring) i, rc.DDw i g ∈ adicCompletion w rc.Sp.ambientSubring :=
    fun g i => hH.2.2.1 i g (mem_adicCompletion_of_mem w _ g.2)
  have hDD0 : ∀ g : rc.Sp.ambientSubring, rc.DDw 0 g = g := fun g => hH.1 g (mem_adicCompletion_of_mem w _ g.2)
  have hhH : w rc.h ≤ 1 := by
    rw [hhdef]; exact valuation_le_one_of_mem_adicCompletion w _ hw (hSpH _ (hH.2.2.1 1 _ (mem_adicCompletion_of_mem w _ ha')))
  have hδ1 : w rc.δ₀ < 1 := hδh.trans_le hhH
  have hsigh : w (rc.sig hl) = w rc.h := by
    have hb := valuation_sub_apply_zero_le w (hsigS hl) (w rc.δ₀) (fun i hi => by
      rw [map_mul, map_pow]
      calc w (rc.DDw i hl) * w rc.δ₀ ^ i ≤ 1 * w rc.δ₀ ^ 1 := by
            refine mul_le_mul' (valuation_le_one_of_mem_adicCompletion w _ hw (hSpH _ (hDDH hl i))) ?_
            exact pow_le_pow_of_le_one zero_le hδ1.le hi
        _ = w rc.δ₀ := by simp)
    simp only [pow_zero, mul_one, hDD0] at hb
    rw [← hlh]
    exact w.map_eq_of_sub_lt (hb.trans_lt (by rw [hlh]; exact hδh))
  have hsig0 : rc.sig hl ≠ 0 := by
    intro h0; rw [h0, map_zero] at hsigh; exact hh0 ((map_eq_zero w).mp hsigh.symm)
  have hsigwc : rc.sig rc.wc = rc.wc + rc.DDw 1 rc.wc * rc.δ₀ := by
    refine valuationHasSum_unique w (hsigS rc.wc) (valuationHasSum_of_eventually_eq w 2 fun M hM => ?_)
    induction M, hM using Nat.le_induction with
    | base => simp [Finset.sum_range_succ, hDD0]
    | succ M hM ih => rw [Finset.sum_range_succ, ih, hH.2.2.2.2.2.2 M hM, zero_mul, add_zero]
  have hU'H : σ'.U ∈ adicCompletion w d.R.toSubring := hM1'.1 (mem_adicCompletion_of_mem w _ (U_mem_centerRing σ'.toUniformizationState))
  have h1δ : w (1 + rc.δ₀) = 1 := Valuation.map_one_add_of_lt w hδ1
  have h1δ0 : 1 + rc.δ₀ ≠ 0 := fun h0 => by rw [h0, map_zero] at h1δ; exact zero_ne_one h1δ
  have hUδ : (rc.wlog = false ∧ σ'.U = -rc.δ₀) ∨ (rc.wlog = true ∧ σ'.U = -rc.δ₀ / (1 + rc.δ₀)) := by
    have hD1 := hH.2.2.2.2.2.1
    cases hwl : rc.wlog with
    | false =>
      left; refine ⟨rfl, ?_⟩
      rw [hU1 hwl, hsigwc, hD1, hwl]; simp
    | true =>
      right; refine ⟨rfl, ?_⟩
      obtain ⟨i, hi⟩ : ∃ i, (rc.wc : Ω) = rc.Sp.boundary p w i := by
        rcases hH.2.2.2.1 with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · rw [hwl] at h; exact absurd h (by decide)
      have hwc0 : (rc.wc : Ω) ≠ 0 := by rw [hi]; exact boundary_ne_zero rc.Sp i
      rw [hU2 hwl, hsigwc, hD1, hwl]
      simp only [if_true]
      field_simp
      ring
  have hwU : w σ'.U = w rc.δ₀ := by
    rcases hUδ with ⟨_, h⟩ | ⟨_, h⟩
    · rw [h, Valuation.map_neg]
    · rw [h, map_div₀, Valuation.map_neg, h1δ, div_one]
  obtain ⟨hβm, hβw, hUβ⟩ := hM3'
  have hβ0 : β' ≠ 0 := ne_zero_of_isMonomialInCompletion w _ _ (regularLocalChartData_boundaryCoord_ne_zero d) hβm
  have hβs : β' / rc.sig hl / d.boundaryProd ∈ adicCompletion w d.R.toSubring :=
    (hNPh (β', rc.sig hl) ⟨hl, hlh, rfl⟩ hsig0).2 (by
      show w β' < w (rc.sig hl)
      rw [hβw, hwU, hsigh]; exact hδh)
  have hμ0 : d.boundaryProd ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => regularLocalChartData_boundaryCoord_ne_zero d i
  have hx0 := regularLocalChartData_boundaryCoord_ne_zero d
  have hμR : d.boundaryProd ∈ d.R.toSubring := Subring.prod_mem _ fun i _ => regularLocalChartData_boundaryCoord_mem d i
  obtain ⟨Ds, hDs, -⟩ := existsSubringClosure p Ω w hc κ τ d A₀ hA
  have hDs' : ∀ z, z ∈ Ds ↔ z ∈ monomialFractionClosure w (A₀ : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) := by
    intro z; rw [← hDs]; rfl
  have hQ := divMonomialMemClosure p Ω w hc κ τ d A₀ hA
  set σh := rc.sig hl with hσhdef
  have hσhH : σh ∈ adicCompletion w d.R.toSubring := hR' _ (hsigR ⟨hl, rfl⟩)
  have hσhM : IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) σh := isMonomialInCompletion_of_isMonomialInChart σ'.ch _ hw _ hx0 hR' hM1'.2 hmh
  have hUμs : σ'.U / (d.boundaryProd * σh) ∈ adicCompletion w d.R.toSubring := by
    have e : σ'.U / (d.boundaryProd * σh) = σ'.U / β' * (β' / σh / d.boundaryProd) := by field_simp
    rw [e]; exact Hs.mul_mem hUβ hβs
  have hδμs : rc.δ₀ / (d.boundaryProd * σh) ∈ adicCompletion w d.R.toSubring := by
    rcases hUδ with ⟨_, h⟩ | ⟨_, h⟩
    · have : rc.δ₀ = -σ'.U := by rw [h, neg_neg]
      rw [this, neg_div]; exact Hs.neg_mem hUμs
    · have hU1' : w (1 + σ'.U) = 1 := Valuation.map_one_add_of_lt w σ'.hU
      have hinv := inv_mem_adicCompletion w (regularLocalChartData_inv_mem_of_valuation_eq_one d) (Hs.add_mem Hs.one_mem hU'H) hU1'
      have hU10 : 1 + σ'.U ≠ 0 := fun h0 => by rw [h0, map_zero] at hU1'; exact zero_ne_one hU1'
      have : rc.δ₀ / (d.boundaryProd * σh) = -(σ'.U / (d.boundaryProd * σh)) * (1 + σ'.U)⁻¹ := by
        rw [h] at hU10 ⊢
        field_simp
        ring
      rw [this]; exact Hs.mul_mem (Hs.neg_mem hUμs) hinv
  set ε₂ := rc.δ₀ / (d.boundaryProd * σh) with hε₂
  have hδeq : rc.δ₀ = d.boundaryProd * σh * ε₂ := by rw [hε₂]; field_simp
  have hwμσ : 0 < w (d.boundaryProd * σh) := (Valuation.pos_iff w).2 (mul_ne_zero hμ0 hsig0)
  have hF1 : (σh - hl) / (d.boundaryProd * σh) ∈ adicCompletion w d.R.toSubring := by
    refine mem_adicCompletion_of_tendsto_series d (fun k => rc.DDw (k + 1) hl * σh ^ k * ε₂ ^ (k + 1))
      (fun k => Hs.mul_mem (Hs.mul_mem (hSpH _ (hDDH hl _)) (Hs.pow_mem hσhH _)) (Hs.pow_mem hδμs _)) _ ?_
    have hsum : ∀ M, ∑ k ∈ Finset.range M, d.boundaryProd ^ k * (rc.DDw (k + 1) hl * σh ^ k * ε₂ ^ (k + 1)) =
        (∑ i ∈ Finset.range (M + 1), rc.DDw i hl * rc.δ₀ ^ i - hl) / (d.boundaryProd * σh) := by
      intro M
      rw [Finset.sum_range_succ', pow_zero, mul_one, hDD0, add_sub_cancel_right, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hδeq]; field_simp; ring
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hsigS hl _ (mul_pos hε hwμσ)
    refine ⟨N₀, fun M hM => ?_⟩
    rw [hsum M]
    have e2 : (σh - hl) / (d.boundaryProd * σh) - (∑ i ∈ Finset.range (M + 1), rc.DDw i hl * rc.δ₀ ^ i - hl) / (d.boundaryProd * σh) =
        (σh - ∑ i ∈ Finset.range (M + 1), rc.DDw i hl * rc.δ₀ ^ i) / (d.boundaryProd * σh) := by ring
    rw [e2, map_div₀, div_lt_iff₀ hwμσ]
    exact hN₀ (M + 1) (by omega)
  obtain ⟨hinvF, hneF⟩ := inv_one_add_mul_mem_adicCompletion w _ hw (regularLocalChartData_inv_mem_of_valuation_eq_one d) (Hs.neg_mem hF1) ⟨d.boundaryProd, hμR⟩ (regularLocalChartData_valuation_prod_lt_one d)
  set a' := (rc.a - rc.c ^ p ^ rc.j) / rc.b ^ p ^ rc.j with ha'def
  set T₁ := (σ.U - rc.c) / rc.b with hT1def
  have hl0 : (hl : Ω) ≠ 0 := by rw [hlh]; exact hh0
  have hhσ : (hl : Ω) = (1 + d.boundaryProd * -((σh - hl) / (d.boundaryProd * σh))) * σh := by field_simp; ring
  have hu : (1 + d.boundaryProd * -((σh - hl) / (d.boundaryProd * σh))) = hl / σh := by rw [eq_div_iff hsig0]; exact hhσ.symm
  have hhM : IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) (hl : Ω) := by
    rw [hhσ]
    exact isMonomialInCompletion_unit_mul w _ hw _ hσhM (Hs.add_mem Hs.one_mem (Hs.mul_mem (mem_adicCompletion_of_mem w _ hμR) (Hs.neg_mem hF1))) hneF hinvF
  set X := rc.δ₀ / (hl : Ω) with hXdef
  have hXμ : X / d.boundaryProd ∈ adicCompletion w d.R.toSubring := by
    have e : X / d.boundaryProd = ε₂ * (1 + d.boundaryProd * -((σh - hl) / (d.boundaryProd * σh)))⁻¹ := by
      rw [hu, inv_div, hXdef, hε₂]; field_simp
    rw [e]; exact Hs.mul_mem hδμs hinvF
  let e : ℕ → Ω := fun i => if i = 0 then 0 else if i = 1 then 1 else rc.DDw i a' * (hl : Ω) ^ (i - 2)
  have hDDa : ∀ i, rc.DDw i a' ∈ adicCompletion w rc.Sp.ambientSubring := fun i => hH.2.2.1 i a' (mem_adicCompletion_of_mem w _ ha')
  have hlD : (hl : Ω) ∈ Ds := (hDs' _).mpr (hSpHD (mem_adicCompletion_of_mem w _ hl.2))
  have heH : ∀ i, e i ∈ adicCompletion w d.R.toSubring := by
    intro i; simp only [e]; split_ifs
    · exact Hs.zero_mem
    · exact Hs.one_mem
    · exact Hs.mul_mem (hSpH _ (hDDa i)) (Hs.pow_mem (hSpH _ (mem_adicCompletion_of_mem w _ hl.2)) _)
  have heD : ∀ i, e i ∈ Ds := by
    intro i; simp only [e]; split_ifs
    · exact Ds.zero_mem
    · exact Ds.one_mem
    · exact Ds.mul_mem ((hDs' _).mpr (hSpHD (hDDa i))) (Ds.pow_mem hlD _)
  have hDa0 : rc.DDw 0 a' = a' := hH.1 a' (mem_adicCompletion_of_mem w _ ha')
  have hterm : ∀ i, e i * X ^ i = (if i = 0 then 0 else rc.DDw i a' * rc.δ₀ ^ i) / (hl : Ω) ^ 2 := by
    intro i
    rcases Nat.lt_or_ge i 2 with hi | hi
    · interval_cases i
      · simp [e]
      · simp only [e, hXdef, if_true, one_ne_zero, if_false]
        rw [← hhdef, ← hlh]
        field_simp
    · obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
      have h1 : e (m + 2) = rc.DDw (m + 2) a' * (hl : Ω) ^ m := by simp [e]
      rw [h1, if_neg (by omega), hXdef, div_pow, show (hl : Ω) ^ (m + 2) = hl ^ m * hl ^ 2 from pow_add _ m 2]
      field_simp
  set Γ := (T₁ ^ p ^ rc.j - a') / (hl : Ω) ^ 2 with hΓdef
  have hl2 : (hl : Ω) ^ 2 ≠ 0 := pow_ne_zero _ hl0
  have hpart : ∀ M, 1 ≤ M → ∑ i ∈ Finset.range M, e i * X ^ i =
      (∑ i ∈ Finset.range M, rc.DDw i a' * rc.δ₀ ^ i - a') / (hl : Ω) ^ 2 := by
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
    have e2 : (T₁ ^ p ^ rc.j - a') / (hl : Ω) ^ 2 - (∑ i ∈ Finset.range M, rc.DDw i a' * rc.δ₀ ^ i - a') / (hl : Ω) ^ 2
        = (T₁ ^ p ^ rc.j - ∑ i ∈ Finset.range M, rc.DDw i a' * rc.δ₀ ^ i) / (hl : Ω) ^ 2 := by ring
    rw [e2, map_div₀, div_lt_iff₀ ((Valuation.pos_iff w).2 hl2)]
    exact hN₀ M (le_of_max_le_left hM)
  have htail := tail_div_boundaryProd_pow_mem_adicCompletion d e heH X hXμ Γ hΓS
  have hΓH : Γ ∈ adicCompletion w d.R.toSubring := by simpa using htail 0
  have hT1D' : T₁ ∈ Ds := (hDs' _).mpr hT1D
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
          exact Hs.mul_mem (Hs.mul_mem (heH i) (geom_sum₂_div_mem Hs hXH hYH hXμ hYμ hi2)) hXY
  have hXD : X ∈ monomialFractionClosure w (A₀ : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) :=
    closureIsAdicallyClosed p Ω w hc κ τ d A₀ hA X Y hXH (fun k => (hDs' _).mp (hY k).1) (fun k => (hY k).2.2)
  have hδX : rc.δ₀ = X * hl := by rw [hXdef]; field_simp
  rw [hδX]
  exact (hDs' _).mp (Ds.mul_mem ((hDs' _).mpr hXD) hlD)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open scoped NNReal IntermediateField
open Polynomial

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
namespace ExchangeStepMonomialClosure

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

end ExchangeStepMonomialClosure
end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open scoped NNReal IntermediateField
open Polynomial

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
namespace ExchangeStepMonomialClosure
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ClosedBallIdeal

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem isMonomialInCompletion_of_isExchangeStepFull (σ σ' : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState) (hrel : IsExchangeStepFull p w σ σ' rc)
    {κ : Subfield Ω} {N : ℕ} {τ : Fin N → Ω} (d : RegularLocalChartData p w κ τ) (hM1' : RefinesStateBoundary d σ'.toUniformizationState) :
    ∀ g, IsMonomialInChart p w rc.Sp g → IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) g := by
  obtain ⟨_, _, hSpSub, _, _, _, _, _, _, _, _, _, _, _, hH, hlet⟩ := hrel
  obtain ⟨_, _, _, hsigS, _, _, _, _, _, _, hU2, _, _, _, hmsig, _⟩ := hlet
  have hw := regularLocalChartData_valuation_le_one d
  have hx0 := regularLocalChartData_boundaryCoord_ne_zero d
  let Hs := completionSubring w d.R.toSubring hw
  have hR' : ∀ f ∈ σ'.ch.ambientSubring, f ∈ adicCompletion w d.R.toSubring :=
    fun f hf => hM1'.1 (mem_adicCompletion_of_mem w _ (mem_of_mem_chart_ambientSubring hf))
  have hmonoIn : ∀ {g : Ω}, IsMonomialInChart p w σ'.ch g → IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) g :=
    fun hg => isMonomialInCompletion_of_isMonomialInChart σ'.ch _ hw _ hx0 hR' hM1'.2 hg
  have hSpH : ∀ f ∈ rc.Sp.ambientSubring, f ∈ adicCompletion w d.R.toSubring := fun f hf => hM1'.1 (hSpSub hf)
  have hDD0 : ∀ g : rc.Sp.ambientSubring, rc.DDw 0 g = g := fun g => hH.1 g (mem_adicCompletion_of_mem w _ g.2)
  have hbd : ∀ i, IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) (rc.Sp.boundary p w i) := by
    intro i
    let g : rc.Sp.ambientSubring := ⟨rc.Sp.boundary p w i, boundary_mem_ambientSubring rc.Sp i⟩
    have hm := hmonoIn (hmsig g (Or.inl ⟨i, rfl⟩))
    by_cases hi : rc.Sp.boundary p w i = (rc.wc : Ω)
    · have hgwc : g = rc.wc := Subtype.ext hi
      cases hwl : rc.wlog with
      | false =>
        exfalso
        rcases hH.2.2.2.1 with ⟨h, _⟩ | ⟨_, ⟨k, hk⟩ | ⟨k, hk⟩⟩
        · rw [hwl] at h; exact absurd h (by decide)
        · exact boundary_ne_param rc.Sp i k (hi.trans hk)
        · exact boundary_ne_residueCoord rc.Sp i k (hi.trans hk)
      | true =>
        rw [hgwc] at hm
        have hs0 : rc.sig rc.wc ≠ 0 := ne_zero_of_isMonomialInCompletion w _ _ hx0 hm
        have hU'H : σ'.U ∈ adicCompletion w d.R.toSubring := hM1'.1 (mem_adicCompletion_of_mem w _ (U_mem_centerRing σ'.toUniformizationState))
        have hU1' : w (1 + σ'.U) = 1 := Valuation.map_one_add_of_lt w σ'.hU
        have hU10 : 1 + σ'.U ≠ 0 := fun h0 => by rw [h0, map_zero] at hU1'; exact zero_ne_one hU1'
        have heq : rc.Sp.boundary p w i = (1 + σ'.U) * rc.sig rc.wc := by
          rw [hU2 hwl, hi]; field_simp; ring
        rw [heq]
        exact isMonomialInCompletion_unit_mul w _ hw _ hm (Hs.add_mem Hs.one_mem hU'H) hU10 (inv_mem_adicCompletion w (regularLocalChartData_inv_mem_of_valuation_eq_one d) (Hs.add_mem Hs.one_mem hU'H) hU1')
    · have hsg : rc.sig g = g := by
        refine valuationHasSum_unique w (hsigS g) (valuationHasSum_of_eventually_eq w 1 fun M hM => ?_)
        induction M, hM using Nat.le_induction with
        | base => simp [hDD0]
        | succ M hM ih =>
          rw [Finset.sum_range_succ, ih, hH.2.2.2.2.1 M hM (g : Ω) hi (Or.inl ⟨i, rfl⟩), zero_mul, add_zero]
      rw [hsg] at hm; exact hm
  exact fun g hg => isMonomialInCompletion_of_isMonomialInChart rc.Sp _ hw _ hx0 hSpH hbd hg

end ExchangeStepMonomialClosure

variable {p : ℕ} [Fact p.Prime]

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeStepMonomialClosure Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ClosedBallIdeal in
theorem descent_isExchangeStepFull_of_exchangeMapMemClosure (hSig : ExchangeMapMemClosure.{u} p) :
    ChartedClosureStableUnderStepKind.{u} p (@fun _ _ _ w _ _ _ _ _ _ σ σ' rc => IsExchangeStepFull p w σ σ' rc) := by
  intro Ω _ _ _ w hc κ₀ K₀ n r₀ d₀ ψ hψ hE σ σ' rc hrel κ N τ d A₀ β β' βb hA hM1σ hM1' hM3 hM3' _ hNP hD
  have hrel' : IsExchangeStepFull p w σ σ' rc := hrel
  have hmonoSp0 := isMonomialInCompletion_of_isExchangeStepFull σ σ' rc hrel' d hM1'
  have hsig := hSig Ω w hc κ₀ K₀ n r₀ d₀ ψ hψ hE σ σ' rc hrel' κ N τ d A₀ β' hA hM1' hM3'
  obtain ⟨hk, hcU, hSpSub, href, _, _, _, _, _, hb0, hbw, _, ⟨hcm, -⟩, ⟨hbm, -⟩, hHasse, hlet⟩ := hrel'
  obtain ⟨_, _, _, _, _, _, _, _, _, hU1, hU2, _, hT1, hDen, hmsig, _⟩ := hlet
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
  have hR' : ∀ f ∈ σ'.ch.ambientSubring, f ∈ adicCompletion w d.R.toSubring :=
    fun f hf => hM1'.1 (mem_adicCompletion_of_mem w _ (mem_of_mem_chart_ambientSubring hf))
  have hmonoIn : ∀ {g : Ω}, IsMonomialInChart p w σ'.ch g → IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) g :=
    fun hg => isMonomialInCompletion_of_isMonomialInChart σ'.ch _ hw _ hx0 hR' hM1'.2 hg
  have hSpH : ∀ f ∈ rc.Sp.ambientSubring, f ∈ adicCompletion w d.R.toSubring := fun f hf => hM1'.1 (hSpSub hf)
  have hmonoSp : ∀ g, IsMonomialInChart p w rc.Sp g → IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) g :=
    hmonoSp0
  have hbdM : ∀ i, IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) (rc.Sp.boundary p w i) :=
    fun i => hmonoSp _ (isMonomialInChart_boundary rc.Sp i)
  obtain ⟨⟨-, ⟨s, b, hsA, hbA, hbm', hBle, hloc⟩, -⟩, -⟩ := href
  have hSph : ∀ g : σ.l, g ∈ rc.Sp.S → (g : Ω) ∈ adicCompletion w d.R.toSubring :=
    fun g hg => hSpH _ (Subalgebra.mem_map.mpr ⟨g, hg, rfl⟩)
  have hbM : IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) (b : Ω) := hmonoSp _ ⟨b, rfl, hbm'⟩
  have hb0' : b ≠ 0 := fun h0 => ne_zero_of_isMonomialInCompletion w _ _ hx0 hbM (by rw [h0]; rfl)
  have hBD : ∀ z : σ.l, z ∈ σ.ch.B → (z : Ω) ∈ Ds := by
    intro z hz
    have hzS : z ∈ σ.ch.S := (σ.ch.loc z).mpr ⟨z, hz, 1, σ.ch.B.one_mem, map_one _, (div_one z).symm⟩
    exact (hDs' _).mpr (hD.1 (Subalgebra.mem_map.mpr ⟨z, hzS, rfl⟩))
  have hBn : ∀ g : σ.l, g ∈ σ.ch.B ⊔ Algebra.adjoin σ.κ ((fun a => a / b) '' (s : Set σ.l)) → (g : Ω) ∈ Ds := by
    intro g hg
    obtain ⟨k, hk⟩ := exists_mul_pow_mem_of_mem_sup_adjoin_div σ.ch.B hb0' s hsA hg hbA
    have hgS : g ∈ rc.Sp.S := (hloc g).mpr ⟨g, hg, 1, Subalgebra.one_mem _, map_one _, (div_one g).symm⟩
    have he : (g : Ω) = ((g * b ^ k : σ.l) : Ω) / (b : Ω) ^ k := by
      show (g : Ω) = σ.l.val (g * b ^ k) / σ.l.val b ^ k
      rw [map_mul, map_pow]
      show (g : Ω) = (g : Ω) * (b : Ω) ^ k / (b : Ω) ^ k
      rw [mul_div_assoc, div_self (pow_ne_zero _ (fun h => hb0' (Subtype.ext h))), mul_one]
    rw [he]
    refine hQs _ _ (hBD _ hk) ?_ (isMonomialInCompletion_pow w _ hw _ hx0 hbM k) ?_
    · have := hBD _ (σ.ch.B.pow_mem hbA k)
      have e2 : ((b ^ k : σ.l) : Ω) = (b : Ω) ^ k := map_pow σ.l.val b k
      rw [e2] at this; exact this
    · rw [← he]; exact hSph _ hgS
  have hSpD : ∀ f ∈ rc.Sp.ambientSubring, f ∈ Ds := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := Subalgebra.mem_map.mp hf
    exact mem_of_mem_localization_of_div_mem w d.R.toSubring _ rc.Sp.S _ hloc (Ds : Set Ω) hSph hBn hQs g hg
  have hSpD' : (rc.Sp.ambientSubring : Set Ω) ⊆ monomialFractionClosure w (A₀ : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) :=
    fun f hf => (hDs' _).mp (hSpD f hf)
  have hSpHD : adicCompletion w rc.Sp.ambientSubring ⊆ monomialFractionClosure w (A₀ : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) := by
    refine adicCompletion_ambientSubring_subset_monomialFractionClosure rc.Sp d _ hSpD' (fun i h => ?_) (fun i h => ?_)
    · have := (hNP (rc.Sp.boundary p w i, 1) (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))) one_ne_zero).2 (by simpa using h)
      simpa [RegularLocalChartData.boundaryProd] using this
    · have := (hNP (((rc.Sp.y i : rc.Sp.S) : Ω), 1) (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)))) one_ne_zero).2
        (by simpa using h)
      simpa [RegularLocalChartData.boundaryProd] using this
  have hT1H : (σ.U - rc.c) / rc.b ∈ adicCompletion w d.R.toSubring := hR' _ hT1
  have hUH : σ.U ∈ adicCompletion w d.R.toSubring := hM1σ.1 (mem_adicCompletion_of_mem w _ (U_mem_centerRing σ.toUniformizationState))
  have hbT : rc.b * ((σ.U - rc.c) / rc.b) = σ.U - rc.c := by field_simp
  have hcbH : rc.c ∈ adicCompletion w d.R.toSubring ∧ rc.b ∈ adicCompletion w d.R.toSubring := by
    by_cases hc0 : rc.c = 0
    · have hU0 : σ.U ≠ 0 := by
        intro h0; rw [hc0, h0, sub_zero, map_zero] at hbw; exact hb0 ((map_eq_zero w).mp hbw)
      have hTw : w ((σ.U - rc.c) / rc.b) = 1 := by
        rw [map_div₀, ← hbw, div_self]; exact (w.ne_zero_iff).mpr hb0
      have hTi := inv_mem_adicCompletion w (regularLocalChartData_inv_mem_of_valuation_eq_one d) hT1H hTw
      refine ⟨by rw [hc0]; exact H.zero_mem, ?_⟩
      have : rc.b = σ.U * ((σ.U - rc.c) / rc.b)⁻¹ := by rw [hc0, sub_zero]; field_simp
      rw [this]; exact H.mul_mem hUH hTi
    · have hlt := hcU hc0
      have hbc : rc.b / rc.c / d.boundaryProd ∈ adicCompletion w d.R.toSubring :=
        (hNP (rc.b, rc.c) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨hk, Or.inl rfl⟩)))))))) hc0).2 (by rw [hbw]; exact hlt)
      have hμR : d.boundaryProd ∈ d.R.toSubring := Subring.prod_mem _ fun i _ => regularLocalChartData_boundaryCoord_mem d i
      have hμ0 : d.boundaryProd ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hx0 i
      obtain ⟨hinv, hne⟩ := inv_one_add_mul_mem_adicCompletion w _ hw (regularLocalChartData_inv_mem_of_valuation_eq_one d) (H.mul_mem hbc hT1H) ⟨d.boundaryProd, hμR⟩ (regularLocalChartData_valuation_prod_lt_one d)
      have hcU' : rc.c = σ.U * (1 + d.boundaryProd * (rc.b / rc.c / d.boundaryProd * ((σ.U - rc.c) / rc.b)))⁻¹ := by
        have e1 : 1 + d.boundaryProd * (rc.b / rc.c / d.boundaryProd * ((σ.U - rc.c) / rc.b)) = σ.U / rc.c := by
          field_simp; ring
        rw [e1]; field_simp
        have : σ.U ≠ 0 := by
          intro h0; rw [h0, zero_sub, Valuation.map_neg] at hlt; exact lt_irrefl _ hlt
        field_simp
      have hcH : rc.c ∈ adicCompletion w d.R.toSubring := by rw [hcU']; exact H.mul_mem hUH hinv
      refine ⟨hcH, ?_⟩
      have : rc.b = rc.b / rc.c / d.boundaryProd * d.boundaryProd * rc.c := by field_simp
      rw [this]; exact H.mul_mem (H.mul_mem hbc (mem_adicCompletion_of_mem w _ hμR)) hcH
  have hcD : rc.c ∈ Ds := by
    by_cases hc0 : rc.c = 0
    · rw [hc0]; exact Ds.zero_mem
    · exact (hDs' _).mpr (mem_monomialFractionClosure_of_isMonomialInChart rc.Sp d A₀ hA hc hSpD' hbdM (hcm.resolve_left hc0) hcbH.1)
  have hbD : rc.b ∈ Ds := (hDs' _).mpr (mem_monomialFractionClosure_of_isMonomialInChart rc.Sp d A₀ hA hc hSpD' hbdM hbm hcbH.2)
  have hT1D : (σ.U - rc.c) / rc.b ∈ Ds :=
    hQs _ _ (Ds.sub_mem ((hDs' _).mpr hD.2) hcD) hbD (hmonoSp _ hbm) hT1H
  have hsigD : ∀ g : rc.Sp.ambientSubring, rc.sig g ∈ Ds := fun g => (hDs' _).mpr (hsig (fun pr hpr => hNP pr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hk, Or.inr (Or.inl hpr)⟩))))))))) hSpHD hmonoSp
    ((hDs' _).mp hT1D) g)
  refine ⟨?_, ?_⟩
  · obtain ⟨s', b', hs', hb', ⟨bl, hbl, hblm⟩, hB'⟩ := hDen
    set T := Subring.closure ({x | ∃ g : rc.Sp.ambientSubring, (g : Ω) ∈ ((rc.Sp.B.map σ.l.val : Subalgebra σ.κ Ω) : Set Ω) ∧
      rc.sig g = x} ∪ {(σ.U - rc.c) / rc.b}) with hT
    have hTLeDs : T ≤ Ds := by
      refine Subring.closure_le.mpr ?_
      rintro z (⟨g, _, rfl⟩ | hz)
      · exact hsigD g
      · rw [Set.mem_singleton_iff.mp hz]; exact hT1D
    have hS'h : ∀ g : σ'.l, g ∈ σ'.ch.S → (g : Ω) ∈ adicCompletion w d.R.toSubring :=
      fun g hg => hR' _ (Subalgebra.mem_map.mpr ⟨g, hg, rfl⟩)
    have hb'M : IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) b' := hmonoIn ⟨bl, hbl, hblm⟩
    have hb'0 : b' ≠ 0 := fun h0 => ne_zero_of_isMonomialInCompletion w _ _ hx0 hb'M h0
    have hB'D : ∀ g : σ'.l, g ∈ σ'.ch.B → (g : Ω) ∈ Ds := by
      intro g hg
      have hgS : g ∈ σ'.ch.S := (σ'.ch.loc g).mpr ⟨g, hg, 1, σ'.ch.B.one_mem, map_one _, (div_one g).symm⟩
      have hgc : (g : Ω) ∈ Subring.closure ((T : Set Ω) ∪ (fun a => a / b') '' (s' : Set Ω)) :=
        Subring.closure_mono (Set.union_subset_union_left _ Subring.subset_closure)
          (hB' (Subalgebra.mem_map.mpr ⟨g, hg, rfl⟩))
      obtain ⟨k, hk⟩ := exists_mul_pow_mem_of_mem_closure_div T hb' hb'0 (fun a ha => hs' a ha) hgc
      have he : (g : Ω) = ((g : Ω) * b' ^ k) / b' ^ k := by
        rw [mul_div_assoc, div_self (pow_ne_zero _ hb'0), mul_one]
      rw [he]
      refine hQs _ _ (hTLeDs hk) (hTLeDs (T.pow_mem hb' k)) (isMonomialInCompletion_pow w _ hw _ hx0 hb'M k) ?_
      rw [← he]; exact hS'h _ hgS
    intro f hf
    obtain ⟨g, hg, rfl⟩ := Subalgebra.mem_map.mp hf
    exact (hDs' _).mp (mem_of_mem_localization_of_div_mem w d.R.toSubring _ σ'.ch.S σ'.ch.B σ'.ch.loc (Ds : Set Ω) hS'h hB'D hQs g hg)
  · show σ'.U ∈ _
    have hwcD : ((rc.wc : rc.Sp.ambientSubring) : Ω) ∈ Ds := hSpD _ rc.wc.2
    cases hwl : rc.wlog with
    | false =>
      rw [hU1 hwl]
      exact (hDs' _).mp (Ds.sub_mem hwcD (hsigD _))
    | true =>
      rw [hU2 hwl]
      obtain ⟨i, hi⟩ : ∃ i, (rc.wc : Ω) = rc.Sp.boundary p w i := by
        rcases hHasse.2.2.2.1 with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · rw [hwl] at h; exact absurd h (by decide)
      have hm : IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) (rc.sig rc.wc) :=
        hmonoIn (hmsig rc.wc (Or.inl ⟨i, hi⟩))
      have hU'H : σ'.U ∈ adicCompletion w d.R.toSubring := hM1'.1 (mem_adicCompletion_of_mem w _ (U_mem_centerRing σ'.toUniformizationState))
      have hqH : (rc.wc : Ω) / rc.sig rc.wc ∈ adicCompletion w d.R.toSubring := by
        have : (rc.wc : Ω) / rc.sig rc.wc = σ'.U + 1 := by rw [hU2 hwl]; ring
        rw [this]; exact H.add_mem hU'H H.one_mem
      exact (hDs' _).mp (Ds.sub_mem (hQs _ _ hwcD (hsigD _) hm hqH) Ds.one_mem)

theorem chartedClosureStableUnderStepKind_isExchangeStepFull :
    ChartedClosureStableUnderStepKind.{u} p (@fun _ _ _ w _ _ _ _ _ _ σ σ' rc => IsExchangeStepFull p w σ σ' rc) :=
  descent_isExchangeStepFull_of_exchangeMapMemClosure (exchangeMapMemClosure_of_exchangeIncrementMemClosure exchangeIncrementMemClosure)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
