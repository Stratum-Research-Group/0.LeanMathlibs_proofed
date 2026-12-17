import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PushedValuationInduction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ChartRefinementMonomial
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace PushedValuationInduction
namespace ToricBallMoves
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def IsOneUnit (u : Ω) : Prop := ‖u - 1‖ < 1

theorem norm_eq_one_of_isOneUnit {u : Ω} (h : IsOneUnit u) : ‖u‖ = 1 := by
  have e : u = (u - 1) + 1 := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact ne_of_lt h), norm_one]
  exact max_eq_right h.le

theorem ne_zero_of_isOneUnit {u : Ω} (h : IsOneUnit u) : u ≠ 0 := by
  intro h0; have := norm_eq_one_of_isOneUnit h; rw [h0, norm_zero] at this; exact zero_ne_one this

theorem isOneUnit_mul {u v : Ω} (hu : IsOneUnit u) (hv : IsOneUnit v) : IsOneUnit (u * v) := by
  unfold IsOneUnit at *
  have e : u * v - 1 = u * (v - 1) + (u - 1) := by ring
  rw [e]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ hu)
  rw [norm_mul, norm_eq_one_of_isOneUnit hu, one_mul]; exact hv

theorem isOneUnit_inv {u : Ω} (hu : IsOneUnit u) : IsOneUnit u⁻¹ := by
  have hu0 := ne_zero_of_isOneUnit hu
  have hn := norm_eq_one_of_isOneUnit hu
  unfold IsOneUnit at *
  have e : u⁻¹ - 1 = -(u - 1) * u⁻¹ := by field_simp; ring
  rw [e, norm_mul, norm_neg, norm_inv, hn, inv_one, mul_one]; exact hu

theorem isOneUnit_one : IsOneUnit (1 : Ω) := by simp [IsOneUnit]

theorem isOneUnit_pow {u : Ω} (hu : IsOneUnit u) (n : ℕ) : IsOneUnit (u ^ n) := by
  induction n with
  | zero => simpa using (isOneUnit_one : IsOneUnit (1 : Ω))
  | succ n ih => rw [pow_succ]; exact isOneUnit_mul ih hu

theorem isOneUnit_prod {ι : Type*} (s : Finset ι) (f : ι → Ω) (h : ∀ i ∈ s, IsOneUnit (f i)) : IsOneUnit (∏ i ∈ s, f i) :=
  Finset.prod_induction f IsOneUnit (fun _ _ => isOneUnit_mul) isOneUnit_one h

theorem norm_sub_lt_iff_isOneUnit_div {f g : Ω} (hf : f ≠ 0) : ‖g - f‖ < ‖f‖ ↔ IsOneUnit (g / f) := by
  unfold IsOneUnit
  have e : g / f - 1 = (g - f) / f := by field_simp
  rw [e, norm_div, div_lt_one (norm_pos_iff.2 hf)]

theorem normValuation_lt_iff_norm_lt {a b : Ω} : normValuation Ω a < normValuation Ω b ↔ ‖a‖ < ‖b‖ := by
  show ‖a‖₊ < ‖b‖₊ ↔ _
  rw [← NNReal.coe_lt_coe, coe_nnnorm, coe_nnnorm]

theorem normValuation_lt_one_iff {a : Ω} : normValuation Ω a < 1 ↔ ‖a‖ < 1 := by
  show ‖a‖₊ < 1 ↔ _
  rw [← NNReal.coe_lt_coe, coe_nnnorm, NNReal.coe_one]

theorem norm_le_one_of_mem_ring {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {f : Ω} (hf : f ∈ C.R) : ‖f‖ ≤ 1 := by
  have h : ‖f‖₊ ≤ 1 := C.valuation_le_one hf
  rw [← coe_nnnorm]; exact_mod_cast h

theorem norm_sub_lt_of_isMonomial {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {π : C.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω}
    (hπ : IsInUnitBall (normValuation Ω) C.R C.x π) (f : C.R) (hf : C.IsMonomial (f : Ω)) : ‖π f - f‖ < ‖(f : Ω)‖ := by
  obtain ⟨γ, hγ, e, he, hw, a, hga⟩ := hf
  obtain ⟨gn, gd, hgd, hgn, hg⟩ : ∃ gn gd : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω), algebraMap k Ω gd.1 ≠ 0 ∧ algebraMap k Ω gn.1 ≠ 0 ∧
      algebraMap k Ω gd.1 * algebraMap k Ω γ = algebraMap k Ω gn.1 := by
    by_cases h : normValuation Ω (algebraMap k Ω γ) ≤ 1
    · exact ⟨⟨γ, h⟩, ⟨1, by simp⟩, by simp, by simpa using hγ, by simp⟩
    · have h' : normValuation Ω (algebraMap k Ω γ⁻¹) ≤ 1 := by
        rw [map_inv₀, map_inv₀]; exact inv_le_one_of_one_le₀ (not_le.1 h).le
      exact ⟨⟨1, by simp⟩, ⟨γ⁻¹, h'⟩, by simpa using hγ, by simp, by simp [hγ]⟩
  let cn : C.R := algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) C.R gn
  let cd : C.R := algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) C.R gd
  have pcn : π cn = algebraMap k Ω gn.1 := π.commutes gn
  have pcd : π cd = algebraMap k Ω gd.1 := π.commutes gd
  let pos : Fin C.r → ℕ := fun i => (a i).toNat
  let neg : Fin C.r → ℕ := fun i => (-a i).toNat
  let X : Fin C.r → C.R := fun i => ⟨C.x i, (C.x_mem i).1⟩
  let E : C.R := ⟨e, he⟩
  have hx0 : ∀ i, C.x i ≠ 0 := C.valIndep.1
  have hkey : algebraMap k Ω gd.1 * (f : Ω) * ∏ i, C.x i ^ neg i = algebraMap k Ω gn.1 * e * ∏ i, C.x i ^ pos i := by
    rw [hga, ← hg, mul_assoc, mul_assoc, mul_assoc, mul_assoc, mul_assoc, ← Finset.prod_mul_distrib]
    congr 3
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hx0 i)]
    congr 1
    have := Int.toNat_sub_toNat_neg (a i)
    simp only [pos, neg]; omega
  have hkeyR : cd * f * ∏ i, X i ^ neg i = cn * E * ∏ i, X i ^ pos i := by
    apply Subtype.ext
    push_cast
    exact hkey
  have hπk := congrArg π hkeyR
  simp only [map_mul, map_prod, map_pow, pcn, pcd] at hπk
  have hE1 : ‖e‖ = 1 := by
    have : ‖e‖₊ = 1 := hw
    rw [← coe_nnnorm, this, NNReal.coe_one]
  have he0 : e ≠ 0 := by intro h0; rw [h0, norm_zero] at hE1; exact zero_ne_one hE1
  have hX : ∀ i, IsOneUnit (π (X i) / C.x i) := fun i =>
    (norm_sub_lt_iff_isOneUnit_div (hx0 i)).1 (normValuation_lt_iff_norm_lt.1 (hπ.2 i (X i) rfl))
  have hE : IsOneUnit (π E / e) := (norm_sub_lt_iff_isOneUnit_div he0).1 (by rw [hE1]; exact normValuation_lt_one_iff.1 (hπ.1 E))
  have hf0 : (f : Ω) ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_mul] at hkey
    exact mul_ne_zero (mul_ne_zero hgn he0) (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hx0 i)) hkey.symm
  have hQ : (π f / f) * ∏ i, (π (X i) / C.x i) ^ neg i = (π E / e) * ∏ i, (π (X i) / C.x i) ^ pos i := by
    simp only [div_pow, Finset.prod_div_distrib]
    rw [div_mul_div_comm, div_mul_div_comm, ← mul_div_mul_left _ _ hgd, ← mul_assoc, ← mul_assoc, hπk, hkey,
      mul_assoc, mul_assoc, mul_div_mul_left _ _ hgn]
  have hN := isOneUnit_prod Finset.univ _ (fun i _ => isOneUnit_pow (hX i) (neg i))
  have hN0 := ne_zero_of_isOneUnit hN
  rw [norm_sub_lt_iff_isOneUnit_div hf0]
  have : π f / f = ((π E / e) * ∏ i, (π (X i) / C.x i) ^ pos i) * (∏ i, (π (X i) / C.x i) ^ neg i)⁻¹ := by
    rw [← hQ, mul_inv_cancel_right₀ hN0]
  rw [this]
  exact isOneUnit_mul (isOneUnit_mul hE (isOneUnit_prod Finset.univ _ (fun i _ => isOneUnit_pow (hX i) (pos i)))) (isOneUnit_inv hN)

theorem isCentredPoint_of_isInUnitBall {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {π : C.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω}
    (hπ : IsInUnitBall (normValuation Ω) C.R C.x π) : IsCentredPoint C.R C.x π := by
  refine ⟨fun f => ?_, fun i f hf => ?_⟩
  · have h1 : ‖π f - f‖ < 1 := normValuation_lt_one_iff.1 (hπ.1 f)
    have h2 : ‖(f : Ω)‖ ≤ 1 := norm_le_one_of_mem_ring C f.2
    have e : π f = (π f - f) + f := by ring
    have h3 : ‖π f‖ ≤ max ‖π f - f‖ ‖(f : Ω)‖ := by
      rw [e]; exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (by rw [← e])
    refine ⟨le_trans h3 (max_le h1.le h2), fun hlt => lt_of_le_of_lt h3 (max_lt h1 hlt)⟩
  · have h1 : ‖π f - f‖ < ‖C.x i‖ := normValuation_lt_iff_norm_lt.1 (hπ.2 i f hf)
    rw [← hf] at h1 ⊢
    have e : π f = (π f - f) + f := by ring
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_lt h1)]
    exact max_eq_right h1.le

theorem isInUnitBall_comp_inclusion {L : IntermediateField k Ω} {C C' : ValuationChart (normValuation Ω) L} (hLE : C.IsRefinedBy C')
    {π : C'.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω} (hπ : IsInUnitBall (normValuation Ω) C'.R C'.x π) :
    IsInUnitBall (normValuation Ω) C.R C.x (π.comp (Subalgebra.inclusion hLE.ring_le)) := by
  refine ⟨fun f => hπ.1 (Subalgebra.inclusion hLE.ring_le f), fun i f hf => ?_⟩
  have hm : C'.IsMonomial ((Subalgebra.inclusion hLE.ring_le f : C'.R) : Ω) := by
    show C'.IsMonomial (f : Ω); rw [hf]; exact hLE.2 i
  have h := norm_sub_lt_of_isMonomial C' hπ _ hm
  rw [normValuation_lt_iff_norm_lt, ← hf]
  exact h

def BallMoveExists {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) (A : FormalFlow L) (z : Ω) (Z : Set Ω) : Prop :=
  ∀ (zR : C.R), (zR : Ω) = z → ∀ π, IsInUnitBall (normValuation Ω) C.R C.x π → ∀ c : Ω, ‖c‖ < 1 →
    ∃ π', IsInUnitBall (normValuation Ω) C.R C.x π' ∧ IsFlowTranslate k Ω A zR c Z π π'

def BallMoveObstructed {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) (A : FormalFlow L) (z : Ω) (Z : Set Ω) : Prop :=
  ∃ S : Finset Ω, (∀ s ∈ S, ‖s‖ ≤ 1) ∧ ∀ (zR : C.R), (zR : Ω) = z → ∀ π, IsInUnitBall (normValuation Ω) C.R C.x π →
    ∀ c : Ω, ‖c‖ = 1 → (∀ s ∈ S, ‖c - s‖ = 1) → ¬ ∃ π', IsInUnitBall (normValuation Ω) C.R C.x π' ∧ IsFlowTranslate k Ω A zR c Z π π'

theorem ballMoveObstructed_of_isRefinedBy {L : IntermediateField k Ω} {C C' : ValuationChart (normValuation Ω) L} (hLE : C.IsRefinedBy C') (A : FormalFlow L) (z : Ω)
    (Z : Set Ω) (hSg : (A.Sg : Set Ω) ⊆ C.R) (hz : z ∈ C.R) (hB : BallMoveObstructed C A z Z) : BallMoveObstructed C' A z Z := by
  obtain ⟨S, hS, hB⟩ := hB
  refine ⟨S, hS, fun zR' hzR' π hπ c hc hcS => ?_⟩
  rintro ⟨π', hπ', hmv⟩
  refine hB ⟨z, hz⟩ rfl _ (isInUnitBall_comp_inclusion hLE hπ) c hc hcS ⟨_, isInUnitBall_comp_inclusion hLE hπ', ?_, ?_⟩
  · intro f hf; exact hmv.1 _ hf
  · intro f f' hf hff'
    obtain ⟨co, hco, hsum⟩ := hmv.2 f (Subalgebra.inclusion hLE.ring_le f') hf hff'
    have hmem : ∀ e, A.coeff e f ∈ C.R := fun e => hSg (A.Sg_co f e hf)
    refine ⟨fun e => ⟨A.coeff e f, hmem e⟩, fun e => rfl, ?_⟩
    have hz' : Subalgebra.inclusion hLE.ring_le ⟨z, hz⟩ = zR' := Subtype.ext hzR'.symm
    have hco' : ∀ e, Subalgebra.inclusion hLE.ring_le ⟨A.coeff e f, hmem e⟩ = co e := fun e => Subtype.ext (hco e).symm
    simp only [AlgHom.comp_apply, hz', hco']
    exact hsum

theorem ballMoveExists_of_isToricRefinement (hPt : PointsExtendToToricRefinement k Ω) {L : IntermediateField k Ω} {C C' : ValuationChart (normValuation Ω) L} (hT : IsToricRefinement C C')
    (A : FormalFlow L) (z : Ω) (Z : Set Ω) (hSg : (A.Sg : Set Ω) ⊆ C.R) (hz : z ∈ C.R) (hZ : Z ⊆ C.R)
    (hA : BallMoveExists C A z Z) : BallMoveExists C' A z Z := by
  have hLE : C.IsRefinedBy C' := hT.1
  intro zR' hzR' π hπ c hc
  obtain ⟨π₀, hπ₀, hmv⟩ := hA ⟨z, hz⟩ rfl _ (isInUnitBall_comp_inclusion hLE hπ) c hc
  obtain ⟨π'', -, hcomp, hball⟩ := hPt L C C' hLE.ring_le hT π₀ (isCentredPoint_of_isInUnitBall C hπ₀)
  have hext : ∀ f : C.R, π'' (Subalgebra.inclusion hLE.ring_le f) = π₀ f := fun f => by rw [← hcomp]; rfl
  refine ⟨π'', hball hπ₀, ?_, ?_⟩
  · intro f hf
    have h1 := hext ⟨f, hZ hf⟩
    have h2 : Subalgebra.inclusion hLE.ring_le ⟨(f : Ω), hZ hf⟩ = f := Subtype.ext rfl
    rw [h2] at h1
    rw [h1, hmv.1 _ hf, AlgHom.comp_apply, h2]
  · intro f f' hf hff'
    have hf'C : (f' : Ω) ∈ C.R := hSg (hff' ▸ hf)
    obtain ⟨co, hco, hsum⟩ := hmv.2 f ⟨f', hf'C⟩ hf hff'
    refine ⟨fun e => Subalgebra.inclusion hLE.ring_le (co e), hco, ?_⟩
    have hz' : Subalgebra.inclusion hLE.ring_le ⟨z, hz⟩ = zR' := Subtype.ext hzR'.symm
    have h1 := hext ⟨f', hf'C⟩
    have h2 : Subalgebra.inclusion hLE.ring_le ⟨(f' : Ω), hf'C⟩ = f' := Subtype.ext rfl
    rw [h2] at h1
    rw [h1]
    simp only [AlgHom.comp_apply, hz'] at hsum
    exact hsum

end ToricBallMoves
end PushedValuationInduction
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
