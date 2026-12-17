import Foliation.Curves.LocalToGlobal.PointValuation
import Foliation.Curves.LocalToGlobal.ChartLocalization
import Foliation.Curves.Local.Derivations.CompletedAlgClosureOfValuation

universe u

namespace Foliation.Curves.LocalToGlobal

open Desingularization.LogRegularModels Local.Derivations

theorem expNegWithTop_negLog {t : ℝ} (ht : 0 ≤ t) : expNegWithTop (negLog t) = t := by
  classical
  unfold negLog
  by_cases h0 : t = 0
  · rw [if_pos h0, h0]; rfl
  · rw [if_neg h0, expNegWithTop_coe, neg_neg, Real.exp_log (lt_of_le_of_ne ht (Ne.symm h0))]

theorem negLog_ne_zero {t : ℝ} (ht : 0 < t) (h1 : t ≠ 1) : negLog t ≠ 0 := by
  classical
  unfold negLog
  rw [if_neg ht.ne']
  intro h
  have h' : -Real.log t = 0 := by exact_mod_cast h
  have : Real.log t = 0 := by linarith
  rcases Real.log_eq_zero.mp this with h2 | h2 | h2
  · exact ht.ne' h2
  · exact h1 h2
  · linarith

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem pt_v_algebraMap_eq_one (w : SeminormPoint k K) (c : k) (hc : c ≠ 0) : w.v (algebraMap k K c) = 1 := by
  have h1 := w.triv c
  have h2 := w.triv c⁻¹
  have hm := w.mul (algebraMap k K c) (w.R.algebraMap_mem c) (algebraMap k K c⁻¹) (w.R.algebraMap_mem c⁻¹)
  rw [← map_mul, mul_inv_cancel₀ hc, map_one, w.one] at hm
  nlinarith [w.nonneg (algebraMap k K c), w.nonneg (algebraMap k K c⁻¹)]

attribute [local instance] pt_isLocalRing

theorem residueNegLogAddValuation_algebraMap_eq_zero (w : SeminormPoint k K) (c : k) (hc : c ≠ 0) :
    residueNegLogAddValuation w (algebraMap k (IsLocalRing.ResidueField w.R) c) = 0 := by
  have : algebraMap k (IsLocalRing.ResidueField w.R) c = IsLocalRing.residue w.R (algebraMap k w.R c) := rfl
  rw [this, residueNegLogAddValuation_residue]
  show negLog (w.v (algebraMap k K c)) = 0
  rw [pt_v_algebraMap_eq_one w c hc, negLog_one]

theorem exists_residueNegLogAddValuation_ne_zero (w : SeminormPoint k K) (hnt : ∃ a ∈ w.R, w.v a ≠ 0 ∧ w.v a ≠ 1) :
    ∃ f : IsLocalRing.ResidueField w.R, f ≠ 0 ∧ residueNegLogAddValuation w f ≠ 0 := by
  obtain ⟨a, ha, h0, h1⟩ := hnt
  refine ⟨IsLocalRing.residue w.R ⟨a, ha⟩, ?_, ?_⟩
  · rw [Ne, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not,
      isUnit_iff_isUnitIn]
    by_contra hu
    exact h0 ((w.supp a ha).mpr hu)
  · rw [residueNegLogAddValuation_residue]
    exact negLog_ne_zero (lt_of_le_of_ne (w.nonneg a) (Ne.symm h0)) h1

theorem residueField_fg_of_localizationAt (w : SeminormPoint k K) (A₀ : Subalgebra k K) (hA : A₀.FG) (p : Ideal A₀) [hp : p.IsPrime]
    (hwR : w.R = Desingularization.LogRegularModels.localizationAt A₀ p) : (⊤ : IntermediateField k (IsLocalRing.ResidueField w.R)).FG := by
  classical
  obtain ⟨s, hs⟩ := hA
  let φ : K → IsLocalRing.ResidueField w.R := fun a => if h : a ∈ w.R then IsLocalRing.residue w.R ⟨a, h⟩ else 0
  refine ⟨s.image φ, ?_⟩
  set L := IntermediateField.adjoin k ((s.image φ : Finset _) : Set (IsLocalRing.ResidueField w.R)) with hL
  have hA0 : A₀ ≤ w.R := hwR ▸ le_localizationAt A₀ p
  have key : ∀ a ∈ A₀, ∀ h : a ∈ w.R, IsLocalRing.residue w.R ⟨a, h⟩ ∈ L := by
    intro a ha
    rw [← hs] at ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      intro h
      apply IntermediateField.subset_adjoin
      rw [Finset.coe_image]
      exact ⟨x, hx, by simp [φ, h]⟩
    | algebraMap c =>
      intro h
      have : IsLocalRing.residue w.R ⟨algebraMap k K c, h⟩ = algebraMap k _ c := rfl
      rw [this]; exact L.algebraMap_mem c
    | add x y hx hy ihx ihy =>
      intro h
      have hx' : x ∈ w.R := hA0 (hs ▸ hx)
      have hy' : y ∈ w.R := hA0 (hs ▸ hy)
      have : IsLocalRing.residue w.R ⟨x + y, h⟩ =
          IsLocalRing.residue w.R ⟨x, hx'⟩ + IsLocalRing.residue w.R ⟨y, hy'⟩ := by
        rw [← map_add]; rfl
      rw [this]; exact L.add_mem (ihx hx') (ihy hy')
    | mul x y hx hy ihx ihy =>
      intro h
      have hx' : x ∈ w.R := hA0 (hs ▸ hx)
      have hy' : y ∈ w.R := hA0 (hs ▸ hy)
      have : IsLocalRing.residue w.R ⟨x * y, h⟩ =
          IsLocalRing.residue w.R ⟨x, hx'⟩ * IsLocalRing.residue w.R ⟨y, hy'⟩ := by
        rw [← map_mul]; rfl
      rw [this]; exact L.mul_mem (ihx hx') (ihy hy')
  rw [eq_top_iff]
  intro y _
  obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective y
  have hz : (z : K) ∈ (Desingularization.LogRegularModels.localizationAt A₀ p : Set K) := hwR ▸ z.2
  rw [coe_localizationAt_eq_fractions] at hz
  obtain ⟨a, b, hb, he⟩ := hz
  have ha' : (a : K) ∈ w.R := hA0 a.2
  have hb' : (b : K) ∈ w.R := hA0 b.2
  have hbinv : (b : K)⁻¹ ∈ w.R := hwR ▸ inv_mem_localizationAt A₀ p b hb
  have hz' : z = ⟨a, ha'⟩ * ⟨(b : K)⁻¹, hbinv⟩ := Subtype.ext (by rw [he, div_eq_mul_inv]; rfl)
  have hbu : IsLocalRing.residue w.R ⟨b, hb'⟩ * IsLocalRing.residue w.R ⟨(b : K)⁻¹, hbinv⟩ = 1 := by
    rw [← map_mul, ← map_one (IsLocalRing.residue w.R)]
    congr 1
    exact Subtype.ext (mul_inv_cancel₀ (coe_ne_zero_of_not_mem_ideal b hb))
  rw [hz', map_mul, eq_inv_of_mul_eq_one_right hbu]
  exact L.mul_mem (key a a.2 ha') (L.inv_mem (key b b.2 hb'))

end Foliation.Curves.LocalToGlobal
