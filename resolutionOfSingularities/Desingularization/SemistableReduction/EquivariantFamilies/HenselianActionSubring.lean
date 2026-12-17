import Desingularization.SemistableReduction.EquivariantFamilies.ShiftActionRoot
open Set MvPolynomial IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.ShiftAction
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization Desingularization.AbsorbingWords.HahnSeriesApproximation

universe u

variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ]
  {K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {Ch : MonomialChart (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K} {j : Fin Ch.c} {r : ℝ≥0}
  {u : Desingularization.AbsorbingWords.RealHahnSeries κ} {e : Desingularization.AbsorbingWords.RealHahnSeries κ} {θ : Desingularization.AbsorbingWords.RealHahnSeries κ} {G : Polynomial (MvPolynomial Ch.CoordinateIndex k)}

def henselianActionSubring (Ch : MonomialChart (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) (j : Fin Ch.c) (r : ℝ≥0) (u e : Desingularization.AbsorbingWords.RealHahnSeries κ)
    (htriv : ∀ c : k, ‖algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c‖ ≤ 1) : Subring (Desingularization.AbsorbingWords.RealHahnSeries κ) where
  carrier := {x | ActsThroughHenselianFunction Ch j r u e x}
  zero_mem' := by simpa using ActsThroughHenselianFunction.algebraMap (Ch := Ch) (j := j) (r := r) (u := u) (e := e) 0 htriv
  one_mem' := by simpa using ActsThroughHenselianFunction.algebraMap (Ch := Ch) (j := j) (r := r) (u := u) (e := e) 1 htriv
  add_mem' := fun hx hy => ActsThroughHenselianFunction.add hx hy
  mul_mem' := fun hx hy => ActsThroughHenselianFunction.mul hx hy
  neg_mem' := fun hx => ActsThroughHenselianFunction.neg hx

section
variable (H : ShiftHypotheses Ch j r u) (he : e = 1 ∨ e = -1)
  (htriv : ∀ c : k, ‖algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c‖ ≤ 1) (hstd : Ch.IsStandardEtale θ G)
  (hS : Desingularization.HenselianFunctions.ExistsUniqueHenselSolution (ValuationIntegerPolynomialRing K u) (Desingularization.AbsorbingWords.RealHahnSeries κ) (maxIdealPolynomial K u))
include H he htriv hstd hS

theorem actsThroughHenselianFunction_of_mem_adjoin {x : Desingularization.AbsorbingWords.RealHahnSeries κ} (hx : x ∈ Algebra.adjoin k (insert θ (range Ch.coordinates))) :
    ActsThroughHenselianFunction Ch j r u e x := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨l, rfl⟩
    · exact ActsThroughHenselianFunction.root H he htriv hstd hS
    · exact ActsThroughHenselianFunction.coordinates H he l
  | algebraMap c => exact ActsThroughHenselianFunction.algebraMap c htriv
  | add x y _ _ hx hy => exact hx.add hy
  | mul x y _ _ hx hy => exact hx.mul hy

theorem actsThroughHenselianFunction_of_mem_localRing {x : Desingularization.AbsorbingWords.RealHahnSeries κ} (hx : x ∈ Ch.R) : ActsThroughHenselianFunction Ch j r u e x := by
  rw [hstd.2.2.2.2] at hx
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := hx
  have hn : ‖h‖ = 1 := by simpa [normValuation_apply] using congrArg (fun x : ℝ≥0 => (x : ℝ)) h1
  rw [div_eq_mul_inv]
  exact (actsThroughHenselianFunction_of_mem_adjoin H he htriv hstd hS hg).mul ((actsThroughHenselianFunction_of_mem_adjoin H he htriv hstd hS hh).inv_of_norm_eq_one hn)

theorem mem_closure_henselianActionSubring {f : Desingularization.AbsorbingWords.RealHahnSeries κ} (hf : f ∈ K ⊔ k⟮u⟯) :
    f ∈ Subfield.closure (henselianActionSubring Ch j r u e htriv : Set (Desingularization.AbsorbingWords.RealHahnSeries κ)) := by
  let S := Subfield.closure (henselianActionSubring Ch j r u e htriv : Set (Desingularization.AbsorbingWords.RealHahnSeries κ))
  have hS1 : ∀ x, ActsThroughHenselianFunction Ch j r u e x → x ∈ S := fun x hx => Subfield.subset_closure hx
  let E : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ) :=
    S.toIntermediateField fun c => hS1 _ (ActsThroughHenselianFunction.algebraMap c htriv)
  have hKE : K ≤ E := by
    intro f hf
    obtain ⟨B, hB, hR⟩ := Ch.aff
    obtain ⟨g, hg, h, hh, rfl⟩ := (hB.2.2 f).1 hf
    exact div_mem (hS1 _ (actsThroughHenselianFunction_of_mem_localRing H he htriv hstd hS (mem_localRing_of_mem_of_eq_centerSubalgebra Ch hR hg)))
      (hS1 _ (actsThroughHenselianFunction_of_mem_localRing H he htriv hstd hS (mem_localRing_of_mem_of_eq_centerSubalgebra Ch hR hh)))
  have huE : k⟮u⟯ ≤ E := adjoin_le_iff.2 fun x hx => by
    rw [mem_singleton_iff.1 hx]; exact hS1 _ (ActsThroughHenselianFunction.adjoined H he)
  exact (sup_le hKE huE) hf

end

theorem isPointOverValuation_val : IsPointOverValuation (valuationAdjoin K u) (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)).val :=
  isPointOverValuation_restrict_iff_norm_eq.2 fun _ => rfl

section
variable [CompleteSpace (Desingularization.AbsorbingWords.RealHahnSeries κ)] [IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ)]
  (hO : Desingularization.HenselianFunctions.HenselianFunctionOverconvergence.{u}) (hgp : ∃ s₀ : Fin 1 → Desingularization.AbsorbingWords.RealHahnSeries κ,
    Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)).val (valuationAdjoin K u).integer) s₀)
  (H : ShiftHypotheses Ch j r u) (he : e = 1 ∨ e = -1)
include hO hgp H he

theorem exists_shiftAction_factor_of_actsThroughHenselianFunction {y : Desingularization.AbsorbingWords.RealHahnSeries κ} (hy : ActsThroughHenselianFunction Ch j r u e y) (hy0 : y ≠ 0) :
    ∃ (hx : y ∈ K ⊔ k⟮u⟯) (g : (ValuationIntegerPolynomialRing K u →+* Desingularization.AbsorbingWords.RealHahnSeries κ) → Desingularization.AbsorbingWords.RealHahnSeries κ), Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (maxIdealPolynomial K u) g 1 ∧
      ∀ (P : (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (s : Fin 1 → Desingularization.AbsorbingWords.RealHahnSeries κ),
        IsPointOverValuation (valuationAdjoin K u) P → ‖s 0‖ ≤ 1 →
        shiftAction (C := Ch) (j := j) (r := r) P (e * s 0) ⟨y, hx⟩ = P ⟨y, hx⟩ * g (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (valuationAdjoin K u).integer) s) := by
  obtain ⟨hx, hv, h, hh, hact⟩ := hy
  obtain ⟨s₀, hs₀⟩ := hgp
  set yV := toInteger y hx hv
  let f := fun π : ValuationIntegerPolynomialRing K u →+* Desingularization.AbsorbingWords.RealHahnSeries κ => h π + -π (C yV)
  have hf : Desingularization.HenselianFunctions.IsHenselianFunction (maxIdealPolynomial K u) f := ⟨_, Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_add hh (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_neg (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_apply (C yV)))⟩
  let P₀ := restrictPoint (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)).val (valuationAdjoin K u).integer
  have hP₀ : ∀ x : (valuationAdjoin K u).integer, ‖P₀ x‖₊ = valuationAdjoin K u x := fun x => by
    ext; rw [valuationAdjoin_apply]; rfl
  have hs0 : ‖s₀ 0‖ ≤ 1 := hs₀.1 0
  have hval := hact _ s₀ isPointOverValuation_val hs0
  have hsg := sameGraded_shiftAction (C := Ch) (j := j) (r := r) H isPointOverValuation_val (norm_mul_le_one_of_norm_le_one H he hs0)
  have hy0' : (⟨y, hx⟩ : (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ))) ≠ 0 := fun h0 =>
    hy0 (congrArg Subtype.val h0)
  have hθ : ‖f (Desingularization.HenselianFunctions.evalPoint P₀ s₀)‖₊ < valuationAdjoin K u yV := by
    rw [← NNReal.coe_lt_coe, coe_nnnorm, valuationAdjoin_apply]
    have := hsg _ hy0'
    simp only [f, P₀] at this ⊢
    rw [← hval, evalPoint_restrictPoint_C, ← sub_eq_add_neg]
    exact this
  have hu0 : ∃ x : (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)), x ≠ 0 ∧ valuationAdjoin K u x < 1 := by
    refine ⟨⟨u, mem_sup_adjoin u⟩, fun h0 => ?_, ?_⟩
    · have h1 := norm_adjoined_eq H he
      have h2 : u = 0 := congrArg Subtype.val h0
      rw [h2, norm_zero] at h1
      exact absurd H.r0 (by rw [← NNReal.coe_pos, ← h1]; exact lt_irrefl 0)
    · rw [← NNReal.coe_lt_coe, valuationAdjoin_apply, NNReal.coe_one]
      change ‖u‖ < 1
      rw [norm_adjoined_eq H he]; exact_mod_cast H.r1
  obtain ⟨ρ, hρ, hApprox⟩ := hO (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (valuationAdjoin K u) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1 f hf P₀ s₀ _ yV
    hP₀ hs₀ le_rfl hθ hu0
  obtain ⟨S, hS1, hS2⟩ := hApprox 1 (by simpa using hρ)
  obtain ⟨f', hf', hf'eq⟩ := hS2 (valuationAdjoin K u).integer le_rfl fun x hx => hS1 x hx
  refine ⟨hx, fun π => π 1 + f' π, ?_, fun P s hP hs => ?_⟩
  · simpa using Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_add (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_apply (I := maxIdealPolynomial K u) (F := Desingularization.AbsorbingWords.RealHahnSeries κ) 1) hf'
  · have e1 := hf'eq (restrictPoint P (valuationAdjoin K u).integer) s (fun x => hP x.1)
      (fun i => by rw [Subsingleton.elim i 0]; exact hs)
    have e2 : (restrictPoint P (valuationAdjoin K u).integer).comp (Subring.inclusion (le_refl (valuationAdjoin K u).integer)) =
        restrictPoint P (valuationAdjoin K u).integer := RingHom.ext fun _ => rfl
    have e3 : (fun i => restrictPoint P (valuationAdjoin K u).integer 1 * s i) = s := funext fun i => by simp
    rw [e2, e3] at e1
    simp only [f] at e1
    rw [evalPoint_restrictPoint_C] at e1
    have e4 : restrictPoint P (valuationAdjoin K u).integer yV = P ⟨y, hx⟩ := rfl
    rw [e4] at e1
    change h _ + -P ⟨y, hx⟩ = _ at e1
    beta_reduce
    rw [hact P s hP hs, map_one]
    linear_combination e1

end

end Desingularization.SemistableReduction.EquivariantActions.ShiftAction
