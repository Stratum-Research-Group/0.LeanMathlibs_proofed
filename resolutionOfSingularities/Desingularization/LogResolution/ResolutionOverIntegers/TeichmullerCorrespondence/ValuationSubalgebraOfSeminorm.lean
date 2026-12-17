import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousClosureAndOneUnitsSup
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalVarieties
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ValuationSubalgebraOfIdealNorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem mem_point_of_eq_top {w : LocalSeminorm k K} (hw : w.R = ⊤) (x : K) : x ∈ w.R := by rw [hw]; exact Algebra.mem_top

theorem apply_zero {w : LocalSeminorm k K} (hw : w.R = ⊤) : w.v 0 = 0 :=
  (w.supp 0 (mem_point_of_eq_top hw 0)).2 (fun h => h.2.1 rfl)

def valuationSubalgebra (w : LocalSeminorm k K) (hw : w.R = ⊤) : Subalgebra k K where
  carrier := {x | w.v x ≤ 1}
  mul_mem' {x y} hx hy := by
    show w.v (x * y) ≤ 1
    rw [w.mul x (mem_point_of_eq_top hw x) y (mem_point_of_eq_top hw y)]
    exact mul_le_one₀ hx (w.nonneg y) hy
  one_mem' := by show w.v 1 ≤ 1; rw [w.one]
  add_mem' {x y} hx hy := (w.add x (mem_point_of_eq_top hw x) y (mem_point_of_eq_top hw y)).trans (max_le hx hy)
  zero_mem' := by show w.v 0 ≤ 1; rw [apply_zero hw]; exact zero_le_one
  algebraMap_mem' c := w.triv c

theorem mem_valuationSubalgebra {w : LocalSeminorm k K} (hw : w.R = ⊤) {x : K} : x ∈ valuationSubalgebra w hw ↔ w.v x ≤ 1 := Iff.rfl

theorem apply_mul_apply_inv {w : LocalSeminorm k K} (hw : w.R = ⊤) {x : K} (hx : x ≠ 0) : w.v x * w.v x⁻¹ = 1 := by
  rw [← w.mul x (mem_point_of_eq_top hw x) x⁻¹ (mem_point_of_eq_top hw _), mul_inv_cancel₀ hx, w.one]

theorem isValuationSubalgebra_valuationSubalgebra (w : LocalSeminorm k K) (hw : w.R = ⊤) : IsValuationSubalgebra (valuationSubalgebra w hw) := by
  intro x
  by_cases hx : x = 0
  · left; rw [hx, mem_valuationSubalgebra, apply_zero hw]; exact zero_le_one
  · by_contra h
    simp only [not_or, mem_valuationSubalgebra, not_le] at h
    have := apply_mul_apply_inv hw hx
    nlinarith [h.1, h.2]

theorem dominates_valuationSubalgebra {w : LocalSeminorm k K} (hw : w.R = ⊤) {R : Subalgebra k K} (hc : w.IsCentredAt R) :
    Dominates (valuationSubalgebra w hw) R := by
  refine ⟨fun x hx => (hc.2 x hx).1, ?_⟩
  rintro x ⟨hxR, hxU⟩
  have hlt : w.v x < 1 := ((hc.2 x hxR).2).2 hxU
  refine ⟨le_of_lt hlt, ?_⟩
  rintro ⟨-, hx0, hxi⟩
  have h1 := apply_mul_apply_inv hw hx0
  have h2 : w.v x⁻¹ ≤ 1 := (mem_valuationSubalgebra hw).1 hxi
  nlinarith [mul_le_mul_of_nonneg_left h2 (w.nonneg x)]

theorem center_unique (hB : ChartAxioms k) (hV : VarietyProperties k) {X : PointSpace k K} (hX : IsNormalVariety X) {w : LocalSeminorm k K}
    (hw : w.R = ⊤) {R R' : Subalgebra k K} (hR : R ∈ X) (hR' : R' ∈ X) (hc : w.IsCentredAt R)
    (hc' : w.IsCentredAt R') : R = R' :=
  hV.dom_eq hX hR hR' (hB.val (isValuationSubalgebra_valuationSubalgebra w hw)).1 (dominates_valuationSubalgebra hw hc) (dominates_valuationSubalgebra hw hc')

theorem apply_le_of_mem_spanIn {w : LocalSeminorm k K} (hw : w.R = ⊤) {R : Subalgebra k K} (hc : w.IsCentredAt R) {S : Set K}
    {M : ℝ} (hM0 : 0 ≤ M) (hS : ∀ g ∈ S, w.v g ≤ M) {f : K} (hf : f ∈ spanIn R S) : w.v f ≤ M := by
  rw [spanIn, SetLike.mem_coe] at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => rw [apply_zero hw]; exact hM0
  | add x y _ _ hx hy => exact (w.add x (mem_point_of_eq_top hw x) y (mem_point_of_eq_top hw y)).trans (max_le hx hy)
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, w.mul _ (mem_point_of_eq_top hw _) _ (mem_point_of_eq_top hw _)]
    calc w.v r * w.v x ≤ 1 * M := mul_le_mul ((hc.2 r r.2).1) hx (w.nonneg x) zero_le_one
      _ = M := one_mul M

theorem idealNorm_le_of_spanIn (hB : ChartAxioms k) (hV : VarietyProperties k) {X O' : PointSpace k K} (hX : IsNormalVariety X) (hO'X : O' ⊆ X)
    {J : IdealSheaf k K} {w : LocalSeminorm k K} (hw : w.R = ⊤) {R : Subalgebra k K} (hR : R ∈ O') (hc : w.IsCentredAt R)
    {S : Set K} (hJ : J R = spanIn R S) {M : ℝ} (hM0 : 0 ≤ M) (hS : ∀ g ∈ S, w.v g ≤ M) :
    idealNorm O' J w ≤ M := by
  apply Real.sSup_le _ hM0
  rintro t ⟨R', hR', hc', f, hf, rfl⟩
  have h := center_unique hB hV hX hw (hO'X hR) (hO'X hR') hc hc'
  subst h
  rw [hJ] at hf
  exact apply_le_of_mem_spanIn hw hc hM0 hS hf

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ValuationSubalgebraOfIdealNorm


namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ValuationSubalgebraOfIdealNorm
universe u

theorem homogeneousClosureOfNormBounds_of_valuativeCriterion (k : Type u) [CommRing k] (hB : ChartAxioms k) (hV : VarietyProperties k) (hG : GradingProperties k) (hI : IdealSheafProperties k)
    (hC : IntegralClosureProperties k) (hII : IntegralClosureInvariant k) (hT : ValuativeCriterion k) : HomogeneousClosureOfNormBounds k := by
  intro K _ _ _ jj F O' J hO' _hinvO hJ hcos hyp A hA hAinv hAO
  obtain ⟨SJ, hSJf, hSJA, ⟨g0, hg0S, hg0⟩, hgen⟩ := hJ A hA hAO
  have hdec : ∀ g ∈ SJ, ∃ (s : Finset (Fin jj → ℤ)) (c : (Fin jj → ℤ) → K),
      (∀ l, c l ∈ F.G.pc l ∧ c l ∈ A) ∧ g = ∑ l ∈ s, c l := fun g hg => hG.decomp hAinv (hSJA hg)
  choose! s c hc hsum using hdec
  let S1 : Set K := {x | ∃ g ∈ SJ, ∃ l ∈ s g, x = c g l}
  have hS1A : S1 ⊆ A := by rintro x ⟨g, hg, l, -, rfl⟩; exact (hc g hg l).2
  have hS1hom : ∀ f ∈ S1, IsHomogeneous F.G f := by rintro x ⟨g, hg, l, -, rfl⟩; exact ⟨l, (hc g hg l).1⟩
  have hS1nz : ∃ f ∈ S1, f ≠ 0 := by
    have h0 : ∑ l ∈ s g0, c g0 l ≠ 0 := by rw [← hsum g0 hg0S]; exact hg0
    obtain ⟨l, hl, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
    exact ⟨c g0 l, ⟨g0, hg0S, l, hl, rfl⟩, hne⟩
  have hJsub : ∀ R ∈ spec A, J R ⊆ spanIn R S1 := by
    intro R hR
    rw [hgen R hR]
    refine SetLike.coe_subset_coe.2 (Submodule.span_le.2 ?_)
    intro g hg
    rw [SetLike.mem_coe, hsum g hg]
    exact Submodule.sum_mem _ (fun l hl => Submodule.subset_span ⟨g, hg, l, hl, rfl⟩)
  have hAX : spec A ⊆ F.X := fun R hR => hO'.1 (hAO hR)
  have hpi : (1 : K) ∈ F.π ⊤ := by
    obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hgenπ⟩ := F.idl A hA hAX
    rw [hgenπ ⊤ (hB.top hA.2.1)]
    have h := Submodule.smul_mem (Submodule.span (⊤ : Subalgebra k K) S)
      (⟨f⁻¹, Algebra.mem_top⟩ : (⊤ : Subalgebra k K)) (Submodule.subset_span hfS)
    simpa [spanIn, Subalgebra.smul_def, hf0] using h
  have hcomp : ∀ R ∈ spec A, S1 ⊆ idealIntegralClosure R (J R) := by
    intro R hR
    rintro x ⟨g, hg, l, hl, rfl⟩
    have hxR : c g l ∈ R := VarietyProperties.le_of_mem_spec hR (hc g hg l).2
    by_cases hZ : (1 : K) ∈ pullback F.X F.π R
    · obtain ⟨-, n, hn⟩ := hcos R (hAO hR) hZ
      rw [one_pow] at hn
      apply hC.span.2.2.1
      have h := Submodule.smul_mem (Submodule.span R (J R)) (⟨c g l, hxR⟩ : R) hn
      simpa [spanIn, Subalgebra.smul_def] using h
    · rw [hgen R hR, hC.span.2.1]
      refine (hT.test ⟨A, hA, hR⟩ hSJf ⟨g0, hg0S, hg0⟩).2 ?_
      intro w hw hcw
      have htube : w ∈ boundaryTube F (spec A) := by
        simp only [boundaryTube, EquivariantBoundaryVariety.tube, Set.mem_ofPred_eq]
        refine ⟨by rw [hw]; exact hV.top F.var, by rw [hw]; exact hpi, R, ⟨hR, hZ⟩, hcw⟩
      have h1 := hyp A (s g) (c g) w hA hAinv hAO (fun l _ => ⟨(hc g hg l).2, (hc g hg l).1⟩)
        (fun R' hR' => by rw [← hsum g hg, hgen R' hR']; exact Submodule.subset_span hg) htube l hl
      have hne : hSJf.toFinset.Nonempty := ⟨g0, hSJf.mem_toFinset.2 hg0S⟩
      obtain ⟨g', hg'mem, hg'eq⟩ := Finset.exists_mem_eq_sup' hne w.v
      refine ⟨g', hSJf.mem_toFinset.1 hg'mem, h1.trans ?_⟩
      rw [← hg'eq]
      exact idealNorm_le_of_spanIn hB hV F.var (fun R hR => hO'.1 hR) hw (hAO hR) hcw (hgen R hR)
        ((w.nonneg g0).trans (Finset.le_sup' w.v (hSJf.mem_toFinset.2 hg0S)))
        (fun g2 hg2 => Finset.le_sup' w.v (hSJf.mem_toFinset.2 hg2))
  let J1 : IdealSheaf k K := fun R => spanIn R S1
  have hJ1 : IsCoherentIdeal (spec A) J1 :=
    hI.loc (fun R hR => ⟨A, S1, hA, hR, ⟨hS1A, fun _ _ => rfl⟩, hS1nz⟩)
  have hJ1inv : F.G.IsHomogeneousIdeal (spec A) J1 :=
    hI.inv_loc (fun R hR => ⟨A, S1, hA, hAinv, hR, ⟨hS1A, fun _ _ => rfl⟩, hS1hom⟩)
  obtain ⟨S, hSA, hShom, hSgen⟩ := hII hJ1 hJ1inv A hA hAinv subset_rfl
  refine ⟨S, hSA, hShom, fun R hR => ?_⟩
  rw [← hSgen R hR]
  show idealIntegralClosure R (J R) = idealIntegralClosure R (spanIn R S1)
  rw [hC.span.2.1]
  apply Set.Subset.antisymm
  · exact hC.mono le_rfl ((hJsub R hR).trans hC.span.2.2.1)
  · exact hC.mono le_rfl (hcomp R hR)

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
