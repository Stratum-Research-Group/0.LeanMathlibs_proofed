import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.OpenAndClosedMoves
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CenterSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltPointLift
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RegularLocusAndIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizedBlowupCharts
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealOfSpan
universe u

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L] [FaithfulSMul k L]

theorem idealNorm_extendByClosure (hPt : ValuativePointProperties k) {W Y : PointSpace k L} (hW : IsNormalVariety W) (hYW : Y ⊆ W) {J : IdealSheaf k L}
    (heq : ∀ R ∈ Y, extendByClosure Y J R = J R) {w : LocalSeminorm k L} {RY : Subalgebra k L} (hRY : RY ∈ Y) (hc : w.IsCentredAt RY) :
    idealNorm W (extendByClosure Y J) w = idealNorm Y J w := by
  unfold idealNorm
  congr 1
  ext t
  constructor
  · rintro ⟨R', hR', hc', f, hf, rfl⟩
    have e := hPt.cen_uniq hW hR' (hYW hRY) hc' hc
    subst e
    exact ⟨R', hRY, hc', f, by rw [← heq R' hRY]; exact hf, rfl⟩
  · rintro ⟨R', hR', hc', f, hf, rfl⟩
    exact ⟨R', hYW hR', hc', f, by rw [heq R' hR']; exact hf, rfl⟩

theorem mem_spanIn_singleton_of_forall_eq_mul {R0 RY : Subalgebra k L} (hle : R0 ≤ RY) {I : Set L} {j : L}
    (hI : ∀ g ∈ I, ∃ r ∈ RY, g = r * j) : ∀ y ∈ spanIn R0 I, y ∈ spanIn RY {j} := by
  intro y hy
  unfold spanIn at hy ⊢
  change y ∈ Submodule.span R0 I at hy
  rw [SetLike.mem_coe]
  induction hy using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨r, hr, rfl⟩ := hI g hg
    have := Submodule.smul_mem (Submodule.span RY {j}) (⟨r, hr⟩ : RY)
      (Submodule.subset_span (Set.mem_singleton j))
    rwa [Subalgebra.smul_def, smul_eq_mul] at this
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul r a _ ha =>
    have := Submodule.smul_mem (Submodule.span RY {j}) (⟨r, hle r.2⟩ : RY) ha
    rw [Subalgebra.smul_def, smul_eq_mul] at this
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact this

theorem pow_mem_spanIn_singleton_iff {RY : Subalgebra k L} {j : L} (hj : j ∈ RY) {y : L} (hy : y ∈ RY) (n : ℕ) :
    y ^ n ∈ spanIn RY {j} ↔ (⟨y, hy⟩ : RY) ^ n ∈ Ideal.span {(⟨j, hj⟩ : RY)} := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, Subtype.ext ?_⟩
    rw [Subalgebra.smul_def, smul_eq_mul] at ha
    simpa using ha
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    have := congrArg Subtype.val ha
    rw [Subalgebra.smul_def, smul_eq_mul]
    simpa using this

theorem pullback_boundaryIdeal_subset_radicalIn (hVr : VarietyProperties k) (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) {jj : ℕ} (F : EquivariantBoundaryVariety k L jj) {J₁ : IdealSheaf k L}
    (hJ₁ : F.IsAdmissibleIdeal F.X J₁) {R0 RY A : Subalgebra k L} (hR0 : R0 ∈ F.X) (hdom : Dominates RY R0)
    (hRA : RY ∈ spec A) {j : L} (hjRY : j ∈ RY) (hI : ∀ g ∈ J₁ R0, ∃ r ∈ RY, g = r * j) :
    pullback F.X F.π RY ⊆ radicalIn RY {j} := by
  have hloc : IsLocalSubalgebra RY := (hB.spec_iff.1 hRA).1
  suffices h : ∀ y ∈ pullback F.X F.π RY, ∃ hy : y ∈ RY,
      (⟨y, hy⟩ : RY) ∈ (Ideal.span {(⟨j, hjRY⟩ : RY)}).radical by
    intro y hy
    obtain ⟨hyR, n, hn⟩ := h y hy
    exact ⟨hyR, n, (pow_mem_spanIn_singleton_iff hjRY hyR n).2 hn⟩
  intro y hy
  unfold pullback spanIn at hy
  change y ∈ Submodule.span RY _ at hy
  induction hy using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨R', hR', hd', hfR'⟩ := hf
    have e : R' = R0 := hVr.dom_eq F.var hR' hR0 hloc hd' hdom
    subst e
    have hfp : f ∈ pullback F.X F.π R' := Submodule.subset_span ⟨R', hR', ⟨le_rfl, subset_rfl⟩, hfR'⟩
    obtain ⟨hfR, n, hn⟩ := hJ₁.2.2 R' hR' hfp
    have hfY : f ∈ RY := hdom.1 hfR
    exact ⟨hfY, n, (pow_mem_spanIn_singleton_iff hjRY hfY n).1 (mem_spanIn_singleton_of_forall_eq_mul hdom.1 hI _ hn)⟩
  | zero => exact ⟨RY.zero_mem, Ideal.zero_mem _⟩
  | add a b _ _ ha hb =>
    obtain ⟨ha1, ha2⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    exact ⟨RY.add_mem ha1 hb1, Ideal.add_mem _ ha2 hb2⟩
  | smul r a _ ha =>
    obtain ⟨ha1, ha2⟩ := ha
    have hm : r • a ∈ RY := by
      rw [Subalgebra.smul_def, smul_eq_mul]
      exact RY.mul_mem r.2 ha1
    refine ⟨hm, ?_⟩
    have e : (⟨r • a, hm⟩ : RY) = r * ⟨a, ha1⟩ := Subtype.ext (by simp [Subalgebra.smul_def])
    rw [e]
    exact Ideal.mul_mem_left _ r ha2

theorem idealNorm_eq_toFun_of_forall_eq_mul (hPt : ValuativePointProperties k) {jj : ℕ} (F : EquivariantBoundaryVariety k L jj) {J₁ : IdealSheaf k L} (hJ₁ : IsCoherentIdeal F.X J₁)
    {R0 RY : Subalgebra k L} (hR0 : R0 ∈ F.X) (hdom : Dominates RY R0) {j : L} (hj : j ∈ J₁ R0)
    (hI : ∀ g ∈ J₁ R0, ∃ r ∈ RY, g = r * j) {w : LocalSeminorm k L} (hc : w.IsCentredAt RY) :
    idealNorm F.X J₁ w = w.v j := by
  have hc0 : w.IsCentredAt R0 := TubeSupremum.isCenteredAt_of_dominates hc hdom
  obtain ⟨A', hA', hR0A', hA'X⟩ := TubeSupremum.exists_isNormalAffineChart_mem_spec_subset F.var hR0
  obtain ⟨S, hSf, hSA, ⟨f0, hf0S, -⟩, eS⟩ := hJ₁ A' hA' hA'X
  have hSR0 : S ⊆ R0 := by
    obtain ⟨q, -, e⟩ := hR0A'
    intro x hx
    rw [e]
    exact Algebra.subset_adjoin (Or.inl (hSA hx))
  obtain ⟨⟨g, hgS, hgeq⟩, hle⟩ := hPt.norm F.var hR0 hc0 hSf ⟨f0, hf0S⟩ hSR0 (eS R0 hR0A')
  refine le_antisymm ?_ (hle j hj)
  rw [hgeq]
  have hgJ : g ∈ J₁ R0 := by
    rw [eS R0 hR0A']
    exact Submodule.subset_span hgS
  have hjR0 : j ∈ R0 := TubeSupremum.apply_subset_of_isCoherentIdeal F.var hJ₁ hR0 hj
  obtain ⟨r, hr, rfl⟩ := hI g hgJ
  rw [w.mul r (hc.1 hr) j (hc.1 (hdom.1 hjR0))]
  have := (hc.2 r hr).1
  have := w.nonneg j
  nlinarith
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension
