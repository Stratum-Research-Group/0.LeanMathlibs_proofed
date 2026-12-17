import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.MonomialHull
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.PrincipalPullback
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizedBlowupIsVariety
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalAtCenter
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.InvariantMonomialIdeal Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem mem_spanIn_singleton_iff {R : Subalgebra k K} {y f : K} : f ∈ spanIn R {y} ↔ ∃ a ∈ R, f = a * y := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, by rw [Subalgebra.smul_def, smul_eq_mul]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, by rw [Subalgebra.smul_def, smul_eq_mul]⟩

theorem exists_dominates_of_mem_normalizedBlowup {V : PointSpace k K} {H : IdealSheaf k K} {R' : Subalgebra k K} (h : R' ∈ normalizedBlowup V H) :
    ∃ R ∈ V, Dominates R' R := by
  obtain ⟨R, hR, -, -, -, -, -, -, hd⟩ := h
  exact ⟨R, hR, hd⟩

theorem dominates_of_isCentredAt_normalizedBlowup (hP : ValuativePointProperties k) [FaithfulSMul k K] {V : PointSpace k K} (hV : IsNormalVariety V) {H : IdealSheaf k K}
    {R R' : Subalgebra k K} {w : LocalSeminorm k K} (hR : R ∈ V) (cR : w.IsCentredAt R) (hR' : R' ∈ normalizedBlowup V H)
    (cR' : w.IsCentredAt R') : Dominates R' R := by
  obtain ⟨R0, hR0, hd⟩ := exists_dominates_of_mem_normalizedBlowup hR'
  have hEq := hP.cen_uniq hV hR0 hR (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.isCentredAt_of_dominates cR' hd) cR
  subst hEq
  exact hd

theorem isUnitIn_of_toFun_le {w : LocalSeminorm k K} {R : Subalgebra k K} (c : w.IsCentredAt R) {a f g : K} (ha : a ∈ R) (hg : g ∈ w.R)
    (hf : f = a * g) (hle : w.v g ≤ w.v f) (hpos : 0 < w.v f) : IsUnitIn R a := by
  have h1 := c.2 a ha
  have hm : w.v f = w.v a * w.v g := by
    rw [hf]
    exact w.mul a (c.1 ha) g hg
  by_contra hn
  have hlt : w.v a < 1 := h1.2.2 hn
  have hbad : w.v f < w.v f := by
    calc w.v f = w.v a * w.v g := hm
      _ ≤ w.v a * w.v f := mul_le_mul_of_nonneg_left hle (w.nonneg a)
      _ < 1 * w.v f := mul_lt_mul_of_pos_right hlt hpos
      _ = w.v f := one_mul _
  exact lt_irrefl _ hbad

end

variable (k : Type u) [CommRing k]

theorem isBlowupModel_and_isNormalVariety_of_isRegularInvariantOpen (hV : VarietyProperties k) (hN : NormalizedBlowupProperties k) {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {j : ℕ}
    {F : EquivariantBoundaryVariety k K j} {I : IdealSheaf k K} {V : PointSpace k K} (hl : IsRegularInvariantOpenOfModel F I V) :
    F.IsBlowupModel (normalizedBlowup F.X I) ∧ IsNormalVariety (normalizedBlowup F.X I) ∧ IsNormalVariety V := by
  have hWv : IsNormalVariety (normalizedBlowup F.X I) := (hN.var F.var hl.1.1).1
  exact ⟨⟨I, hl.1, rfl⟩, hWv, hV.openVar K V _ hWv hl.2.1 hl.2.2.1⟩

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalAtCenter
