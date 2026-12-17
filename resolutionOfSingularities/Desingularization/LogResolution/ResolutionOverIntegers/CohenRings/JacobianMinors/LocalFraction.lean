import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.LocalizedProjectiveChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.LocalFraction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.DifferentialFractionRepresentation

universe u
section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
variable {A : Subalgebra Λ K} (q : Ideal A) (B : Subalgebra Λ A)

def IsLocalFraction (r : K) : Prop := ∃ s t : A, s ∈ B ∧ t ∈ B ∧ s ∉ q ∧ (s : K) * r = t

variable {q B}

theorem isLocalFraction_coe (hq : q.IsPrime) {z : A} (hz : z ∈ B) : IsLocalFraction q B (z : K) :=
  ⟨1, z, B.one_mem, hz, fun h => hq.ne_top ((Ideal.eq_top_iff_one q).2 h), by simp⟩

theorem isLocalFraction_add {r r' : K} (hq : q.IsPrime) (h : IsLocalFraction q B r) (h' : IsLocalFraction q B r') : IsLocalFraction q B (r + r') := by
  obtain ⟨s, t, hs, ht, hsq, e⟩ := h
  obtain ⟨s', t', hs', ht', hsq', e'⟩ := h'
  refine ⟨s * s', s' * t + s * t', B.mul_mem hs hs', B.add_mem (B.mul_mem hs' ht) (B.mul_mem hs ht'),
    fun h => (hq.mem_or_mem h).elim hsq hsq', ?_⟩
  push_cast
  linear_combination (s' : K) * e + (s : K) * e'

theorem isLocalFraction_mul {r r' : K} (hq : q.IsPrime) (h : IsLocalFraction q B r) (h' : IsLocalFraction q B r') : IsLocalFraction q B (r * r') := by
  obtain ⟨s, t, hs, ht, hsq, e⟩ := h
  obtain ⟨s', t', hs', ht', hsq', e'⟩ := h'
  refine ⟨s * s', t * t', B.mul_mem hs hs', B.mul_mem ht ht', fun h => (hq.mem_or_mem h).elim hsq hsq', ?_⟩
  push_cast
  linear_combination ((s' : K) * r') * e + (t : K) * e'

theorem isLocalFraction_algebraMap (hq : q.IsPrime) (c : Λ) : IsLocalFraction q B (algebraMap Λ K c) := by
  have := isLocalFraction_coe (B := B) hq (B.algebraMap_mem c)
  simpa using this

theorem isLocalFraction_inv (hq : q.IsPrime) {r : K} (h : IsLocalFraction q B r) (hr0 : r ≠ 0) (hrR : r ∈ localizationAt A q)
    (hr' : r⁻¹ ∈ localizationAt A q) : IsLocalFraction q B r⁻¹ := by
  obtain ⟨s, t, hs, ht, hsq, e⟩ := h
  have hsU : IsUnitIn (localizationAt A q) (s : K) := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_localizationAt_iff hq s).2 hsq
  have htq : t ∉ q := by
    rw [← Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_localizationAt_iff hq t, ← e]
    refine ⟨mul_mem hsU.1 hrR, mul_ne_zero hsU.2.1 hr0, ?_⟩
    rw [mul_inv]; exact mul_mem hsU.2.2 hr'
  refine ⟨t, s, ht, hs, htq, ?_⟩
  rw [← e]; field_simp

theorem isLocalFraction_of_mem_adjoin (hq : q.IsPrime) {G : Set K} (hG : ∀ r ∈ G, IsLocalFraction q B r) {r : K}
    (hr : r ∈ Algebra.adjoin Λ G) : IsLocalFraction q B r := by
  induction hr using Algebra.adjoin_induction with
  | mem x hx => exact hG x hx
  | algebraMap c => exact isLocalFraction_algebraMap hq c
  | add x y _ _ hx hy => exact isLocalFraction_add hq hx hy
  | mul x y _ _ hx hy => exact isLocalFraction_mul hq hx hy

theorem exists_mul_mem_of_isLocalizationOf (hq : q.IsPrime) {B' : Subalgebra Λ K} (hB : IsLocalizationOf B' (localizationAt A q)) (hGB : ∀ b ∈ B', IsLocalFraction q B b)
    (z : A) : ∃ G' ∈ B, G' ∉ q ∧ G' * z ∈ B := by
  obtain ⟨a, ha, b, hb, hbU, e⟩ := hB.2 z (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.DifferentialFractionRepresentation.le_localizationAt q z.2)
  have hz : IsLocalFraction q B (z : K) := by
    rw [e, div_eq_mul_inv]
    exact isLocalFraction_mul hq (hGB a ha) (isLocalFraction_inv hq (hGB b hb) hbU.2.1 hbU.1 hbU.2.2)
  obtain ⟨s, t, hs, ht, hsq, e'⟩ := hz
  have e'' : s * z = t := Subtype.ext (by push_cast; exact e')
  exact ⟨s, hs, hsq, e'' ▸ ht⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.LocalFraction
