import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowupDescentConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

namespace TorsorBlowupDescent
section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']

theorem mem_comapBase {R' : Subalgebra k K'} {x : K} : x ∈ comapBase (K := K) R' ↔ algebraMap K K' x ∈ R' := Iff.rfl

theorem isUnitIn_comapBase_iff {R' : Subalgebra k K'} {x : K} : IsUnitIn (comapBase (K := K) R') x ↔ IsUnitIn R' (algebraMap K K' x) := by
  unfold IsUnitIn
  rw [mem_comapBase, mem_comapBase, map_inv₀, map_ne_zero]

theorem comapBase_mono {R S : Subalgebra k K'} (h : R ≤ S) : comapBase (K := K) R ≤ comapBase (K := K) S :=
  fun _ hx => h hx

theorem dominates_trans {A B C : Subalgebra k K'} (h1 : Dominates C B) (h2 : Dominates B A) : Dominates C A :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem dominates_comapBase {R' R0 : Subalgebra k K'} (h : Dominates R' R0) :
    Dominates (comapBase (K := K) R') (comapBase (K := K) R0) := by
  refine ⟨comapBase_mono h.1, ?_⟩
  rintro f ⟨hf, hnu⟩
  have h0 : algebraMap K K' f ∈ nonUnitsIn R0 := ⟨hf, fun hu => hnu (isUnitIn_comapBase_iff.2 hu)⟩
  exact ⟨h.1 hf, fun hu => (h.2 h0).2 (isUnitIn_comapBase_iff.1 hu)⟩

theorem isValuationSubalgebra_comapBase {O' : Subalgebra k K'} (h : IsValuationSubalgebra O') : IsValuationSubalgebra (comapBase (K := K) O') := by
  intro x
  rcases h (algebraMap K K' x) with h1 | h1
  · exact Or.inl h1
  · right
    rw [mem_comapBase, map_inv₀]
    exact h1

theorem isLocalSubalgebra_comapBase {R' : Subalgebra k K'} (h : IsLocalSubalgebra R') : IsLocalSubalgebra (comapBase (K := K) R') := by
  intro x hx
  rcases h _ hx with h1 | h1
  · exact Or.inl (isUnitIn_comapBase_iff.2 h1)
  · right
    rw [isUnitIn_comapBase_iff, map_sub, map_one]
    exact h1

theorem isNormal_comapBase {R' : Subalgebra k K'} (h : IsNormal R') : IsNormal (comapBase (K := K) R') := by
  intro x hx
  rw [mem_comapBase]
  apply h
  obtain ⟨p, hm, hp⟩ := hx
  let φ : comapBase (K := K) R' →+* R' :=
    ((algebraMap K K').comp (algebraMap (comapBase (K := K) R') K)).codRestrict R' (fun a => a.2)
  refine ⟨p.map φ, hm.map φ, ?_⟩
  rw [Polynomial.eval₂_map]
  have e : (algebraMap R' K').comp φ = (algebraMap K K').comp (algebraMap (comapBase (K := K) R') K) := by
    ext a
    rfl
  rw [e, ← Polynomial.hom_eval₂, hp, map_zero]

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem le_of_mem_spec (hB : ChartAxioms k) {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := (hB.spec_iff.1 h).2.1

theorem isLocalSubalgebra_of_mem (hB : ChartAxioms k) (hV : VarietyProperties k) {W : PointSpace k K} {R : Subalgebra k K} (hW : IsNormalVariety W)
    (hR : R ∈ W) : IsLocalSubalgebra R := by
  obtain ⟨A, _, hRA, _⟩ := hV.pt hW hR
  exact (hB.spec_iff.1 hRA).1

theorem zpow_mem_of_inv_mem {B : Subalgebra k K} {u : K} (h1 : u ∈ B) (h2 : u⁻¹ ∈ B) (n : ℤ) : u ^ n ∈ B := by
  cases n with
  | ofNat m => simpa using pow_mem h1 m
  | negSucc m =>
    rw [zpow_negSucc, ← inv_pow]
    exact pow_mem h2 _

theorem pow_mem_piece {j : ℕ} (G : TorusGrading k K j) {u : K} {e : Fin j → ℤ} (hu : u ∈ G.pc e) (m : ℕ) :
    u ^ m ∈ G.pc (m • e) := by
  induction m with
  | zero => simpa using G.one
  | succ m ih =>
    rw [pow_succ, succ_nsmul]
    exact G.mul _ _ _ _ ih hu

theorem zpow_mem_piece {j : ℕ} (G : TorusGrading k K j) {u : K} {e : Fin j → ℤ} (hu : u ∈ G.pc e) (n : ℤ) :
    u ^ n ∈ G.pc (n • e) := by
  cases n with
  | ofNat m => simpa [natCast_zsmul] using pow_mem_piece G hu m
  | negSucc m =>
    rw [zpow_negSucc, negSucc_zsmul]
    exact G.inv _ _ (by simpa [natCast_zsmul] using pow_mem_piece G hu (m + 1))

theorem mem_spanIn_one {R : Subalgebra k K} {x : K} (h : x ∈ R) : x ∈ spanIn R {1} := by
  change x ∈ Submodule.span R {(1 : K)}
  rw [Submodule.mem_span_singleton]
  exact ⟨⟨x, h⟩, by simp [Algebra.smul_def]⟩

theorem mem_of_mem_spanIn_one {R : Subalgebra k K} {x : K} (h : x ∈ spanIn R {1}) : x ∈ R := by
  change x ∈ Submodule.span R {(1 : K)} at h
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h
  simp [Algebra.smul_def]

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact mul_mem ha.2.2 hb.2.2⟩

theorem exists_isHomogeneous_chart_isUnitIn (hB : ChartAxioms k) (hG : GradingProperties k) {j : ℕ} {G : TorusGrading k K j} {B R : Subalgebra k K} {u : K}
    {e : Fin j → ℤ} (hBc : IsNormalAffineChart B) (hBi : G.IsHomogeneous B) (hR : R ∈ spec B) (hu : u ∈ G.pc e) (hU : IsUnitIn R u) :
    ∃ B2, IsNormalAffineChart B2 ∧ G.IsHomogeneous B2 ∧ R ∈ spec B2 ∧ spec B2 ⊆ spec B ∧ IsUnitIn B2 u := by
  have h1 : ∀ f ∈ ({1} : Set K), IsHomogeneous G f := by
    rintro f rfl
    exact ⟨0, G.one⟩
  obtain ⟨h, hhB, hhH, hhU, hhu⟩ := hG.denom hBi hR h1 ⟨e, hu⟩ (mem_spanIn_one hU.1)
  obtain ⟨h', hhB', hhH', hhU', hhu'⟩ := hG.denom hBi hR h1 ⟨-e, G.inv _ _ hu⟩ (mem_spanIn_one hU.2.2)
  have hfB : h * h' ∈ B := mul_mem hhB hhB'
  have hfU : IsUnitIn R (h * h') := isUnitIn_mul hhU hhU'
  have hf0 : h * h' ≠ 0 := hfU.2.1
  obtain ⟨hc, hspec⟩ := hB.away_chart hBc hfB hf0
  refine ⟨away B (h * h'), hc, ?_, ?_, ?_, ?_⟩
  · obtain ⟨l, hl⟩ := hhH
    obtain ⟨l', hl'⟩ := hhH'
    exact hG.adjoin hBi (S := {(h * h')⁻¹}) (by
      rintro g rfl
      exact ⟨-(l + l'), G.inv _ _ (G.mul _ _ _ _ hl hl')⟩)
  · rw [hspec]
    exact ⟨hR, hfU⟩
  · rw [hspec]
    exact fun _ hx => hx.1
  · refine ⟨(hB.mem_away hfB hf0).2 ⟨1, ?_⟩, hU.2.1, (hB.mem_away hfB hf0).2 ⟨1, ?_⟩⟩
    · rw [pow_one, show h * h' * u = h' * (h * u) by ring]
      exact mul_mem hhB' (mem_of_mem_spanIn_one hhu)
    · rw [pow_one, show h * h' * u⁻¹ = h * (h' * u⁻¹) by ring]
      exact mul_mem hhB (mem_of_mem_spanIn_one hhu')
end
end TorsorBlowupDescent
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
