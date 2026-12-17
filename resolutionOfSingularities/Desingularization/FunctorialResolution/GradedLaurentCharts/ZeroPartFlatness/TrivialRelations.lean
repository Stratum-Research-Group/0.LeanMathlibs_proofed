import Mathlib
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlatness.TrivialRelations
section

open Module

variable {R : Type*} {M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlatness.isTrivialRelation_add {l : ℕ} {f : Fin l → R} {x x' : Fin l → M} (h : IsTrivialRelation f x)
    (h' : IsTrivialRelation f x') : IsTrivialRelation f (fun i => x i + x' i) := by
  obtain ⟨k1, a1, y1, hx1, hf1⟩ := h
  obtain ⟨k2, a2, y2, hx2, hf2⟩ := h'
  refine ⟨k1 + k2, fun i => Fin.append (a1 i) (a2 i), Fin.append y1 y2, fun i => ?_, fun j => ?_⟩
  · show x i + x' i = _
    rw [Fin.sum_univ_add, hx1 i, hx2 i]; simp only [Fin.append_left, Fin.append_right]
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Fin.append_left]; exact hf1 j
    · simp only [Fin.append_right]; exact hf2 j

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlatness.isTrivialRelation_smul {l : ℕ} {f : Fin l → R} {x : Fin l → M} (c : R) (h : IsTrivialRelation f x) :
    IsTrivialRelation f (fun i => c • x i) := by
  obtain ⟨k1, a1, y1, hx1, hf1⟩ := h
  refine ⟨k1, fun i j => c * a1 i j, y1, fun i => ?_, fun j => ?_⟩
  · show c • x i = ∑ j, (c * a1 i j) • y1 j
    rw [hx1 i, Finset.smul_sum]; simp only [mul_smul]
  · have : ∑ i, f i * (c * a1 i j) = c * ∑ i, f i * a1 i j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hf1 j, mul_zero]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlatness.isTrivialRelation_zero {l : ℕ} (f : Fin l → R) : IsTrivialRelation f (fun _ => (0 : M)) :=
  ⟨0, fun _ _ => 0, fun _ => 0, fun i => by simp, fun j => j.elim0⟩

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlatness.trivialRelationIdeal {l : ℕ} (f : Fin l → R) (x : Fin l → M) : Ideal R where
  carrier := {s | IsTrivialRelation f (fun i => s • x i)}
  add_mem' := by
    intro a b ha hb
    have e : (fun i => (a + b) • x i) = fun i => a • x i + b • x i := funext fun i => add_smul _ _ _
    show IsTrivialRelation f (fun i => (a + b) • x i)
    rw [e]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlatness.isTrivialRelation_add ha hb
  zero_mem' := by
    have e : (fun i => (0 : R) • x i) = fun _ => (0 : M) := funext fun i => zero_smul _ _
    show IsTrivialRelation f (fun i => (0 : R) • x i)
    rw [e]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlatness.isTrivialRelation_zero f
  smul_mem' := by
    intro c s hs
    have e : (fun i => (c • s) • x i) = fun i => c • (s • x i) := funext fun i => by rw [smul_eq_mul, mul_smul]
    show IsTrivialRelation f (fun i => (c • s) • x i)
    rw [e]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlatness.isTrivialRelation_smul c hs

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlatness.isTrivialRelation_of_local {l : ℕ} (f : Fin l → R) (x : Fin l → M)
    (h : ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → ∃ s ∉ 𝔪, IsTrivialRelation f (fun i => s • x i)) :
    IsTrivialRelation f x := by
  have htop : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlatness.trivialRelationIdeal f x = ⊤ := by
    by_contra hne
    obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨s, hs, hst⟩ := h 𝔪 h𝔪
    exact hs (hle hst)
  have h1 : (1 : R) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlatness.trivialRelationIdeal f x := htop ▸ Submodule.mem_top
  have e : (fun i => (1 : R) • x i) = x := funext fun i => one_smul _ _
  have h2 : IsTrivialRelation f (fun i => (1 : R) • x i) := h1
  rwa [e] at h2

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlatness.TrivialRelations
