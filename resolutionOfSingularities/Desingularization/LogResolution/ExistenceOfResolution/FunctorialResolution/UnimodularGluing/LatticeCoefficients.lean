import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.RationalEvaluation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.Expansions
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.LatticeCoefficients
universe u

section

open Algebra

variable {M : Type u} [CommMonoid M]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.linearForm_intCast_add (A : Finset ℕ) (a b : ℕ → ℤ) (x : ℕ → ℚ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A (fun j => (((a + b) j : ℤ) : ℚ)) x = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A (fun j => ((a j : ℤ) : ℚ)) x + _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A (fun j => ((b j : ℤ) : ℚ)) x := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm, add_mul, Finset.sum_add_distrib]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.linearForm_intCast_neg (A : Finset ℕ) (a : ℕ → ℤ) (x : ℕ → ℚ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A (fun j => (((-a) j : ℤ) : ℚ)) x = - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A (fun j => ((a j : ℤ) : ℚ)) x := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm, neg_mul, Finset.sum_neg_distrib]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.mem_lattice_of_val_eq {B : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M} (hB : B.IsAdmissible) {s : Finset (Submonoid M)} (hs : s ∈ B.charts) {w : M →* Multiplicative ℕ}
    {x : ℕ → ℚ} (hx0 : ∀ j ∉ (B.cone s).support, x j = 0) (hx : ∀ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat w m = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (B.cone s).support (B.rationalEvaluation s m) x) :
    x ∈ (B.cone s).dualLattice := by
  refine ⟨hx0, fun l hl => ?_⟩
  rw [(hB.2.1 s hs).2] at hl
  induction hl using AddSubgroup.closure_induction with
  | mem l hl' =>
    obtain ⟨m, rfl⟩ := hl'
    refine ⟨((Multiplicative.toAdd (w m) : ℕ) : ℤ), ?_⟩
    have := hx m
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat] at this
    rw [Int.cast_natCast, this]; rfl
  | zero => exact ⟨0, by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm]⟩
  | add a b _ _ ha hb =>
    obtain ⟨za, hza⟩ := ha
    obtain ⟨zb, hzb⟩ := hb
    exact ⟨za + zb, by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.linearForm_intCast_add, hza, hzb]; push_cast; rfl⟩
  | neg a _ ha =>
    obtain ⟨za, hza⟩ := ha
    exact ⟨-za, by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.linearForm_intCast_neg, hza]; push_cast; rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.exists_coeffs_of_support (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone) {k : ℕ} (rr : Fin k → ℕ → ℚ) (hli : LinearIndependent ℚ rr)
    (hsupp : ∀ i, ∀ j ∉ c.support, rr i j = 0) (hk : k = c.support.card) (x : ℕ → ℚ) (hx0 : ∀ j ∉ c.support, x j = 0) :
    ∃ a : Fin k → ℚ, x = ∑ i, a i • rr i := by
  classical
  set π : (ℕ → ℚ) →ₗ[ℚ] (c.support → ℚ) := LinearMap.funLeft ℚ ℚ (fun j : c.support => (j : ℕ)) with hπ
  have hsupS : ∀ y ∈ Submodule.span ℚ (Set.range rr), ∀ j ∉ c.support, y j = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy' => obtain ⟨i, rfl⟩ := hy'; exact hsupp i
    | zero => intro j _; rfl
    | add a b _ _ ha hb => intro j hj; simp [ha j hj, hb j hj]
    | smul r a _ ha => intro j hj; simp [ha j hj]
  have hli2 : LinearIndependent ℚ (π ∘ rr) := by
    apply hli.map
    rw [Submodule.disjoint_def]
    intro y hy hker
    funext j
    by_cases hj : j ∈ c.support
    · have := congrFun (LinearMap.mem_ker.1 hker) ⟨j, hj⟩
      simpa [hπ, LinearMap.funLeft_apply] using this
    · exact hsupS y hy j hj
  have hcard : Fintype.card (Fin k) = Module.finrank ℚ (c.support → ℚ) := by
    rw [Fintype.card_fin, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hk]
  have htop := hli2.span_eq_top_of_card_eq_finrank' hcard
  have hmem : π x ∈ Submodule.span ℚ (Set.range (π ∘ rr)) := by rw [htop]; trivial
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hmem
  refine ⟨a, ?_⟩
  funext j
  by_cases hj : j ∈ c.support
  · have := congrFun ha ⟨j, hj⟩
    simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, hπ, LinearMap.funLeft_apply,
      smul_eq_mul] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact this.symm
  · rw [hx0 j hj]; simp [Finset.sum_apply, hsupp _ j hj]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.sum_finset_eq_sum_fin {α β : Type*} [AddCommMonoid β] (R : Finset α) (f : α → β) :
    ∑ r ∈ R, f r = ∑ i : Fin R.card, f (R.equivFin.symm i) := by
  rw [← Finset.sum_coe_sort R]
  exact (Equiv.sum_comp R.equivFin.symm (fun x => f x)).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.coeffs_eq_of_linearIndependent {k : ℕ} {rr : Fin k → ℕ → ℚ} (hli : LinearIndependent ℚ rr) {a b : Fin k → ℚ}
    (h : ∑ i, a i • rr i = ∑ i, b i • rr i) : a = b := by
  have := Fintype.linearIndependent_iff.1 hli (a - b) (by
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, h, sub_self])
  funext i; have := this i; simp only [Pi.sub_apply] at this; linarith

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.LatticeCoefficients
