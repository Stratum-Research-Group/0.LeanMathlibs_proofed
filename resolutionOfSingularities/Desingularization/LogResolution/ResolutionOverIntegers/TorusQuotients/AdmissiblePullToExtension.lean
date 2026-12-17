import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryNormBound
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u

namespace IdealOfSpan
section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

def idealOfSpan (R : Subalgebra k K') (I : Set K') : Ideal R :=
  (Submodule.span R I).comap (Algebra.linearMap R K')

theorem mem_radicalIn_of_mem_radical {R : Subalgebra k K'} {I : Set K'} {x : K'} (hx : x ∈ R)
    (h : (⟨x, hx⟩ : R) ∈ (idealOfSpan R I).radical) : x ∈ radicalIn R I := by
  obtain ⟨n, hn⟩ := h
  refine ⟨hx, n, ?_⟩
  have : ((⟨x, hx⟩ ^ n : R) : K') ∈ Submodule.span R I := hn
  unfold spanIn; simpa using this

theorem dominates_comapBase {R R1 : Subalgebra k K'} (h : Dominates R R1) : Dominates (comapBase (K := K) R) (comapBase R1) := by
  refine ⟨fun x hx => h.1 hx, ?_⟩
  rintro x ⟨hx, hnu⟩
  have hx' : algebraMap K K' x ∈ R1 := by simpa [comapBase] using hx
  have hnu' : ¬ IsUnitIn R1 (algebraMap K K' x) := by
    rintro ⟨-, h0, hi⟩
    apply hnu
    refine ⟨hx, fun h0' => h0 (by rw [h0', map_zero]), ?_⟩
    simpa [comapBase, map_inv₀] using hi
  obtain ⟨hxR, hnuR⟩ := h.2 ⟨hx', hnu'⟩
  refine ⟨by simpa [comapBase] using hxR, ?_⟩
  rintro ⟨-, h0, hi⟩
  apply hnuR
  refine ⟨hxR, fun h0' => h0 ((map_eq_zero_iff _ (algebraMap K K').injective).1 h0'), ?_⟩
  have : x⁻¹ ∈ comapBase (K := K) R := hi
  simpa [comapBase, map_inv₀] using this

theorem dominates_trans {A B C : Subalgebra k K} (h1 : Dominates A B) (h2 : Dominates B C) : Dominates A C :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
end
end IdealOfSpan

section
variable (k : Type u) [CommRing k]
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealOfSpan

theorem pullToExtensionIsAdmissible_of_isCoherentHomogeneous (hCoherentHomogeneous : PullToExtensionIsCoherentHomogeneous k) : PullToExtensionIsAdmissible k := by
  intro K K' _ _ _ _ _ _ _ _ F₀ l X' N J _ hJ hpow
  obtain ⟨hI, hV⟩ := hCoherentHomogeneous K K' F₀ l X' J hJ
  refine ⟨hI, hV, ?_⟩
  intro R hR f hf
  let 𝔯 := (idealOfSpan R (pullToExtension F₀.X J R)).radical
  have hgen : ∀ RB ∈ F₀.X, Dominates (comapBase R) RB → ∀ g ∈ F₀.π RB, ∃ h : algebraMap K K' g ∈ R,
      (⟨_, h⟩ : R) ∈ 𝔯 := by
    intro RB hRB hd g hg
    have hgR : algebraMap K K' g ∈ R := by
      have : g ∈ comapBase R := hd.1 (subset_of_isCoherentIdeal F₀.var F₀.idl hRB hg)
      simpa [comapBase] using this
    refine ⟨hgR, N - 1, ?_⟩
    show ((⟨_, hgR⟩ ^ (N - 1) : R) : K') ∈ Submodule.span R (pullToExtension F₀.X J R)
    apply Submodule.subset_span
    simp only [SubmonoidClass.mk_pow, ← map_pow]
    apply Submodule.subset_span
    refine ⟨g ^ (N - 1), ⟨RB, hRB, hd, hpow RB hRB ?_⟩, rfl⟩
    exact Submodule.pow_mem_pow _ (Submodule.subset_span hg) _
  have hPr : ∀ x ∈ spanIn R {f | ∃ R1 ∈ X'.F.X, Dominates R R1 ∧ f ∈ X'.F.π R1}, ∃ h : x ∈ R, (⟨x, h⟩ : R) ∈ 𝔯 := by
    intro x hx
    unfold spanIn at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨R1, hR1, hd1, hy1⟩ := hy
      rw [X'.piEq R1 hR1] at hy1
      unfold pullToExtension spanIn at hy1
      induction hy1 using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨g, ⟨RB, hRB, hdB, hg⟩, rfl⟩ := hz
        exact hgen RB hRB (dominates_trans (dominates_comapBase hd1) hdB) g hg
      | zero => exact ⟨R.zero_mem, 𝔯.zero_mem⟩
      | add a b _ _ ha hb =>
        obtain ⟨ha1, ha2⟩ := ha
        obtain ⟨hb1, hb2⟩ := hb
        exact ⟨R.add_mem ha1 hb1, 𝔯.add_mem ha2 hb2⟩
      | smul r a _ ha =>
        obtain ⟨ha1, ha2⟩ := ha
        have hr : (r : K') ∈ R := hd1.1 r.2
        refine ⟨by rw [Subalgebra.smul_def, smul_eq_mul]; exact R.mul_mem hr ha1, ?_⟩
        have := 𝔯.mul_mem_left ⟨r, hr⟩ ha2
        convert this using 1
    | zero => exact ⟨R.zero_mem, 𝔯.zero_mem⟩
    | add a b _ _ ha hb =>
      obtain ⟨ha1, ha2⟩ := ha
      obtain ⟨hb1, hb2⟩ := hb
      exact ⟨R.add_mem ha1 hb1, 𝔯.add_mem ha2 hb2⟩
    | smul r a _ ha =>
      obtain ⟨ha1, ha2⟩ := ha
      refine ⟨by rw [Subalgebra.smul_def, smul_eq_mul]; exact R.mul_mem r.2 ha1, ?_⟩
      have := 𝔯.mul_mem_left r ha2
      convert this using 1
  obtain ⟨h1, h2⟩ := hPr f hf
  exact mem_radicalIn_of_mem_radical h1 h2

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
