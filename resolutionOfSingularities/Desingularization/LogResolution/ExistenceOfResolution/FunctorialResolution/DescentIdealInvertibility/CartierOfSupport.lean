import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.LocallyPrincipalNonZeroDivisor
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealInvertibility.CartierOfSupport
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealInvertibility.exists_pow_eq_mul_of_basicOpen_le {X : Scheme.{u}} (V : X.affineOpens) (e t : Γ(X, V.1))
    (h : X.basicOpen t ≤ X.basicOpen e) : ∃ (n : ℕ) (a : Γ(X, V.1)), a * e = t ^ n := by
  have h' : PrimeSpectrum.basicOpen t ≤ PrimeSpectrum.basicOpen e := by
    rw [← V.2.fromSpec_preimage_basicOpen, ← V.2.fromSpec_preimage_basicOpen]
    exact fun x hx => h hx
  rw [PrimeSpectrum.basicOpen_le_basicOpen_iff] at h'
  obtain ⟨n, hn⟩ := h'
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hn
  exact ⟨n, a, ha⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealInvertibility.isEffectiveCartier_of_support_in_zeroLocus {X : Scheme.{u}} (I M : X.IdealSheafData) (t : Γ(X, ⊤)) (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor M)
    (hsupp : (M.support : Set X) ⊆ X.zeroLocus (U := ⊤) {t})
    (hsat : ∀ (W : X.affineOpens) (g : Γ(X, W.1)),
      X.presheaf.map (homOfLE le_top).op t * g ∈ I.ideal W → g ∈ I.ideal W) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (M.comap I.subschemeι) := by
  intro z
  obtain ⟨V, e, hxV, he, hMV⟩ := hM (I.subschemeι z)
  set tV : Γ(X, V.1) := X.presheaf.map (homOfLE le_top).op t with htV
  have hle : X.basicOpen tV ≤ X.basicOpen e := by
    intro y hy
    have hyV : y ∈ V.1 := X.basicOpen_le tV hy
    by_contra hye
    have hys : y ∈ M.support := by
      rw [Scheme.IdealSheafData.mem_support_iff_of_mem hyV, hMV, Scheme.mem_zeroLocus_iff]
      intro f hf
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hf
      rw [Scheme.basicOpen_mul]
      exact fun h => hye h.2
    have h1 := hsupp hys
    rw [Scheme.mem_zeroLocus_iff] at h1
    have h2 : y ∈ X.basicOpen t := by
      have : X.basicOpen tV = V.1 ⊓ X.basicOpen t := Scheme.basicOpen_res _ _ _
      rw [this] at hy
      exact hy.2
    exact h1 t rfl h2
  obtain ⟨n, a, ha⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealInvertibility.exists_pow_eq_mul_of_basicOpen_le V e tV hle
  let U : I.subscheme.affineOpens := ⟨I.subschemeι ⁻¹ᵁ V.1, V.2.preimage I.subschemeι⟩
  let φ := (I.subschemeι.app V.1).hom
  have hsurj : Function.Surjective φ := I.subschemeι_app_surjective V
  have hker : RingHom.ker φ = I.ideal V := I.ker_subschemeι_app V
  have htnzd : φ tV ∈ nonZeroDivisors Γ(I.subscheme, U.1) := by
    rw [mem_nonZeroDivisors_iff_right]
    intro y hy
    obtain ⟨y0, rfl⟩ := hsurj y
    rw [← map_mul, ← RingHom.mem_ker, hker, mul_comm] at hy
    have := hsat V y0 hy
    rw [← hker, RingHom.mem_ker] at this
    exact this
  have henzd : φ e ∈ nonZeroDivisors Γ(I.subscheme, U.1) := by
    rw [mem_nonZeroDivisors_iff_right]
    intro y hy
    have hp : y * φ tV ^ n = 0 := by
      rw [← map_pow, ← ha, map_mul, mul_comm (φ a), ← mul_assoc, hy, zero_mul]
    exact mem_nonZeroDivisors_iff_right.1 (pow_mem htnzd n) y hp
  refine ⟨U, φ e, hxV, henzd, ?_⟩
  have key := M.comap_ideal_eq_map_appLE I.subschemeι V U le_rfl
  rw [hMV, Ideal.map_span, Set.image_singleton] at key
  rw [key, Scheme.Hom.appLE_eq_app]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealInvertibility.CartierOfSupport
