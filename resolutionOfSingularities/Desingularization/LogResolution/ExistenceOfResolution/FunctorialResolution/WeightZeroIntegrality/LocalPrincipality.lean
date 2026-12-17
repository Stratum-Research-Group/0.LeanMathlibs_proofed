import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.Defs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.LocalPrincipality
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.mem_generatorLocus_iff {Y Z : Scheme.{u}} {m : Y ⟶ Z} {I : Z.IdealSheafData} {U : Z.Opens} {f : Γ(Z, U)} {y : Y} :
    y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocus m I U f ↔ ∃ (W : Y.affineOpens) (hW : W.1 ≤ m ⁻¹ᵁ U), y ∈ W.1 ∧
      (I.comap m).ideal W = Ideal.span {m.appLE U W.1 hW f} := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocus
  rw [TopologicalSpace.Opens.mem_sSup]
  constructor
  · rintro ⟨W, ⟨hW, hA, he⟩, hy⟩
    exact ⟨⟨W, hA⟩, hW, hy, he⟩
  · rintro ⟨W, hW, hy, he⟩
    exact ⟨W.1, ⟨hW, W.2, he⟩, hy⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.ideal_eq_span_map_of_le {Y : Scheme.{u}} (K : Y.IdealSheafData) {W W' : Y.affineOpens} (h : W' ≤ W) {k : Γ(Y, W.1)}
    (hk : K.ideal W = Ideal.span {k}) :
    K.ideal W' = Ideal.span {Y.presheaf.map (homOfLE (show W'.1 ≤ W.1 from h)).op k} := by
  rw [← K.map_ideal h, hk, Ideal.map_span, Set.image_singleton]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.ideal_comap_eq_span_appLE_of_le {Y Z : Scheme.{u}} {m : Y ⟶ Z} {I : Z.IdealSheafData} {U : Z.Opens} {f : Γ(Z, U)}
    {W W' : Y.affineOpens} (hW : W.1 ≤ m ⁻¹ᵁ U) (h : W' ≤ W)
    (he : (I.comap m).ideal W = Ideal.span {m.appLE U W.1 hW f}) :
    (I.comap m).ideal W' = Ideal.span {m.appLE U W'.1 ((show W'.1 ≤ W.1 from h).trans hW) f} := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.ideal_eq_span_map_of_le _ h he]
  congr 2
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.exists_affineOpen_principal_of_isEffectiveCartier {Y : Scheme.{u}} {K : Y.IdealSheafData} (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor K) {O : Y.Opens}
    {x : Y} (hx : x ∈ O) : ∃ W : Y.affineOpens, W.1 ≤ O ∧ x ∈ W.1 ∧
      ∃ k ∈ nonZeroDivisors Γ(Y, W.1), K.ideal W = Ideal.span {k} := by
  obtain ⟨U1, f, hx1, hf, hK1⟩ := hK x
  obtain ⟨s, hsle, hxs⟩ := U1.2.exists_basicOpen_le (V := U1.1 ⊓ O) ⟨x, hx1, hx⟩ hx1
  have hU' : Y.affineBasicOpen s ≤ U1 := Y.affineBasicOpen_le s
  refine ⟨Y.affineBasicOpen s, hsle.trans inf_le_right, hxs, _, ?_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.ideal_eq_span_map_of_le K hU' hK1⟩
  have := U1.2.isLocalization_basicOpen s
  exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers s) Γ(Y, Y.basicOpen s) hf

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.mem_nonZeroDivisors_of_span_eq {R : Type*} [CommRing R] {k H : R} (hk : k ∈ nonZeroDivisors R)
    (he : Ideal.span {H} = Ideal.span {k}) : H ∈ nonZeroDivisors R := by
  have h2 : k ∈ Ideal.span {H} := he.symm ▸ Ideal.mem_span_singleton_self k
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp h2
  rw [mem_nonZeroDivisors_iff_right] at hk ⊢
  intro z hz
  apply hk
  rw [← hb, mul_comm b, ← mul_assoc, hz, zero_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.span_eq_of_span_pow_eq {R : Type*} [CommRing R] {k H u : R} {n : ℕ} (hk : k ^ n ∈ nonZeroDivisors R)
    (hn : n ≠ 0) (hH : H ∈ Ideal.span {k}) (hu : IsUnit u) (he : Ideal.span {H ^ n * u} = Ideal.span {k ^ n}) :
    Ideal.span {H} = Ideal.span {k} := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hH
  have h2 : k ^ n ∈ Ideal.span {(c * k) ^ n * u} := he.symm ▸ Ideal.mem_span_singleton_self _
  obtain ⟨e, he'⟩ := Ideal.mem_span_singleton'.mp h2
  have h3 : k ^ n * (e * c ^ n * u) = k ^ n * 1 := by
    calc k ^ n * (e * c ^ n * u) = e * ((c * k) ^ n * u) := by rw [mul_pow]; ring
      _ = k ^ n * 1 := by rw [he', mul_one]
  have h4 : e * c ^ n * u = 1 := (mul_cancel_left_mem_nonZeroDivisors hk).mp h3
  have h5 : c ^ n * (e * u) = 1 := by rw [← h4]; ring
  have hc : IsUnit (c ^ n) := ⟨Units.mkOfMulEqOne (c ^ n) (e * u) h5, rfl⟩
  have hc' : IsUnit c := (isUnit_pow_iff hn).mp hc
  exact Ideal.span_singleton_mul_left_unit hc' k

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.isUnit_of_mul_eq_of_mem_span {R : Type*} [CommRing R] {a v j t : R} (ha : a ∈ nonZeroDivisors R) (hv : IsUnit v)
    (hj : j ∈ Ideal.span {a}) (he : a * v = j * t) : IsUnit t := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hj
  have h1 : a * v = a * (c * t) := by rw [he]; ring
  have h2 : v = c * t := (mul_cancel_left_mem_nonZeroDivisors ha).mp h1
  rw [h2] at hv
  exact isUnit_of_mul_isUnit_right hv

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.appLE_congr {Y Z : Scheme.{u}} {m m' : Y ⟶ Z} (hm : m = m') (U : Z.Opens) (W : Y.Opens)
    (e : W ≤ m ⁻¹ᵁ U) (e' : W ≤ m' ⁻¹ᵁ U) (x : Γ(Z, U)) : m.appLE U W e x = m'.appLE U W e' x := by
  subst hm
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.appLE_appLE_eq_appLE_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) {U : Z.Opens} {V : Y.Opens} {W : X.Opens}
    (e₁ : V ≤ g ⁻¹ᵁ U) (e₂ : W ≤ f ⁻¹ᵁ V) (e : W ≤ (f ≫ g) ⁻¹ᵁ U) (x : Γ(Z, U)) :
    f.appLE V W e₂ (g.appLE U V e₁ x) = (f ≫ g).appLE U W e x := by
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.LocalPrincipality
