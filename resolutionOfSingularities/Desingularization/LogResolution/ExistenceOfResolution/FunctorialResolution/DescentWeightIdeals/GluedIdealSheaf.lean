import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.GluedIdealSheaf
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

section

variable {X : Scheme.{u}}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.idealOfStalkIdeals (𝒥 : ∀ x : X, Ideal (X.presheaf.stalk x)) (V : X.Opens) : Ideal Γ(X, V) :=
  ⨅ (y : X) (hy : y ∈ V), (𝒥 y).comap (X.presheaf.germ V y hy).hom

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.mem_idealOfStalkIdeals {𝒥 : ∀ x : X, Ideal (X.presheaf.stalk x)} {V : X.Opens} {s : Γ(X, V)} :
    s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.idealOfStalkIdeals 𝒥 V ↔ ∀ y (hy : y ∈ V), X.presheaf.germ V y hy s ∈ 𝒥 y := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.idealOfStalkIdeals]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.GeneratesStalkIdeals (𝒥 : ∀ x : X, Ideal (X.presheaf.stalk x)) (U : X.Opens) (L : Ideal Γ(X, U)) : Prop :=
  ∀ y (hy : y ∈ U), L.map (X.presheaf.germ U y hy).hom = 𝒥 y

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.LocallyGenerated (𝒥 : ∀ x : X, Ideal (X.presheaf.stalk x)) : Prop :=
  ∀ x : X, ∃ (U : X.Opens) (L : Ideal Γ(X, U)), x ∈ U ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.GeneratesStalkIdeals 𝒥 U L

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.GeneratesStalkIdeals.restrict {𝒥 : ∀ x : X, Ideal (X.presheaf.stalk x)} {U : X.Opens} {L : Ideal Γ(X, U)} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.GeneratesStalkIdeals 𝒥 U L)
    {W : X.Opens} (hWU : W ≤ U) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.GeneratesStalkIdeals 𝒥 W (L.map (X.presheaf.map (homOfLE hWU).op).hom) := by
  intro y hy
  rw [Ideal.map_map, ← CommRingCat.hom_comp, X.presheaf.germ_res]
  exact h y (hWU hy)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.exists_pow_mul_mem_of_germs_mem {𝒥 : ∀ x : X, Ideal (X.presheaf.stalk x)} {W : X.Opens} (hW : IsAffineOpen W)
    {L : Ideal Γ(X, W)} (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.GeneratesStalkIdeals 𝒥 W L) (T f : Γ(X, W))
    (hT : ∀ z (hz : z ∈ X.basicOpen f), X.presheaf.germ W z (X.basicOpen_le f hz) T ∈ 𝒥 z) :
    ∃ m : ℕ, f ^ m * T ∈ L := by
  have hloc := hW.isLocalization_basicOpen f
  have h1 : algebraMap Γ(X, W) Γ(X, X.basicOpen f) T ∈ L.map (algebraMap Γ(X, W) Γ(X, X.basicOpen f)) := by
    rw [(hW.basicOpen f).mem_ideal_iff]
    intro z hz
    have e := (hL.restrict (X.basicOpen_le f)) z hz
    rw [RingHom.algebraMap_toAlgebra]
    erw [e]
    rw [← CommRingCat.comp_apply, X.presheaf.germ_res]
    exact hT z hz
  obtain ⟨⟨l, ⟨_, k, rfl⟩⟩, hl⟩ := (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers f) _).mp h1
  rw [← map_mul] at hl
  obtain ⟨⟨_, j, rfl⟩, hj⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers f) _).mp hl
  refine ⟨j + k, ?_⟩
  have e : f ^ (j + k) * T = f ^ j * l := by
    simp only at hj; rw [pow_add, mul_assoc, mul_comm (f ^ k), hj]
  rw [e]; exact L.mul_mem_left _ l.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.germ_basicOpen_restrict {V : X.Opens} (f t : Γ(X, V)) (z : X) (hz : z ∈ X.basicOpen f) :
    X.presheaf.germ (X.basicOpen f) z hz
      ((X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom t) = X.presheaf.germ V z (X.basicOpen_le f hz) t :=
  X.presheaf.germ_res_apply _ _ _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.idealOfStalkIdeals_map_germ {𝒥 : ∀ x : X, Ideal (X.presheaf.stalk x)} (hloc : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.LocallyGenerated 𝒥) {V : X.Opens} (hV : IsAffineOpen V)
    (x : X) (hx : x ∈ V) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.idealOfStalkIdeals 𝒥 V).map (X.presheaf.germ V x hx).hom = 𝒥 x := by
  apply le_antisymm
  · exact Ideal.map_le_iff_le_comap.2 fun s hs => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.mem_idealOfStalkIdeals.1 hs) x hx
  obtain ⟨U, J, hxU, hJ⟩ := hloc x
  rw [← hJ x hxU, Ideal.map_le_iff_le_comap]
  intro a ha
  simp only [Ideal.mem_comap]
  obtain ⟨f, hfU, hxf⟩ := hV.exists_basicOpen_le ⟨x, hxU⟩ hx
  have hlocf := hV.isLocalization_basicOpen f
  obtain ⟨⟨t, ⟨_, n, rfl⟩⟩, ht⟩ := IsLocalization.surj (Submonoid.powers f)
    ((X.presheaf.map (homOfLE hfU).op).hom a)
  simp only [RingHom.algebraMap_toAlgebra] at ht
  have hgt : ∀ z (hz : z ∈ X.basicOpen f), X.presheaf.germ V z (X.basicOpen_le f hz) t =
      X.presheaf.germ U z (hfU hz) a * X.presheaf.germ V z (X.basicOpen_le f hz) (f ^ n) := by
    intro z hz
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.germ_basicOpen_restrict f t z hz, ← ht, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.germ_basicOpen_restrict]
    congr 1
    exact X.presheaf.germ_res_apply _ _ _ _
  have htD : ∀ z (hz : z ∈ X.basicOpen f), X.presheaf.germ V z (X.basicOpen_le f hz) t ∈ 𝒥 z := by
    intro z hz
    rw [hgt z hz, ← hJ z (hfU hz)]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ha)
  have hy : ∀ y : V, ∃ (h : Γ(X, V)) (m : ℕ), y.1 ∈ X.basicOpen h ∧
      ∀ z (hz : z ∈ X.basicOpen h), X.presheaf.germ V z (X.basicOpen_le h hz) (f ^ m * t) ∈ 𝒥 z := by
    intro y
    obtain ⟨Uy, Ly, hyU, hLy⟩ := hloc y.1
    obtain ⟨h, hhU, hyh⟩ := hV.exists_basicOpen_le ⟨y.1, hyU⟩ y.2
    have hW := hV.basicOpen h
    have hLW := hLy.restrict hhU
    obtain ⟨m, hm⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.exists_pow_mul_mem_of_germs_mem hW hLW ((X.presheaf.map (homOfLE (X.basicOpen_le h)).op).hom t)
      ((X.presheaf.map (homOfLE (X.basicOpen_le h)).op).hom f) (by
      intro z hz
      have hz' : z ∈ X.basicOpen h ⊓ X.basicOpen f := by
        rw [← Scheme.basicOpen_res]; exact hz
      convert htD z hz'.2 using 1
      exact X.presheaf.germ_res_apply _ _ _ _)
    refine ⟨h, m, hyh, fun z hz => ?_⟩
    rw [← X.presheaf.germ_res_apply (homOfLE (X.basicOpen_le h)) z hz, ← hLW z hz, map_mul, map_pow]
    exact Ideal.mem_map_of_mem _ hm
  choose h m hyh hm using hy
  obtain ⟨T, hT⟩ := hV.isCompact.elim_finite_subcover (fun y : V => (X.basicOpen (h y) : Set X))
    (fun y => (X.basicOpen (h y)).isOpen) (fun z hz => Set.mem_iUnion.2 ⟨⟨z, hz⟩, hyh ⟨z, hz⟩⟩)
  have hs : f ^ (T.sup m) * t ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.idealOfStalkIdeals 𝒥 V := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.mem_idealOfStalkIdeals.2 fun z hz => by
    obtain ⟨i, hiT, hzi⟩ : ∃ i ∈ T, z ∈ X.basicOpen (h i) := by simpa using hT hz
    have e : f ^ (T.sup m) * t = f ^ (T.sup m - m i) * (f ^ m i * t) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (Finset.le_sup hiT)]
    rw [e, map_mul]
    exact Ideal.mul_mem_left _ _ (hm i z hzi)
  have hmem := Ideal.mem_map_of_mem (X.presheaf.germ V x hx).hom hs
  have hu : IsUnit (X.presheaf.germ V x hx (f ^ (T.sup m + n))) := by
    rw [map_pow]; exact ((X.mem_basicOpen f x hx).1 hxf).pow _
  rw [map_mul, map_pow, hgt x hxf] at hmem
  have e2 : X.presheaf.germ V x hx f ^ T.sup m * (X.presheaf.germ U x hxU a * X.presheaf.germ V x hx (f ^ n)) =
      X.presheaf.germ U x hxU a * X.presheaf.germ V x hx (f ^ (T.sup m + n)) := by
    rw [map_pow, map_pow, pow_add]; ring
  rw [e2] at hmem
  exact (Ideal.mul_unit_mem_iff_mem _ hu).1 hmem

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.gluedIdealSheaf {𝒥 : ∀ x : X, Ideal (X.presheaf.stalk x)} (hloc : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.LocallyGenerated 𝒥) : X.IdealSheafData where
  ideal U := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.idealOfStalkIdeals 𝒥 U.1
  map_ideal_basicOpen U f := by
    change Ideal.map _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.idealOfStalkIdeals 𝒥 U.1) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.idealOfStalkIdeals 𝒥 (X.basicOpen f)
    rw [(U.2.basicOpen f).ideal_ext_iff]
    intro z hz
    rw [Ideal.map_map, ← CommRingCat.hom_comp, X.presheaf.germ_res, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.idealOfStalkIdeals_map_germ hloc U.2,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.idealOfStalkIdeals_map_germ hloc (U.2.basicOpen f)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.gluedIdealSheaf_ideal {𝒥 : ∀ x : X, Ideal (X.presheaf.stalk x)} (hloc : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.LocallyGenerated 𝒥) (U : X.affineOpens)
    {L : Ideal Γ(X, U.1)} (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.GeneratesStalkIdeals 𝒥 U.1 L) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.gluedIdealSheaf hloc).ideal U = L := by
  show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.idealOfStalkIdeals 𝒥 U.1 = L
  rw [U.2.ideal_ext_iff]
  intro z hz
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.idealOfStalkIdeals_map_germ hloc U.2, hL z hz]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.exists_idealSheaf_of_compatible_cover (𝒰 : Set X.affineOpens) (J : ∀ U : X.affineOpens, Ideal Γ(X, U.1))
    (hcov : ∀ x : X, ∃ U ∈ 𝒰, x ∈ U.1)
    (hcomp : ∀ U ∈ 𝒰, ∀ U' ∈ 𝒰, ∀ x (hx : x ∈ U.1) (hx' : x ∈ U'.1),
      (J U).map (X.presheaf.germ U.1 x hx).hom = (J U').map (X.presheaf.germ U'.1 x hx').hom) :
    ∃ I : X.IdealSheafData, ∀ U ∈ 𝒰, I.ideal U = J U := by
  choose c hc hxc using hcov
  let 𝒥 : ∀ x : X, Ideal (X.presheaf.stalk x) := fun x => (J (c x)).map (X.presheaf.germ (c x).1 x (hxc x)).hom
  have hG : ∀ U ∈ 𝒰, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.GeneratesStalkIdeals 𝒥 U.1 (J U) := fun U hU y hy => hcomp U hU (c y) (hc y) y hy (hxc y)
  have hloc : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.LocallyGenerated 𝒥 := fun x => ⟨(c x).1, J (c x), hxc x, hG _ (hc x)⟩
  exact ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.gluedIdealSheaf hloc, fun U hU => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.gluedIdealSheaf_ideal hloc U (hG U hU)⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.GluedIdealSheaf
