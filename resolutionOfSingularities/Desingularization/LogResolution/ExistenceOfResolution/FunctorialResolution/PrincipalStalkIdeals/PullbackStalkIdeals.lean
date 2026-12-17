import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.IdealSheafPullbackPowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.StratificationData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.Defs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.PullbackStalkIdeals
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.exists_eq_span_of_mul_eq_span {B : Type u} [CommRing B] [IsDomain B] [IsLocalRing B] {I J : Ideal B} {c : B} (hc : c ≠ 0)
    (e : I * J = Ideal.span {c}) : ∃ a : B, a ≠ 0 ∧ I = Ideal.span {a} := by
  have hex : ∃ a ∈ I, ∃ b ∈ J, a * b ∉ maximalIdeal B * Ideal.span {c} := by
    by_contra hcon
    push Not at hcon
    have hle : I * J ≤ maximalIdeal B * Ideal.span {c} := Ideal.mul_le.mpr hcon
    have hcm : c ∈ maximalIdeal B * Ideal.span {c} := hle (e ▸ Ideal.mem_span_singleton_self c)
    obtain ⟨z, hz, hzc⟩ := Ideal.mem_mul_span_singleton.mp hcm
    have h1 : (1 - z) * c = 0 := by rw [sub_mul, one_mul, hzc, sub_self]
    have h2 : 1 - z = 0 := (mul_eq_zero.mp h1).resolve_right hc
    have h3 : z = 1 := by rw [sub_eq_zero] at h2; exact h2.symm
    exact (IsLocalRing.mem_maximalIdeal z).mp hz (h3 ▸ isUnit_one)
  obtain ⟨a, ha, b, hb, hab⟩ := hex
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp (e ▸ Ideal.mul_mem_mul ha hb)
  have hwu : IsUnit w := by
    by_contra hwn
    apply hab
    rw [← hw]
    exact Ideal.mul_mem_mul ((IsLocalRing.mem_maximalIdeal w).mpr hwn) (Ideal.mem_span_singleton_self c)
  obtain ⟨w', rfl⟩ := hwu
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hw
    exact hc ((mul_eq_zero.mp hw).resolve_left w'.ne_zero)
  refine ⟨a, ha0, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem I).mpr ha)⟩
  intro y hy
  obtain ⟨f, hf⟩ := Ideal.mem_span_singleton'.mp (e ▸ Ideal.mul_mem_mul hy hb)
  have h1 : y * ↑w' * c = a * f * c := by
    calc y * ↑w' * c = y * (↑w' * c) := by ring
      _ = y * (a * b) := by rw [hw]
      _ = a * (y * b) := by ring
      _ = a * (f * c) := by rw [hf]
      _ = a * f * c := by ring
  have h2 : y * ↑w' = a * f := mul_right_cancel₀ hc h1
  refine Ideal.mem_span_singleton'.mpr ⟨f * ↑w'⁻¹, ?_⟩
  calc f * ↑w'⁻¹ * a = a * f * ↑w'⁻¹ := by ring
    _ = y * ↑w' * ↑w'⁻¹ := by rw [h2]
    _ = y := by rw [mul_assoc, Units.mul_inv, mul_one]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.germ_ne_zero_of_mem_nonZeroDivisors {X : Scheme.{u}} (W : X.affineOpens) {x : X} (hx : x ∈ W.1) {f : Γ(X, W.1)}
    (hf : f ∈ nonZeroDivisors Γ(X, W.1)) : X.presheaf.germ W.1 x hx f ≠ 0 := by
  intro hgerm
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hx⟩ : W.1)
  have hl : IsLocalization.AtPrime (X.presheaf.stalk x) (W.2.primeIdealOf ⟨x, hx⟩).asIdeal :=
    W.2.isLocalization_stalk ⟨x, hx⟩
  obtain ⟨t, ht⟩ := (IsLocalization.map_eq_zero_iff
    (W.2.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl (X.presheaf.stalk x) f).mp hgerm
  have ht0 : (t : Γ(X, W.1)) = 0 := (mem_nonZeroDivisors_iff.mp hf).1 _ ((mul_comm _ _).trans ht)
  exact t.2 (ht0 ▸ Ideal.zero_mem _)

section
variable {X : Scheme.{u}}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.stalkIdeal (A : X.IdealSheafData) (x : X) : Ideal (X.presheaf.stalk x) :=
  Ideal.span {a | _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.IsGermOfIdealSection X A x a}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.pullbackStalkIdeal_eq_stalkIdeal_comap {Y : Scheme.{u}} (f : X ⟶ Y) (K : Y.IdealSheafData) (x : X) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.pullbackStalkIdeal f K x = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.stalkIdeal (K.comap f) x := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.exists_affineOpen_le_both {W W' : X.affineOpens} {x : X} (hx : x ∈ W.1) (hx' : x ∈ W'.1) :
    ∃ W'' : X.affineOpens, x ∈ W''.1 ∧ W'' ≤ W ∧ W'' ≤ W' := by
  obtain ⟨g, hg, hxg⟩ := W.2.exists_basicOpen_le (V := W'.1) ⟨x, hx'⟩ hx
  refine ⟨X.affineBasicOpen g, ?_, X.affineBasicOpen_le g, ?_⟩
  · simpa using hxg
  · intro y hy
    exact hg (by simpa using hy)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.map_mem_ideal_of_le (A : X.IdealSheafData) {W W'' : X.affineOpens} (h : W'' ≤ W) {s : Γ(X, W.1)} (hs : s ∈ A.ideal W) :
    X.presheaf.map (homOfLE h).op s ∈ A.ideal W'' :=
  A.ideal_le_comap_ideal h hs

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.germ_map_homOfLE {W W'' : X.affineOpens} (h : W'' ≤ W) {x : X} (hx : x ∈ W''.1) (s : Γ(X, W.1)) :
    X.presheaf.germ W''.1 x hx (X.presheaf.map (homOfLE h).op s) = X.presheaf.germ W.1 x (h hx) s :=
  TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE h) x hx s

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.stalkIdeal_eq_span_germ (A : X.IdealSheafData) {W0 : X.affineOpens} {x : X} (hx : x ∈ W0.1) {f : Γ(X, W0.1)}
    (e : A.ideal W0 = Ideal.span {f}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.stalkIdeal A x = Ideal.span {X.presheaf.germ W0.1 x hx f} := by
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨W, hxW, s, hs, rfl⟩
    obtain ⟨W'', hx'', h1, h2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.exists_affineOpen_le_both hxW hx
    have hs'' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.map_mem_ideal_of_le A h1 hs
    rw [← A.map_ideal h2, e, Ideal.map_span, Set.image_singleton] at hs''
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hs''
    have := congrArg (X.presheaf.germ W''.1 x hx'') hc
    rw [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.germ_map_homOfLE, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.germ_map_homOfLE] at this
    exact Ideal.mem_span_singleton'.mpr ⟨_, this⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.subset_span ⟨W0, hx, f, e ▸ Ideal.mem_span_singleton_self f, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.stalkIdeal_mul (A B : X.IdealSheafData) (x : X) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.stalkIdeal (A * B) x = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.stalkIdeal A x * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.stalkIdeal B x := by
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨W, hxW, s, hs, rfl⟩
    rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply] at hs
    have h1 := Ideal.mem_map_of_mem (X.presheaf.germ W.1 x hxW).hom hs
    rw [Ideal.map_mul] at h1
    refine Ideal.mul_mono ?_ ?_ h1
    · rw [Ideal.map_le_iff_le_comap]
      intro t ht
      exact Ideal.subset_span ⟨W, hxW, t, ht, rfl⟩
    · rw [Ideal.map_le_iff_le_comap]
      intro t ht
      exact Ideal.subset_span ⟨W, hxW, t, ht, rfl⟩
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.stalkIdeal, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.stalkIdeal, Ideal.span_mul_span']
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨_, ⟨W, hxW, s, hs, rfl⟩, _, ⟨W', hxW', t, ht, rfl⟩, rfl⟩
    obtain ⟨W'', hx'', h1, h2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.exists_affineOpen_le_both hxW hxW'
    refine Ideal.subset_span ⟨W'', hx'', X.presheaf.map (homOfLE h1).op s * X.presheaf.map (homOfLE h2).op t, ?_, ?_⟩
    · rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
      exact Ideal.mul_mem_mul (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.map_mem_ideal_of_le A h1 hs) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.map_mem_ideal_of_le B h2 ht)
    · rw [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.germ_map_homOfLE, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.germ_map_homOfLE]

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.towerStalkIdealsPrincipal (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.TowerStalkIdealsPrincipal.{u} p := by
  intro Tr κ Er U hH hC x
  have hI2 : U.I2 = U.Ka * U.Kb := by
    apply Scheme.IdealSheafData.ext
    funext W
    rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
    exact hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 W
  have hreg : IsRegularLocalRing ((U.T2.level κ.L').2.V.presheaf.stalk x) := (U.T2.level κ.L').2.crs.2.2.2.2.1 x
  have : IsDomain ((U.T2.level κ.L').2.V.presheaf.stalk x) := _root_.IsRegularLocalRing.isDomain _
  obtain ⟨W0, f, hxW0, hf, e⟩ := hC x
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.stalkIdeal_eq_span_germ _ hxW0 e
  rw [hI2, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.idealSheaf_comap_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.stalkIdeal_mul] at h1
  have hc := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.germ_ne_zero_of_mem_nonZeroDivisors W0 hxW0 hf
  obtain ⟨d1, h1', e1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.exists_eq_span_of_mul_eq_span hc h1
  obtain ⟨d2, h2', e2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.exists_eq_span_of_mul_eq_span hc ((mul_comm _ _).trans h1)
  exact ⟨d1, d2, h1', h2', e1, e2⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.PullbackStalkIdeals
