import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularBlowupSmoothPullback.RegularityUnderSmoothMaps
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.DerivativeIdeal.IdealSheafOrder
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.Existence
open AlgebraicGeometry CategoryTheory Opposite

universe u

section

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.sectionIdeal (V : Scheme.{u}) (J : ∀ x : V, Ideal (V.presheaf.stalk x)) (W : V.Opens) :
    Ideal Γ(V, W) :=
  ⨅ y : W, (J y.1).comap (V.presheaf.germ W y.1 y.2).hom

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.mem_sectionIdeal {V : Scheme.{u}} {J : ∀ x : V, Ideal (V.presheaf.stalk x)} {W : V.Opens} {t : Γ(V, W)} :
    t ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.sectionIdeal V J W ↔ ∀ (y : V) (hy : y ∈ W), V.presheaf.germ W y hy t ∈ J y := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.sectionIdeal, Submodule.mem_iInf, Ideal.mem_comap]
  exact ⟨fun h y hy => h ⟨y, hy⟩, fun h y => h y.1 y.2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.exists_pow_mul_germ_mem {V : Scheme.{u}} (J : ∀ x : V, Ideal (V.presheaf.stalk x)) (U W Uy : V.Opens)
    (hW : IsAffineOpen W) (hWU : W ≤ U) (hWy : W ≤ Uy) (s : Finset Γ(V, Uy))
    (hs : ∀ (z : V) (hz : z ∈ Uy), J z = Ideal.span ((V.presheaf.germ Uy z hz).hom '' ↑s))
    (f t : Γ(V, U)) (ht : ∀ (z : V) (hz : z ∈ U), z ∈ V.basicOpen f → V.presheaf.germ U z hz t ∈ J z) :
    ∃ N : ℕ, ∀ (z : V) (hz : z ∈ W), V.presheaf.germ U z (hWU hz) (f ^ N * t) ∈ J z := by
  classical
  let K : Ideal Γ(V, W) := Ideal.span ((V.presheaf.map (homOfLE hWy).op).hom '' ↑s)
  have hK : ∀ (z : V) (hz : z ∈ W), J z = K.map (V.presheaf.germ W z hz).hom := by
    intro z hz
    rw [hs z (hWy hz), Ideal.map_span, Set.image_image]
    congr 1
    refine Set.image_congr fun a _ => ?_
    exact (V.presheaf.germ_res_apply (homOfLE hWy) z hz a).symm
  have hres : ∀ (z : V) (hz : z ∈ W) (x : Γ(V, U)),
      V.presheaf.germ W z hz (V.presheaf.map (homOfLE hWU).op x) = V.presheaf.germ U z (hWU hz) x :=
    fun z hz x => V.presheaf.germ_res_apply (homOfLE hWU) z hz x
  let fW : Γ(V, W) := V.presheaf.map (homOfLE hWU).op f
  let tW : Γ(V, W) := V.presheaf.map (homOfLE hWU).op t
  have hD : IsAffineOpen (V.basicOpen fW) := hW.basicOpen fW
  have hDle : V.basicOpen fW ≤ W := V.basicOpen_le fW
  have hDf : V.basicOpen fW = W ⊓ V.basicOpen f := V.basicOpen_res f (homOfLE hWU).op
  have := hW.isLocalization_basicOpen fW
  have hmem : algebraMap Γ(V, W) Γ(V, V.basicOpen fW) tW ∈ K.map (algebraMap Γ(V, W) Γ(V, V.basicOpen fW)) := by
    rw [hD.mem_ideal_iff]
    intro z hz
    rw [Ideal.map_map]
    have e2 : (V.presheaf.germ (V.basicOpen fW) z hz).hom.comp (algebraMap Γ(V, W) Γ(V, V.basicOpen fW)) =
        (V.presheaf.germ W z (hDle hz)).hom :=
      RingHom.ext fun a => V.presheaf.germ_res_apply (homOfLE hDle) z hz a
    have e1 : V.presheaf.germ (V.basicOpen fW) z hz (algebraMap Γ(V, W) Γ(V, V.basicOpen fW) tW) =
        V.presheaf.germ U z (hWU (hDle hz)) t := by
      rw [← hres z (hDle hz) t]
      exact V.presheaf.germ_res_apply (homOfLE hDle) z hz tW
    rw [e2, e1, ← hK z (hDle hz)]
    have hz' := hz
    rw [hDf] at hz'
    exact ht z _ hz'.2
  obtain ⟨⟨⟨a, ha⟩, ⟨_, n, rfl⟩⟩, hx⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers fW) Γ(V, V.basicOpen fW)).mp hmem
  simp only at hx
  rw [← map_mul, IsLocalization.eq_iff_exists (Submonoid.powers fW)] at hx
  obtain ⟨⟨_, m, rfl⟩, hc⟩ := hx
  simp only at hc
  refine ⟨m + n, fun z hz => ?_⟩
  have hin : V.presheaf.map (homOfLE hWU).op (f ^ (m + n) * t) ∈ K := by
    have e : V.presheaf.map (homOfLE hWU).op (f ^ (m + n) * t) = fW ^ m * a := by
      rw [map_mul, map_pow, ← hc]
      show fW ^ (m + n) * tW = fW ^ m * (tW * fW ^ n)
      ring
    rw [e]
    exact K.mul_mem_left _ ha
  have h := Ideal.mem_map_of_mem (V.presheaf.germ W z hz).hom hin
  rw [← hK z hz] at h
  have e3 := hres z hz (f ^ (m + n) * t)
  exact e3 ▸ h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.exists_pow_mul_mem_sectionIdeal {V : Scheme.{u}} (J : ∀ x : V, Ideal (V.presheaf.stalk x)) (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.IsLocallyGenerated V J) (U : V.affineOpens)
    (f t : Γ(V, U.1)) (ht : ∀ (z : V) (hz : z ∈ U.1), z ∈ V.basicOpen f → V.presheaf.germ U.1 z hz t ∈ J z) :
    ∃ N : ℕ, f ^ N * t ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.sectionIdeal V J U.1 := by
  classical
  have hloc : ∀ y : U.1, ∃ (W : V.Opens) (_ : IsAffineOpen W) (_ : y.1 ∈ W) (hWU : W ≤ U.1), ∃ N : ℕ,
      ∀ (z : V) (hz : z ∈ W), V.presheaf.germ U.1 z (hWU hz) (f ^ N * t) ∈ J z := by
    intro y
    obtain ⟨Uy, hyU, s, hs⟩ := hJ y.1
    obtain ⟨_, ⟨W, hW, rfl⟩, hyW, hWle⟩ := V.isBasis_affineOpens.exists_subset_of_mem_open
      (show y.1 ∈ ((U.1 ⊓ Uy.1 : V.Opens) : Set V) from ⟨y.2, hyU⟩) (U.1 ⊓ Uy.1).isOpen
    have hWU : W ≤ U.1 := fun z hz => (hWle hz).1
    have hWy : W ≤ Uy.1 := fun z hz => (hWle hz).2
    obtain ⟨N, hN⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.exists_pow_mul_germ_mem J U.1 W Uy.1 hW hWU hWy s hs f t ht
    exact ⟨W, hW, hyW, hWU, N, hN⟩
  choose W hWa hyW hWU N hN using hloc
  obtain ⟨T, hT⟩ := U.2.isCompact.elim_finite_subcover (fun y : U.1 => (W y : Set V)) (fun y => (W y).isOpen)
    (fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hyW _⟩)
  refine ⟨∑ y ∈ T, N y, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.mem_sectionIdeal.mpr fun z hz => ?_⟩
  obtain ⟨y, hyT, hzy⟩ := Set.mem_iUnion₂.mp (hT hz)
  have hle : N y ≤ ∑ y ∈ T, N y := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hyT
  have h := hN y z hzy
  rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, map_mul]
  exact Ideal.mul_mem_left _ _ h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.idealSheafOfStalks_exists : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.IdealSheafOfStalksExists.{u} := by
  intro V J hJ
  let I : V.IdealSheafData :=
    { ideal := fun U => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.sectionIdeal V J U.1
      map_ideal_basicOpen := fun U f => by
        show Ideal.map _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.sectionIdeal V J U.1) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.sectionIdeal V J (V.basicOpen f)
        apply le_antisymm
        · rw [Ideal.map_le_iff_le_comap]
          intro t ht
          rw [Ideal.mem_comap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.mem_sectionIdeal]
          intro y hy
          rw [V.presheaf.germ_res_apply]
          exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.mem_sectionIdeal.mp ht y _
        · intro t' ht'
          have := U.2.isLocalization_basicOpen f
          obtain ⟨⟨t, _, n, rfl⟩, hx⟩ := IsLocalization.surj (Submonoid.powers f) t'
          simp only at hx
          have htD : ∀ (z : V) (hz : z ∈ U.1), z ∈ V.basicOpen f → V.presheaf.germ U.1 z hz t ∈ J z := by
            intro z hz hzf
            have h1 : V.presheaf.germ (V.basicOpen f) z hzf
                (algebraMap Γ(V, U.1) Γ(V, V.basicOpen f) t) ∈ J z := by
              rw [← hx, map_mul]
              exact Ideal.mul_mem_right _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.mem_sectionIdeal.mp ht' z hzf)
            have h2 : V.presheaf.germ (V.basicOpen f) z hzf
                (V.presheaf.map (homOfLE (V.basicOpen_le f)).op t) ∈ J z := h1
            rwa [V.presheaf.germ_res_apply] at h2
          obtain ⟨N, hN⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.exists_pow_mul_mem_sectionIdeal J hJ U f t htD
          have h1 : algebraMap Γ(V, U.1) Γ(V, V.basicOpen f) (f ^ N * t) ∈
              (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.sectionIdeal V J U.1).map (algebraMap Γ(V, U.1) Γ(V, V.basicOpen f)) := Ideal.mem_map_of_mem _ hN
          have e : t' * algebraMap Γ(V, U.1) Γ(V, V.basicOpen f) (f ^ (N + n)) =
              algebraMap Γ(V, U.1) Γ(V, V.basicOpen f) (f ^ N * t) := by
            rw [pow_add, map_mul, map_mul, ← hx]
            ring
          have hu : IsUnit (algebraMap Γ(V, U.1) Γ(V, V.basicOpen f) (f ^ (N + n))) := by
            rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit f).pow _
          rw [← e] at h1
          exact (Ideal.mul_unit_mem_iff_mem _ hu).mp h1 }
  refine ⟨I, fun x => ?_⟩
  obtain ⟨U, hxU, s, hs⟩ := hJ x
  rw [_root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal_eq_map_germ I x U hxU]
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro t ht
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.mem_sectionIdeal.mp ht x hxU
  · rw [hs x hxU, Ideal.span_le]
    rintro _ ⟨a, ha, rfl⟩
    apply Ideal.mem_map_of_mem
    show a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.sectionIdeal V J U.1
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.mem_sectionIdeal]
    intro y hy
    rw [hs y hy]
    exact Ideal.subset_span ⟨a, ha, rfl⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.Existence
