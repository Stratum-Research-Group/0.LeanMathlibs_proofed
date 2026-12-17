import Desingularization.FunctorialResolution.Ingredients.NormalizationSections
import Desingularization.FunctorialResolution.ConductorPowers.ConductorBound
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.FunctorialResolution.ConductorPowers

def IsPulledBackOver {S N : Scheme.{u}} (ν : N ⟶ S) [IsAffineHom ν] (P : N.IdealSheafData) (V : S.affineOpens) : Prop :=
  ∀ y ∈ P.ideal ⟨ν ⁻¹ᵁ V.1, V.2.preimage ν⟩, ∃ x, (ν.app V.1).hom x = y

theorem app_presheaf_map_apply {S N : Scheme.{u}} (ν : N ⟶ S) {V D : S.Opens} (i : D ≤ V) (a : Γ(S, V)) :
    (N.presheaf.map (homOfLE (show ν ⁻¹ᵁ D ≤ ν ⁻¹ᵁ V from fun _ h => i h)).op).hom ((ν.app V).hom a) =
      (ν.app D).hom ((S.presheaf.map (homOfLE i).op).hom a) := by
  have h := congrArg (fun φ => φ.hom a) (ν.naturality (homOfLE i).op)
  exact h.symm

theorem exists_pow_mul_of_basicOpen_eq {S N : Scheme.{u}} (ν : N ⟶ S) [IsAffineHom ν] (P : N.IdealSheafData)
    (U V : S.affineOpens) (hV : IsPulledBackOver ν P V) (f : Γ(S, U.1)) (g : Γ(S, V.1))
    (hfg : S.basicOpen f = S.basicOpen g) (y : Γ(N, ν ⁻¹ᵁ U.1))
    (hy : y ∈ P.ideal ⟨ν ⁻¹ᵁ U.1, U.2.preimage ν⟩) :
    ∃ (m : ℕ) (x : Γ(S, U.1)), (ν.app U.1).hom x = (ν.app U.1).hom (f ^ m) * y := by
  classical
  have hDU : S.basicOpen g ≤ U.1 := hfg ▸ S.basicOpen_le f
  have hDV : S.basicOpen g ≤ V.1 := S.basicOpen_le g
  have hWU : ν ⁻¹ᵁ S.basicOpen g ≤ ν ⁻¹ᵁ U.1 := fun x hx => hDU hx
  have hWV : ν ⁻¹ᵁ S.basicOpen g ≤ ν ⁻¹ᵁ V.1 := fun x hx => hDV hx
  have hWaff : IsAffineOpen (ν ⁻¹ᵁ S.basicOpen g) := (V.2.basicOpen g).preimage ν
  have natU : ∀ a : Γ(S, U.1), (N.presheaf.map (homOfLE hWU).op).hom ((ν.app U.1).hom a) =
      (ν.app (S.basicOpen g)).hom ((S.presheaf.map (homOfLE hDU).op).hom a) :=
    fun a => app_presheaf_map_apply ν hDU a
  have natV : ∀ a : Γ(S, V.1), (N.presheaf.map (homOfLE hWV).op).hom ((ν.app V.1).hom a) =
      (ν.app (S.basicOpen g)).hom ((S.presheaf.map (homOfLE hDV).op).hom a) :=
    fun a => app_presheaf_map_apply ν hDV a
  letI aNU : Algebra Γ(N, ν ⁻¹ᵁ U.1) Γ(N, ν ⁻¹ᵁ S.basicOpen g) := (N.presheaf.map (homOfLE hWU).op).hom.toAlgebra
  letI aNV : Algebra Γ(N, ν ⁻¹ᵁ V.1) Γ(N, ν ⁻¹ᵁ S.basicOpen g) := (N.presheaf.map (homOfLE hWV).op).hom.toAlgebra
  letI aSU : Algebra Γ(S, U.1) Γ(S, S.basicOpen g) := (S.presheaf.map (homOfLE hDU).op).hom.toAlgebra
  letI aSV : Algebra Γ(S, V.1) Γ(S, S.basicOpen g) := (S.presheaf.map (homOfLE hDV).op).hom.toAlgebra
  haveI hlocNU : IsLocalization.Away ((ν.app U.1).hom f) Γ(N, ν ⁻¹ᵁ S.basicOpen g) :=
    (U.2.preimage ν).isLocalization_of_eq_basicOpen _ (homOfLE hWU)
      (by rw [← hfg]; exact Scheme.preimage_basicOpen ν f)
  haveI hlocNV : IsLocalization.Away ((ν.app V.1).hom g) Γ(N, ν ⁻¹ᵁ S.basicOpen g) :=
    (V.2.preimage ν).isLocalization_of_eq_basicOpen _ (homOfLE hWV) (Scheme.preimage_basicOpen ν g)
  haveI hlocSU : IsLocalization.Away f Γ(S, S.basicOpen g) :=
    U.2.isLocalization_of_eq_basicOpen f (homOfLE hDU) hfg.symm
  haveI hlocSV : IsLocalization.Away g Γ(S, S.basicOpen g) :=
    V.2.isLocalization_of_eq_basicOpen g (homOfLE hDV) rfl
  
  have hyW : (N.presheaf.map (homOfLE hWU).op).hom y ∈ P.ideal ⟨_, hWaff⟩ :=
    P.ideal_le_comap_ideal (U := ⟨_, hWaff⟩) (V := ⟨_, U.2.preimage ν⟩) hWU hy
  rw [← P.map_ideal (U := ⟨_, hWaff⟩) (V := ⟨_, V.2.preimage ν⟩) hWV] at hyW
  obtain ⟨⟨⟨z, hz⟩, ⟨_, k, rfl⟩⟩, hk⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers ((ν.app V.1).hom g))
      Γ(N, ν ⁻¹ᵁ S.basicOpen g)).mp hyW
  obtain ⟨w, rfl⟩ := hV z hz
  change (N.presheaf.map (homOfLE hWU).op).hom y *
      (N.presheaf.map (homOfLE hWV).op).hom (((ν.app V.1).hom g) ^ k) =
      (N.presheaf.map (homOfLE hWV).op).hom ((ν.app V.1).hom w) at hk
  rw [← map_pow, natV, natV] at hk
  
  obtain ⟨u, hu⟩ := IsLocalization.Away.algebraMap_isUnit (S := Γ(S, S.basicOpen g)) g
  change (u : Γ(S, S.basicOpen g)) = (S.presheaf.map (homOfLE hDV).op).hom g at hu
  set c : Γ(S, S.basicOpen g) := (S.presheaf.map (homOfLE hDV).op).hom w * ((u⁻¹ : (Γ(S, S.basicOpen g))ˣ) : Γ(S, S.basicOpen g)) ^ k with hc
  have hunit : (S.presheaf.map (homOfLE hDV).op).hom (g ^ k) *
      ((u⁻¹ : (Γ(S, S.basicOpen g))ˣ) : Γ(S, S.basicOpen g)) ^ k = 1 := by
    rw [map_pow, ← hu, ← mul_pow, Units.mul_inv, one_pow]
  have hcy : (ν.app (S.basicOpen g)).hom c = (N.presheaf.map (homOfLE hWU).op).hom y := by
    rw [hc, map_mul, ← hk, mul_assoc, ← map_mul, hunit, map_one, mul_one]
  obtain ⟨⟨x, ⟨_, n, rfl⟩⟩, hx⟩ := IsLocalization.surj (Submonoid.powers f) c
  change c * (S.presheaf.map (homOfLE hDU).op).hom (f ^ n) = (S.presheaf.map (homOfLE hDU).op).hom x at hx
  have hx' : (N.presheaf.map (homOfLE hWU).op).hom (y * (ν.app U.1).hom (f ^ n)) =
      (N.presheaf.map (homOfLE hWU).op).hom ((ν.app U.1).hom x) := by
    rw [map_mul, natU, natU, ← hcy, ← map_mul, hx]
  obtain ⟨⟨_, l, rfl⟩, hl⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers ((ν.app U.1).hom f))
    Γ(N, ν ⁻¹ᵁ S.basicOpen g)).mp hx'
  refine ⟨l + n, f ^ l * x, ?_⟩
  simp only at hl
  rw [map_mul, map_pow, ← hl, map_pow, map_pow, pow_add]
  ring

theorem isPulledBackOver_of_local {S N : Scheme.{u}} (ν : N ⟶ S) [IsAffineHom ν] (P : N.IdealSheafData)
    (U : S.affineOpens) (H : ∀ x ∈ U.1, ∃ V : S.affineOpens, x ∈ V.1 ∧ IsPulledBackOver ν P V) : IsPulledBackOver ν P U := by
  classical
  letI : Algebra Γ(S, U.1) Γ(N, ν ⁻¹ᵁ U.1) := (ν.app U.1).hom.toAlgebra
  intro y hy
  have hloc : ∀ x : U.1, ∃ f : Γ(S, U.1), (x : S) ∈ S.basicOpen f ∧
      ∃ (n : ℕ) (a : Γ(S, U.1)), (ν.app U.1).hom a = (ν.app U.1).hom (f ^ n) * y := by
    intro x
    obtain ⟨V, hxV, hV⟩ := H x x.2
    obtain ⟨f, g, hfg, hxf⟩ := exists_basicOpen_le_affine_inter U.2 V.2 (x : S) ⟨x.2, hxV⟩
    obtain ⟨n, a, ha⟩ := exists_pow_mul_of_basicOpen_eq ν P U V hV f g hfg y hy
    exact ⟨f, hxf, n, a, ha⟩
  choose F hF using hloc
  have hs : Ideal.span (Set.range F) = ⊤ := by
    rw [← U.2.self_le_iSup_basicOpen_iff]
    intro x hxU
    rw [TopologicalSpace.Opens.mem_iSup]
    exact ⟨⟨F ⟨x, hxU⟩, ⟨x, hxU⟩, rfl⟩, (hF ⟨x, hxU⟩).1⟩
  have hmem : y ∈ Submodule.span Γ(S, U.1) ({1} : Set Γ(N, ν ⁻¹ᵁ U.1)) := by
    refine Submodule.mem_of_span_eq_top_of_smul_pow_mem _ (Set.range F) hs y ?_
    rintro ⟨_, x, rfl⟩
    obtain ⟨n, a, ha⟩ := (hF x).2
    refine ⟨n, Submodule.mem_span_singleton.mpr ⟨a, ?_⟩⟩
    rw [Algebra.smul_def, Algebra.smul_def, mul_one]
    exact ha
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
  refine ⟨a, ?_⟩
  rw [← ha, Algebra.smul_def, mul_one]
  rfl

theorem comap_ideal_preimage_eq_map {S N : Scheme.{u}} (ν : N ⟶ S) [IsAffineHom ν] (L : S.IdealSheafData)
    (U : S.affineOpens) :
    (L.comap ν).ideal ⟨ν ⁻¹ᵁ U.1, U.2.preimage ν⟩ = (L.ideal U).map (ν.app U.1).hom := by
  rw [L.comap_ideal_eq_map_appLE ν U ⟨ν ⁻¹ᵁ U.1, U.2.preimage ν⟩ le_rfl, Scheme.Hom.appLE_eq_app]

theorem exists_isPulledBackOver_pow (hNC : Desingularization.FunctorialResolution.Ingredients.NormalizationSectionsEqIntegralClosure.{u}) {S X : Scheme.{u}} [IsNoetherian S] [IsReduced S]
    (π : X ⟶ S) [QuasiCompact π] [QuasiSeparated π] (K I₀ : S.IdealSheafData)
    (hK : IsNowhereDense (K.support : Set S)) (hπ : Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup π K)
    (hnn : ∀ x : S, ¬ (IsDomain (S.presheaf.stalk x) ∧ IsIntegrallyClosed (S.presheaf.stalk x)) →
      x ∈ I₀.support)
    (U : S.affineOpens) [Module.Finite Γ(S, U.1) (integralClosure Γ(S, U.1) (FractionRing Γ(S, U.1)))] :
    ∃ s₀ : ℕ, ∀ s ≥ s₀, IsPulledBackOver π.fromNormalization ((I₀.comap π.fromNormalization) ^ s) U := by
  classical
  obtain ⟨φ, hφ⟩ := hNC S X π K hK hπ U
  haveI : IsNoetherianRing Γ(S, U.1) := IsLocallyNoetherian.component_noetherian U
  obtain ⟨s₀, hs₀⟩ := exists_pow_le_conductor (A := Γ(S, U.1)) (I₀.ideal U) (by
    intro p hp hIp b
    have hy : U.2.fromSpec ⟨p, hp⟩ ∈ U.1 := by
      have hr : U.2.fromSpec ⟨p, hp⟩ ∈ Set.range U.2.fromSpec := ⟨_, rfl⟩
      rwa [U.2.range_fromSpec] at hr
    have hns : U.2.fromSpec ⟨p, hp⟩ ∉ I₀.support := by
      intro hmem
      rw [I₀.mem_support_iff_of_mem hy] at hmem
      apply hIp
      have h' := (Set.ext_iff.mp (U.2.fromSpec_preimage_zeroLocus (I₀.ideal U : Set Γ(S, U.1)))
        ⟨p, hp⟩).mp hmem
      exact (PrimeSpectrum.mem_zeroLocus _ _).mp h'
    have hst := not_not.mp (mt (hnn _) hns)
    haveI := hst.1
    haveI := hst.2
    letI := S.presheaf.algebra_section_stalk ⟨U.2.fromSpec ⟨p, hp⟩, hy⟩
    haveI : IsLocalization.AtPrime (S.presheaf.stalk (U.2.fromSpec ⟨p, hp⟩)) p :=
      U.2.isLocalization_stalk' ⟨p, hp⟩ hy
    exact exists_smul_mem_of_isIntegrallyClosed (L := S.presheaf.stalk (U.2.fromSpec ⟨p, hp⟩)) p b)
  refine ⟨s₀, fun s hs => ?_⟩
  intro y hy
  have hideal : ((I₀.comap π.fromNormalization) ^ s).ideal ⟨_, U.2.preimage π.fromNormalization⟩ =
      ((I₀.ideal U).map (π.fromNormalization.app U.1).hom) ^ s := by
    rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, comap_ideal_preimage_eq_map]
  rw [hideal] at hy
  have hcomp : φ.toRingHom.comp (π.fromNormalization.app U.1).hom =
      algebraMap Γ(S, U.1) (integralClosure Γ(S, U.1) (FractionRing Γ(S, U.1))) := RingHom.ext hφ
  have hφy : φ y ∈ ((I₀.ideal U).map (algebraMap Γ(S, U.1) (integralClosure Γ(S, U.1) (FractionRing Γ(S, U.1))))) ^ s₀ := by
    have h1 := Ideal.mem_map_of_mem φ.toRingHom hy
    rw [Ideal.map_pow, Ideal.map_map, hcomp] at h1
    exact Ideal.pow_le_pow_right hs h1
  obtain ⟨x, hx⟩ := hs₀ _ hφy
  exact ⟨x, φ.injective (by rw [hφ, hx])⟩

end Desingularization.FunctorialResolution.ConductorPowers

namespace Desingularization.FunctorialResolution

open Desingularization.FunctorialResolution.ConductorPowers

theorem conductor_pow_of_normalizationEquiv (hNC : Desingularization.FunctorialResolution.Ingredients.NormalizationSectionsEqIntegralClosure.{u}) (S X : Scheme.{u}) [IsNoetherian S] [IsReduced S]
    (π : X ⟶ S) [QuasiCompact π] [QuasiSeparated π] (K I₀ : S.IdealSheafData)
    (hK : IsNowhereDense (K.support : Set S)) (hπ : Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup π K)
    (hnn : ∀ x : S, ¬ (IsDomain (S.presheaf.stalk x) ∧ IsIntegrallyClosed (S.presheaf.stalk x)) →
      x ∈ I₀.support)
    (hfin : ∀ U : S.affineOpens,
      Module.Finite Γ(S, U.1) (integralClosure Γ(S, U.1) (FractionRing Γ(S, U.1)))) :
    ∃ s : ℕ, ∀ U : S.affineOpens,
      ∀ y ∈ ((I₀.comap π.fromNormalization) ^ s).ideal
          ⟨π.fromNormalization ⁻¹ᵁ U.1, U.2.preimage π.fromNormalization⟩,
        ∃ x, (π.fromNormalization.app U.1).hom x = y := by
  classical
  have h5 : ∀ V : S.affineOpens, ∃ s₀ : ℕ, ∀ s ≥ s₀,
      IsPulledBackOver π.fromNormalization ((I₀.comap π.fromNormalization) ^ s) V := fun V => by
    haveI := hfin V
    exact exists_isPulledBackOver_pow hNC π K I₀ hK hπ hnn V
  choose s₀ hs₀ using h5
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun V : S.affineOpens => ((V : S.Opens) : Set S))
    (fun V => (V : S.Opens).isOpen) (by
      intro x _
      have hx : x ∈ (⨆ i : S.affineOpens, (i : S.Opens)) := by
        rw [iSup_affineOpens_eq_top]; trivial
      obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
      exact Set.mem_iUnion.mpr ⟨i, hi⟩)
  refine ⟨t.sup s₀, fun U => ?_⟩
  refine isPulledBackOver_of_local π.fromNormalization _ U (fun x _ => ?_)
  have hx := ht (Set.mem_univ x)
  simp only [Set.mem_iUnion] at hx
  obtain ⟨V, hVt, hxV⟩ := hx
  exact ⟨V, hxV, hs₀ V _ (Finset.le_sup hVt)⟩

end Desingularization.FunctorialResolution
