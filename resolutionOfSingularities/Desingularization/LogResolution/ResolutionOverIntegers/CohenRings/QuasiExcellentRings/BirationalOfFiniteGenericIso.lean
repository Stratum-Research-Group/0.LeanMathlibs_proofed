import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.FiniteGenericIsoBirational
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.AwayToFunctionField
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.FiniteNormalization

theorem exists_ne_zero_pow_mul_mem_range_of_finiteType {B B' : Type u} [CommRing B] [IsDomain B] [CommRing B'] (φ : B →+* B')
    (hft : φ.FiniteType) (hfr : ∀ b' : B', ∃ a s : B, s ≠ 0 ∧ φ s * b' = φ a) :
    ∃ s : B, s ≠ 0 ∧ ∀ b' : B', ∃ (n : ℕ) (a : B), φ s ^ n * b' = φ a := by
  classical
  letI := φ.toAlgebra
  obtain ⟨⟨G, hG⟩⟩ := hft
  choose a s hs has using hfr
  set t := ∏ g ∈ G, s g with ht
  refine ⟨t, Finset.prod_ne_zero_iff.mpr fun g _ => hs g, fun b' => ?_⟩
  let T : Subalgebra B B' :=
    { carrier := {b' | ∃ (n : ℕ) (c : B), φ t ^ n * b' = φ c}
      mul_mem' := by
        rintro x y ⟨n, c, hc⟩ ⟨m, d, hd⟩
        refine ⟨n + m, c * d, ?_⟩
        rw [map_mul, ← hc, ← hd, pow_add]; ring
      add_mem' := by
        rintro x y ⟨n, c, hc⟩ ⟨m, d, hd⟩
        refine ⟨n + m, t ^ m * c + t ^ n * d, ?_⟩
        rw [map_add, map_mul, map_mul, map_pow, map_pow, ← hc, ← hd, pow_add]; ring
      algebraMap_mem' := fun c => ⟨0, c, by rw [pow_zero, one_mul]; rfl⟩ }
  have hGT : (G : Set B') ⊆ T := by
    intro g hg
    refine ⟨1, (∏ h ∈ G.erase g, s h) * a g, ?_⟩
    rw [pow_one, ht, ← Finset.mul_prod_erase G s hg, map_mul, map_mul, map_prod, ← has g]
    ring
  have hT : T = ⊤ := top_le_iff.mp (hG ▸ Algebra.adjoin_le hGT)
  have hb : b' ∈ T := hT ▸ Algebra.mem_top
  exact hb

open Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure in
theorem isBirationalOfFiniteOfGenericIso : IsBirationalOfFiniteOfGenericIso.{u} := by
  intro X' X _ _ π hπ ⟨E, hE⟩
  haveI := hπ
  set e := Spec.preimage E.hom with he
  have hEe : Spec.map e = E.hom := Spec.map_preimage _
  have hpt : π (genericPoint X') = genericPoint X := by
    obtain ⟨y, hy⟩ : ∃ y, X'.fromSpecStalk (genericPoint X') y = genericPoint X' :=
      ⟨_, Scheme.fromSpecStalk_closedPoint⟩
    have h1 : π (genericPoint X') ∈ Set.range (X.fromSpecStalk (genericPoint X)) := by
      refine ⟨E.hom y, ?_⟩
      rw [← Scheme.Hom.comp_apply, hE, Scheme.Hom.comp_apply, hy]
    rw [Scheme.range_fromSpecStalk] at h1
    have h2 : IsGenericPoint (π (genericPoint X')) (⊤ : Set X) := by
      show closure {π (genericPoint X')} = ⊤
      apply Set.eq_univ_of_univ_subset
      rw [← (genericPoint_spec X).def]
      exact closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp h1))
        isClosed_closure
    exact h2.eq (genericPoint_spec X)
  obtain ⟨_, ⟨U, hU, rfl⟩, hηU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (genericPoint X)) isOpen_univ
  have hU : IsAffineOpen U := hU
  have hU' : IsAffineOpen (π ⁻¹ᵁ U) := hU.preimage π
  have hη'U : genericPoint X' ∈ π ⁻¹ᵁ U := by show π _ ∈ U; rw [hpt]; exact hηU
  haveI : Nonempty U := ⟨⟨_, hηU⟩⟩
  haveI : Nonempty (π ⁻¹ᵁ U) := ⟨⟨_, hη'U⟩⟩
  have hgerm : X.presheaf.germ U _ hηU ≫ e = π.app U ≫ X'.presheaf.germ _ _ hη'U := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, hEe, ← cancel_mono hU.fromSpec, Category.assoc, ← fromSpecStalk_genericPoint_eq_germ hU hηU, hE,
      Category.assoc, Scheme.Hom.app_eq_appLE, IsAffineOpen.SpecMap_appLE_fromSpec π hU hU' le_rfl,
      ← Category.assoc, ← fromSpecStalk_genericPoint_eq_germ hU' hη'U]
  have he_surj : Function.Surjective e.hom := by
    intro z
    refine ⟨(Spec.preimage E.inv).hom z, ?_⟩
    have h : Spec.preimage E.inv ≫ e = 𝟙 _ := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, E.hom_inv_id, Spec.map_id]
    have := congrArg (fun f => f.hom z) h
    simpa using this
  have hge : ∀ x, e.hom (X.presheaf.germ U _ hηU x) = X'.presheaf.germ _ _ hη'U (π.app U x) := fun x => by
    have := congrArg (fun f => f.hom x) hgerm
    simpa using this
  have hg'inj := germ_injective_of_isIntegral (X := X') (genericPoint X') hη'U
  have hginj := germ_injective_of_isIntegral (X := X) (genericPoint X) hηU
  have hφinj : Function.Injective (π.app U) := fun a b h =>
    hginj (e.hom.injective (by rw [hge, hge, h]))
  have hfr : ∀ b' : Γ(X', π ⁻¹ᵁ U), ∃ a s : Γ(X, U), s ≠ 0 ∧ π.app U s * b' = π.app U a := by
    intro b'
    obtain ⟨z, hz⟩ := he_surj (X'.presheaf.germ _ _ hη'U b')
    haveI := functionField_isFractionRing_of_isAffineOpen X U hU
    obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := Γ(X, U)) z
    have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
    refine ⟨a, s, hs0, hg'inj ?_⟩
    have ha : algebraMap Γ(X, U) X.functionField a = X.presheaf.germ U _ hηU a := rfl
    have hsg : algebraMap Γ(X, U) X.functionField s = X.presheaf.germ U _ hηU s := rfl
    have hgs : X.presheaf.germ U _ hηU s ≠ 0 := fun h => hs0 (hginj (by rw [h, map_zero]))
    have hes : e.hom (X.presheaf.germ U _ hηU s) ≠ 0 := fun h => hgs (e.hom.injective (by rw [h, map_zero]))
    rw [map_mul, ← hge, ← hge, ← hz, ha, hsg, map_div₀]
    field_simp
  have hft : (π.app U).hom.FiniteType := by
    rw [Scheme.Hom.app_eq_appLE]
    exact HasRingHomProperty.appLE (P := @LocallyOfFiniteType) π inferInstance ⟨U, hU⟩ ⟨_, hU'⟩ le_rfl
  obtain ⟨s, hs0, hsb⟩ := exists_ne_zero_pow_mul_mem_range_of_finiteType (π.app U).hom hft hfr
  have hgs : X.presheaf.germ U _ hηU s ≠ 0 := fun h => hs0 (hginj (by rw [h, map_zero]))
  have hφs : π.app U s ≠ 0 := fun h => hs0 (hφinj (by rw [h, map_zero]))
  have hV : IsAffineOpen (X.basicOpen s) := hU.basicOpen s
  have hηV : genericPoint X ∈ X.basicOpen s :=
    (X.mem_basicOpen s (genericPoint X) hηU).mpr (isUnit_iff_ne_zero.mpr hgs)
  have hpre : π ⁻¹ᵁ X.basicOpen s = X'.basicOpen (π.app U s) := Scheme.preimage_basicOpen π s
  refine ⟨X.basicOpen s, (X.basicOpen s).isOpen.dense ⟨_, hηV⟩,
    (π ⁻¹ᵁ X.basicOpen s).isOpen.dense ⟨genericPoint X', show π _ ∈ X.basicOpen s by rw [hpt]; exact hηV⟩, ?_⟩
  rw [isIso_morphismRestrict_iff_isIso_app π hV]
  let ρ := X.presheaf.map (homOfLE (X.basicOpen_le s) : X.basicOpen s ⟶ U).op
  letI : Algebra Γ(X, U) Γ(X, X.basicOpen s) := ρ.hom.toAlgebra
  haveI : IsLocalization.Away s Γ(X, X.basicOpen s) := hU.isLocalization_basicOpen s
  have hle' : π ⁻¹ᵁ X.basicOpen s ≤ π ⁻¹ᵁ U := fun x hx => X.basicOpen_le s hx
  let ρ' := X'.presheaf.map (homOfLE hle').op
  letI : Algebra Γ(X', π ⁻¹ᵁ U) Γ(X', π ⁻¹ᵁ X.basicOpen s) := ρ'.hom.toAlgebra
  haveI : IsLocalization.Away (π.app U s) Γ(X', π ⁻¹ᵁ X.basicOpen s) :=
    hU'.isLocalization_of_eq_basicOpen (π.app U s) (homOfLE hle') hpre
  have hnat : ∀ x, π.app (X.basicOpen s) (ρ x) = ρ' (π.app U x) := fun x => by
    have := congrArg (fun f => f.hom x) (π.naturality (homOfLE (X.basicOpen_le s) : X.basicOpen s ⟶ U).op)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
    exact this
  have hρ'inj : Function.Injective ρ'.hom :=
    IsLocalization.injective (M := Submonoid.powers (π.app U s)) Γ(X', π ⁻¹ᵁ X.basicOpen s)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hφs)
  have hρ : ∀ x, algebraMap Γ(X, U) Γ(X, X.basicOpen s) x = ρ x := fun _ => rfl
  have hρ' : ∀ x, algebraMap Γ(X', π ⁻¹ᵁ U) Γ(X', π ⁻¹ᵁ X.basicOpen s) x = ρ' x := fun _ => rfl
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers s) x
    have h1 := IsLocalization.mk'_spec Γ(X, X.basicOpen s) a (⟨s ^ n, n, rfl⟩ : Submonoid.powers s)
    have h2 := congrArg (π.app (X.basicOpen s)).hom h1
    rw [map_mul, hx, zero_mul, hρ, hnat] at h2
    have h4 : π.app U a = 0 := hρ'inj (by rw [← h2, map_zero])
    have h5 : a = 0 := hφinj (by rw [h4, map_zero])
    subst h5
    exact IsLocalization.mk'_zero _
  · intro y
    obtain ⟨⟨b', ⟨_, m, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (π.app U s)) y
    obtain ⟨n, a, ha⟩ := hsb b'
    refine ⟨IsLocalization.mk' Γ(X, X.basicOpen s) a (⟨s ^ (n + m), n + m, rfl⟩ : Submonoid.powers s), ?_⟩
    rw [IsLocalization.eq_mk'_iff_mul_eq]
    have h1 := IsLocalization.mk'_spec Γ(X, X.basicOpen s) a (⟨s ^ (n + m), n + m, rfl⟩ : Submonoid.powers s)
    have h2 := congrArg (π.app (X.basicOpen s)).hom h1
    rw [map_mul, hρ, hρ, hnat, hnat] at h2
    have hu : IsUnit (ρ'.hom (π.app U s ^ n)) :=
      IsLocalization.map_units Γ(X', π ⁻¹ᵁ X.basicOpen s) (⟨_, n, rfl⟩ : Submonoid.powers (π.app U s))
    apply hu.mul_left_cancel
    rw [hρ', hρ', ← map_mul, ha, ← h2]
    simp only [map_pow, map_mul, pow_add]
    ring

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.FiniteNormalization
