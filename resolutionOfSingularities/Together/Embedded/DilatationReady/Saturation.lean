import Mathlib
import Desingularization.Statements
import Together.Embedded.ELeaves

open AlgebraicGeometry CategoryTheory Desingularization

universe u

namespace Together.Embedded

theorem saturation_comap_vanishingIdeal {Y' Y : Scheme.{u}} (g : Y' ⟶ Y) [IsOpenImmersion g]
    (C : TopologicalSpace.Closeds Y) :
    (Scheme.IdealSheafData.vanishingIdeal C).comap g =
      Scheme.IdealSheafData.vanishingIdeal (C.preimage g.continuous) := by
  have hC : (Scheme.IdealSheafData.vanishingIdeal C).support = C := by
    ext1; simp
  have hrad : (Scheme.IdealSheafData.vanishingIdeal C).radical =
      Scheme.IdealSheafData.vanishingIdeal C := by
    rw [← Scheme.IdealSheafData.vanishingIdeal_support, hC]
  have hpre : C.preimage g.continuous = ((Scheme.IdealSheafData.vanishingIdeal C).comap g).support := by
    rw [Scheme.IdealSheafData.support_comap, hC]
  rw [hpre, Scheme.IdealSheafData.vanishingIdeal_support]
  ext V : 2
  rw [Scheme.IdealSheafData.radical_ideal, Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    ← Ideal.comap_radical,
    ← Scheme.IdealSheafData.radical_ideal, hrad]

theorem saturation_comap_le {M M₂ : Scheme.{u}} (π : M₂ ⟶ M) (X Z : TopologicalSpace.Closeds M)
    (hiso : IsIso (π ∣_ complOpens Z)) :
    (Scheme.IdealSheafData.vanishingIdeal (strictTransformCloseds π X Z)).comap (π ⁻¹ᵁ complOpens Z).ι ≤
      ((Scheme.IdealSheafData.vanishingIdeal X).comap π).comap (π ⁻¹ᵁ complOpens Z).ι := by
  have : IsOpenImmersion ((π ⁻¹ᵁ complOpens Z).ι ≫ π) := by
    rw [← morphismRestrict_ι]; infer_instance
  rw [saturation_comap_vanishingIdeal, ← Scheme.IdealSheafData.comap_comp, saturation_comap_vanishingIdeal]
  apply Scheme.IdealSheafData.vanishingIdeal_antimono
  intro x hx
  have hx' : π.base ((π ⁻¹ᵁ complOpens Z).ι.base x) ∈ (X : Set M) := by
    rw [← Scheme.Hom.comp_apply]; exact hx
  exact subset_closure ⟨hx', x.2⟩

theorem saturation_basicOpen_le {M M₂ : Scheme.{u}} (π : M₂ ⟶ M) (Z : TopologicalSpace.Closeds M)
    (U : M₂.affineOpens) (s : Γ(M₂, U.1))
    (hs : ((Scheme.IdealSheafData.vanishingIdeal Z).comap π).ideal U = Ideal.span {s}) :
    M₂.basicOpen s ≤ π ⁻¹ᵁ complOpens Z := by
  intro x hx
  have hxU : x ∈ U.1 := M₂.basicOpen_le s hx
  show π.base x ∉ (Z : Set M)
  intro hxZ
  have hsupp : x ∈ ((Scheme.IdealSheafData.vanishingIdeal Z).comap π).support := by
    have hC : (Scheme.IdealSheafData.vanishingIdeal Z).support = Z := by
      ext1; simp
    rw [Scheme.IdealSheafData.support_comap, hC]
    exact hxZ
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hxU, hs] at hsupp
  exact (Scheme.mem_zeroLocus_iff _ _ _).mp hsupp s (Ideal.subset_span rfl) hx

theorem DilatationReady.exists_pow_mul_le {M M₂ : Scheme.{u}} [IsLocallyNoetherian M₂] (π : M₂ ⟶ M)
    (X Z : TopologicalSpace.Closeds M) (hiso : IsIso (π ∣_ complOpens Z))
    (U : M₂.affineOpens) (s : Γ(M₂, U.1))
    (hs : ((Scheme.IdealSheafData.vanishingIdeal Z).comap π).ideal U = Ideal.span {s}) :
    ∃ k : ℕ, Ideal.span {s ^ k} *
        (Scheme.IdealSheafData.vanishingIdeal (strictTransformCloseds π X Z)).ideal U ≤
      ((Scheme.IdealSheafData.vanishingIdeal X).comap π).ideal U := by
  set P := Scheme.IdealSheafData.vanishingIdeal (strictTransformCloseds π X Z) with hP
  set J := (Scheme.IdealSheafData.vanishingIdeal X).comap π with hJ
  set O : M₂.Opens := π ⁻¹ᵁ complOpens Z with hO
  have hB : M₂.basicOpen s ≤ O := saturation_basicOpen_le π Z U s hs

  have hW : IsAffineOpen (O.ι ⁻¹ᵁ M₂.basicOpen s) :=
    (U.2.basicOpen s).preimage_of_isOpenImmersion O.ι (by rw [Scheme.Opens.opensRange_ι]; exact hB)
  have hWimg : O.ι ''ᵁ (O.ι ⁻¹ᵁ M₂.basicOpen s) = M₂.basicOpen s := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.mpr hB]
  have hle := saturation_comap_le π X Z hiso ⟨_, hW⟩
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    Ideal.comap_le_comap_iff_of_surjective _ (ConcreteCategory.bijective_of_isIso _).2] at hle
  have key : ∀ V : M₂.affineOpens, V.1 = M₂.basicOpen s → P.ideal V ≤ J.ideal V →
      P.ideal (M₂.affineBasicOpen s) ≤ J.ideal (M₂.affineBasicOpen s) := by
    rintro V hV h
    obtain rfl : V = M₂.affineBasicOpen s := Subtype.ext hV
    exact h
  have hD := key _ hWimg hle
  rw [← P.map_ideal_basicOpen, ← J.map_ideal_basicOpen] at hD

  have hloc := U.2.isLocalization_basicOpen s
  have hn : ∀ g ∈ P.ideal U, ∃ n : ℕ, s ^ n * g ∈ J.ideal U := by
    intro g hg
    have hg' := hD (Ideal.mem_map_of_mem _ hg)
    obtain ⟨m, ⟨n, rfl⟩, hm⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers s) Γ(M₂, M₂.basicOpen s)
        (J.ideal U) g).mp hg'
    exact ⟨n, hm⟩

  have : IsNoetherianRing Γ(M₂, U.1) := IsLocallyNoetherian.component_noetherian U
  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian (P.ideal U) : (P.ideal U).FG)
  classical
  let n : Γ(M₂, U.1) → ℕ := fun g => if h : g ∈ P.ideal U then (hn g h).choose else 0
  refine ⟨G.sup n, Ideal.span_singleton_mul_le_iff.mpr fun z hz => ?_⟩
  rw [← hG] at hz
  induction hz using Submodule.span_induction with
  | mem g hg =>
    have hgP : g ∈ P.ideal U := hG ▸ Ideal.subset_span hg
    have hgn : s ^ n g * g ∈ J.ideal U := by
      simpa only [n, dif_pos hgP] using (hn g hgP).choose_spec
    rw [← Nat.sub_add_cancel (Finset.le_sup (f := n) hg), pow_add, mul_assoc]
    exact Ideal.mul_mem_left _ _ hgn
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add]
    exact Ideal.add_mem _ hx hy
  | smul a x _ hx =>
    rw [smul_eq_mul, mul_left_comm]
    exact Ideal.mul_mem_left _ _ hx

end Together.Embedded
