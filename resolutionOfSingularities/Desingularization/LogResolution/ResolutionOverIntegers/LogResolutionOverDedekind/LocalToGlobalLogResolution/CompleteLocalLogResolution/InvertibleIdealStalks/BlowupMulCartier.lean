import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.SchemeLogResolutionDefs
import Desingularization.HironakaResolution.Blowup.BlowupExistence
open AlgebraicGeometry CategoryTheory Desingularization.LogResolution.CharZeroEmbeddedResolution Desingularization.Blowup

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

namespace ColonIdeal

section

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

theorem map_colon_of_fg (M : Submonoid R) [IsLocalization M S] (I J : Ideal R) (hJ : J.FG) :
    (I.colon (J : Set R)).map (algebraMap R S) =
      (I.map (algebraMap R S)).colon ((J.map (algebraMap R S) : Ideal S) : Set S) := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, Submodule.mem_colon]
    intro y hy
    have h1 : Ideal.span {x} * J ≤ I := by
      rw [Ideal.span_singleton_mul_le_iff]
      intro j hj
      have := Submodule.mem_colon.1 hx j hj
      rwa [smul_eq_mul] at this
    have h2 := Ideal.map_mono (f := algebraMap R S) h1
    rw [Ideal.map_mul, Ideal.map_span, Set.image_singleton] at h2
    rw [smul_eq_mul]
    exact h2 (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hy)
  · intro z hz
    obtain ⟨T, rfl⟩ := hJ
    obtain ⟨⟨r, m⟩, rfl⟩ := IsLocalization.mk'_surjective M z
    have key : ∀ t ∈ T, ∃ e : M, (e : R) * (r * t) ∈ I := by
      intro t ht
      have h1 := Submodule.mem_colon.1 hz (algebraMap R S t)
        (Ideal.mem_map_of_mem _ (Ideal.subset_span (Finset.mem_coe.2 ht)))
      rw [smul_eq_mul] at h1
      obtain ⟨⟨a, n⟩, hx⟩ := (IsLocalization.mem_map_algebraMap_iff M S).1 h1
      have h2 : algebraMap R S (r * t * n) = algebraMap R S (m * a) := by
        rw [map_mul, map_mul, map_mul, ← hx, ← IsLocalization.mk'_spec S r m]
        ring
      obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists M S).1 h2
      refine ⟨c * n, ?_⟩
      have h3 : ((c * n : M) : R) * (r * t) = (c : R) * (m * a) := by
        rw [Submonoid.coe_mul, ← hc]; ring
      rw [h3]
      exact I.mul_mem_left _ (I.mul_mem_left _ a.2)
    choose! e he using key
    set u : R := ∏ t ∈ T, (e t : R) with hu_def
    have hu : u ∈ M := Submonoid.prod_mem _ (fun t _ => (e t).2)
    have hur : u * r ∈ I.colon ((Ideal.span (T : Set R) : Ideal R) : Set R) := by
      rw [Submodule.mem_colon]
      intro y hy
      rw [smul_eq_mul]
      refine Submodule.span_induction (p := fun y _ => u * r * y ∈ I) ?_ ?_ ?_ ?_ hy
      · intro t ht
        obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun t => (e t : R)) (Finset.mem_coe.1 ht)
        have h4 : u * r * t = k * ((e t : R) * (r * t)) := by rw [hu_def, hk]; ring
        rw [h4]
        exact I.mul_mem_left _ (he t (Finset.mem_coe.1 ht))
      · simp
      · intro x y _ _ hx hy
        rw [mul_add]
        exact I.add_mem hx hy
      · intro a x _ hx
        rw [smul_eq_mul, mul_left_comm]
        exact I.mul_mem_left a hx
    have h5 : IsLocalization.mk' S r m =
        IsLocalization.mk' S (u * r) (⟨u * m, M.mul_mem hu m.2⟩ : M) := by
      rw [IsLocalization.mk'_eq_iff_eq]
      congr 1
      simp only [Submonoid.coe_mul]
      ring
    show IsLocalization.mk' S r m ∈ _
    rw [h5, IsLocalization.mk'_eq_mul_mk'_one]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hur)

end

noncomputable def colon {Y : Scheme.{u}} [IsLocallyNoetherian Y] (a l : Y.IdealSheafData) : Y.IdealSheafData where
  ideal U := (a.ideal U).colon ((l.ideal U : Ideal Γ(Y, U)) : Set Γ(Y, U))
  map_ideal_basicOpen U f := by
    have := U.2.isLocalization_basicOpen f
    have : IsNoetherianRing Γ(Y, U) := IsLocallyNoetherian.component_noetherian U
    rw [← a.map_ideal_basicOpen U f, ← l.map_ideal_basicOpen U f]
    exact map_colon_of_fg (Submonoid.powers f) _ _ (IsNoetherian.noetherian _)

theorem colon_ideal {Y : Scheme.{u}} [IsLocallyNoetherian Y] (a l : Y.IdealSheafData) (U : Y.affineOpens) :
    (colon a l).ideal U = (a.ideal U).colon ((l.ideal U : Ideal Γ(Y, U)) : Set Γ(Y, U)) := rfl

theorem eq_span_singleton_mul_colon_of_le {R : Type u} [CommRing R] (I : Ideal R) (f : R) (h : I ≤ Ideal.span {f}) :
    I = Ideal.span {f} * I.colon ((Ideal.span {f} : Ideal R) : Set R) := by
  apply le_antisymm
  · intro y hy
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 (h hy)
    rw [show c * f = f * c from mul_comm c f]
    refine Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (Submodule.mem_colon.2 fun s hs => ?_)
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 hs
    rw [smul_eq_mul, mul_left_comm]
    exact I.mul_mem_left _ hy
  · rw [Ideal.span_singleton_mul_le_iff]
    intro z hz
    have := Submodule.mem_colon.1 hz f (Ideal.mem_span_singleton_self f)
    rwa [smul_eq_mul, mul_comm] at this

end ColonIdeal

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.ColonIdeal

theorem exists_eq_mul_of_le_effectiveCartier : ExistsEqMulOfLeEffectiveCartier.{u} := by
  intro Y _ a l hl hal
  refine ⟨colon a l, ?_⟩
  have hl' := hl
  unfold Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor at hl'
  choose U f hx _ hU using hl'
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top U ?_ ?_
  · exact eq_top_iff.2 fun x _ => TopologicalSpace.Opens.mem_iSup.2 ⟨x, hx x⟩
  · intro x
    rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, colon_ideal, hU x]
    exact eq_span_singleton_mul_colon_of_le _ _ (hU x ▸ Scheme.IdealSheafData.le_def.1 hal (U x))

theorem isBlowup_of_isBlowup_mul_cartier : IsBlowupOfIsBlowupMulCartier.{u} := by
  intro Y W _ ρ l a hl h
  obtain ⟨W₀, ρ₀, h₀⟩ := Desingularization.Blowup.exists_isBlowupAlongIdealSheaf Y a
  have h₀' : Desingularization.Blowup.IsBlowupAlongIdealSheaf ρ₀ (l * a) :=
    Desingularization.LogResolution.JacobianResolution.AdicCompletionResolution.isBlowupAlongIdealSheaf_mul h₀ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.BlowupCompIsBlowup.isLocallyGeneratedByNonZeroDivisor_comap_of_isBlowupAlongIdealSheaf h₀ hl)
  have hEC : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (a.comap ρ) := by
    have h1 := h.1
    rw [Scheme.IdealSheafData.comap_mul] at h1
    exact Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.LocallyPrincipalLift.isLocallyPrincipalNonZeroDivisor_right_of_mul h1
  obtain ⟨k, hk, -⟩ := h.2 W₀ ρ₀ h₀'.1
  obtain ⟨m, hm, -⟩ := h₀.2 W ρ hEC
  have hmk : m ≫ k = 𝟙 W :=
    (h.2 W ρ h.1).unique (by rw [Category.assoc, hk, hm]) (Category.id_comp _)
  refine ⟨hEC, fun T g hg => ?_⟩
  obtain ⟨h₁, hh₁, hu⟩ := h₀.2 T g hg
  refine ⟨h₁ ≫ k, show (h₁ ≫ k) ≫ ρ = g by rw [Category.assoc, hk, hh₁], fun x hx => ?_⟩
  have hx' : x ≫ ρ = g := hx
  have hxm : x ≫ m = h₁ := hu _ (show (x ≫ m) ≫ ρ₀ = g by rw [Category.assoc, hm, hx'])
  calc x = x ≫ m ≫ k := by rw [hmk, Category.comp_id]
    _ = h₁ ≫ k := by rw [← Category.assoc, hxm]

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction
