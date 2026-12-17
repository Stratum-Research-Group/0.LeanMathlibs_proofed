import Desingularization.LogResolution.ThickLocalUniformization.HenselRepresentatives
open IsLocalRing MvPolynomial

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.ThickLocalUniformization.SeriesLimits Desingularization.LogResolution.ThickLocalUniformization.PolynomialPresentations Desingularization.LogResolution.ThickLocalUniformization.HenselRepresentatives Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

theorem exists_isNoetherianRing_subring_localization_range {A C : Type u} [CommRing A] [IsNoetherianRing A] [CommRing C] (Θ : A →+* C) :
    ∃ B : Subring C, IsNoetherianRing B ∧ ∀ c, c ∈ B ↔ ∃ x s, IsUnit (Θ s) ∧ c * Θ s = Θ x := by
  let S : Submonoid A := (IsUnit.submonoid C).comap Θ
  have hS : ∀ s : S, IsUnit (Θ s) := fun s => s.2
  have : IsNoetherianRing (Localization S) := IsLocalization.isNoetherianRing S _ inferInstance
  refine ⟨(IsLocalization.lift (S := Localization S) hS).range, isNoetherianRing_range _, fun c => ⟨?_, ?_⟩⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective S z
    refine ⟨x, s, s.2, ?_⟩
    rw [mul_comm]
    exact ((IsLocalization.lift_mk'_spec hS x _ s).1 rfl).symm
  · rintro ⟨x, s, hs, h⟩
    exact ⟨IsLocalization.mk' _ x (⟨s, hs⟩ : S), (IsLocalization.lift_mk'_spec hS x c _).2 (by rw [← h, mul_comm])⟩

theorem existsNoetherianRepresentingSubring : ExistsNoetherianRepresentingSubring.{u} := by
  intro κ R F _ _ _ _ _ _ _ _ _ hS hR n f hf
  classical
  obtain ⟨P, hP⟩ := exists_common_presentation n f hf
  set C := AdicCompletion (maximalIdeal R) R
  set ι : R →+* C := algebraMap R C with hιdef
  set J : Ideal C := (maximalIdeal R).map ι with hJdef
  obtain ⟨y, hy, hG⟩ := exists_eval₂_equations_eq_zero J ι (fun a ha => Ideal.mem_map_of_mem _ ha) P
  let g : κ →+* C := ι.comp (algebraMap κ R)
  let N := Fintype.card (Σ l, Fin (P.n l))
  let e : Fin N ≃ Σ l, Fin (P.n l) := (Fintype.equivFin _).symm
  let ar : Fin N → Fin P.m := fun i => P.arg (e i).1 (e i).2
  have har : ∀ i, P.y₀ (ar i) ∈ maximalIdeal R := fun i => P.harg _ _
  have hx : ∀ i, y (ar i) ∈ J := fun i => mem_of_initialValue_mem P y hy (har i)
  obtain ⟨ev, hev, hevC, hevX⟩ := exists_evalHom_eq_seriesLimit J g (fun i => y (ar i)) hx
  let emb : ∀ l, Fin (P.n l) → Fin N := fun l i => e.symm ⟨l, i⟩
  have hemb : ∀ l i, ar (emb l i) = P.arg l i := fun l i => by
    show (fun s : Σ l, Fin (P.n l) => P.arg s.1 s.2) (e (e.symm ⟨l, i⟩)) = _
    rw [Equiv.apply_symm_apply]
  let ρ : ∀ l, MvPowerSeries (Fin (P.n l)) κ →+* MvPowerSeries (Fin N) κ := fun l =>
    (MvPowerSeries.rename (R := κ) (emb l)).toRingHom
  have hρC : ∀ l c, ρ l (MvPowerSeries.C c) = MvPowerSeries.C c := fun l c => MvPowerSeries.rename_C _ c
  have hρX : ∀ l i, ρ l (MvPowerSeries.X i) = MvPowerSeries.X (emb l i) := fun l i => MvPowerSeries.rename_X _ i
  have hΦ : ∀ l, extendedValues J ι P y (Sum.inr l) = ev (ρ l (P.φ l)) := by
    intro l
    have hxl : ∀ i, y (P.arg l i) ∈ J := fun i => mem_of_initialValue_mem P y hy (P.harg l i)
    obtain ⟨el, hel, helC, helX⟩ := exists_evalHom_eq_seriesLimit J g (fun i => y (P.arg l i)) hxl
    have : el = ev.comp (ρ l) := ringHom_ext_of_map_X_mem J _ _ (fun i => by rw [helX]; exact hxl i)
      (fun c => by rw [RingHom.comp_apply, hρC, helC, hevC])
      (fun i => by rw [RingHom.comp_apply, hρX, helX, hevX, hemb])
    have h2 := hel (P.φ l)
    rw [this] at h2
    exact h2.symm
  obtain ⟨σ, hσ⟩ := (Algebra.essFiniteType_iff κ R).1 (inferInstance : Algebra.EssFiniteType κ R)
  let Θ : MvPolynomial (σ ⊕ Fin P.m) (MvPowerSeries (Fin N) κ) →+* C :=
    eval₂Hom ev (Sum.elim (fun s => ι s) y)
  obtain ⟨B, hBn, hmem⟩ := exists_isNoetherianRing_subring_localization_range Θ
  have hΘB : ∀ x, Θ x ∈ B := fun x => (hmem _).2 ⟨x, 1, by simp, by simp⟩
  have hΘC : ∀ ψ, Θ (MvPolynomial.C ψ) = ev ψ := fun ψ => by simp [Θ]
  have hadj : ∀ t ∈ Algebra.adjoin κ (σ : Set R), ∃ x, Θ x = ι t := by
    intro t ht
    induction ht using Algebra.adjoin_induction with
    | mem s hs => exact ⟨X (Sum.inl ⟨s, hs⟩), by simp [Θ]⟩
    | algebraMap c => exact ⟨MvPolynomial.C (MvPowerSeries.C c), by rw [hΘC, hevC]; rfl⟩
    | add a b _ _ ha hb =>
      obtain ⟨x, hx⟩ := ha; obtain ⟨x', hx'⟩ := hb
      exact ⟨x + x', by rw [map_add, map_add, hx, hx']⟩
    | mul a b _ _ ha hb =>
      obtain ⟨x, hx⟩ := ha; obtain ⟨x', hx'⟩ := hb
      exact ⟨x * x', by rw [map_mul, map_mul, hx, hx']⟩
  have hB : ∀ r : R, ι r ∈ B := by
    intro r
    obtain ⟨t, ht, htu, hrt⟩ := hσ r
    obtain ⟨s, hs⟩ := hadj t ht
    obtain ⟨x, hx⟩ := hadj _ hrt
    exact (hmem _).2 ⟨x, s, hs ▸ htu.map ι, by rw [hs, hx, map_mul]⟩
  have hu : ∀ b : B, IsUnit (b : C) → IsUnit b := by
    intro b hb
    obtain ⟨x, s, hs, h⟩ := (hmem b).1 b.2
    obtain ⟨d, hd⟩ := hb.exists_right_inv
    have hdB : d ∈ B := (hmem d).2 ⟨s, x, h ▸ hb.mul hs, by rw [← h]; linear_combination Θ s * hd⟩
    exact IsUnit.of_mul_eq_one ⟨d, hdB⟩ (Subtype.ext hd)
  have hloc : IsLocalRing B := isLocalRing_of_isUnit_coe B hu
  let ιB : R →+* B := ι.codRestrict B hB
  let ΘB := Θ.codRestrict B hΘB
  let evB : MvPowerSeries (Fin N) κ →+* B := ΘB.comp MvPolynomial.C
  have hevB : ∀ ψ, (evB ψ : C) = ev ψ := hΘC
  let M : Ideal B := (maximalIdeal R).map ιB
  let w : Fin P.m → B := fun a => ΘB (X (Sum.inr a)) - ιB (P.y₀ a)
  have hwc : ∀ a, ((ιB (P.y₀ a) + w a : B) : C) = y a := fun a => by
    show ((ιB (P.y₀ a) + (ΘB (X (Sum.inr a)) - ιB (P.y₀ a)) : B) : C) = y a
    rw [add_sub_cancel]; show Θ _ = _; simp [Θ]
  have hJmax : ∀ b : B, (b : C) ∈ J → b ∈ maximalIdeal B := fun b hb hbu =>
    not_isUnit_of_mem hb (hbu.map B.subtype)
  let K : Ideal B := M ⊔ Ideal.span (Set.range w)
  have hιM : ∀ a ∈ maximalIdeal R, ιB a ∈ M := fun a ha => Ideal.mem_map_of_mem _ ha
  have hwK : ∀ a, w a ∈ K := fun a => Submodule.mem_sup_right (Ideal.subset_span ⟨a, rfl⟩)
  have hKmax : K ≤ maximalIdeal B := by
    refine sup_le (Ideal.map_le_iff_le_comap.2 fun a ha => hJmax _ (Ideal.mem_map_of_mem ι ha)) (Ideal.span_le.2 ?_)
    rintro _ ⟨a, rfl⟩
    refine hJmax _ ?_
    have : (w a : C) = y a - ι (P.y₀ a) := by rw [← hwc a]; show _ = ι (P.y₀ a) + (w a : C) - _; ring
    rw [this]; exact hy a
  have hevBX : ∀ i, evB (MvPowerSeries.X i) = ιB (P.y₀ (ar i)) + w (ar i) := fun i =>
    Subtype.ext (by rw [hevB, hevX, hwc])
  have hevBC : ∀ c, evB (MvPowerSeries.C c) = ιB (algebraMap κ R c) := fun c => Subtype.ext (by rw [hevB, hevC]; rfl)
  have hXK : ∀ i, evB (MvPowerSeries.X i) ∈ K := fun i => by
    rw [hevBX]; exact add_mem (Submodule.mem_sup_left (hιM _ (har i))) (hwK _)
  have hcoe : ∀ z : MvPolynomial (Fin P.m ⊕ Fin P.r) R,
      ((eval₂ ιB (Sum.elim (fun a => ιB (P.y₀ a) + w a) fun l => evB (ρ l (P.φ l))) z : B) : C) =
        eval₂ ι (extendedValues J ι P y) z := by
    intro z
    rw [← B.coe_subtype, eval₂_comp_left]
    congr 1
    funext v
    rcases v with a | l
    · exact hwc a
    · exact (hevB _).trans (hΦ l).symm
  have hKM : K ≤ M := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian K)
      (IsLocalRing.maximalIdeal_le_jacobson ⊥) (sup_le le_sup_left (Ideal.span_le.2 ?_))
    rintro _ ⟨a, rfl⟩
    have hXl : ∀ l i, (evB.comp (ρ l)) (MvPowerSeries.X i) ∈ K := fun l i => by
      rw [RingHom.comp_apply, hρX]; exact hXK _
    have h := mem_sup_sq_of_sub_initialValue_mem ιB M K le_sup_left hιM P w (fun l => evB (ρ l (P.φ l))) hwK
      (fun l => by
        have := map_sub_map_C_constantCoeff_mem K (evB.comp (ρ l)) (hXl l) (P.φ l)
        simpa only [RingHom.comp_apply, hρC, hevBC] using this)
      (fun l => by
        have := map_sub_linear_mem_sq K (evB.comp (ρ l)) (hXl l) (P.φ l)
        simpa only [RingHom.comp_apply, hρC, hρX, hevBC, hevBX, hemb] using this)
      (fun j => Subtype.ext ((hcoe _).trans (hG j))) a
    refine sup_le_sup_left ?_ M h
    rw [pow_two, smul_eq_mul]; exact Ideal.mul_mono_left hKmax
  have hpoly : ∀ x, ∃ r, ΘB x - ιB r ∈ M := by
    intro x
    induction x using MvPolynomial.induction_on with
    | C ψ => exact ⟨algebraMap κ R (ψ 0), hKM (hevBC _ ▸ map_sub_map_C_constantCoeff_mem K evB hXK ψ)⟩
    | add p q hp hq =>
      obtain ⟨r, hr⟩ := hp; obtain ⟨s, hs⟩ := hq
      refine ⟨r + s, ?_⟩
      have e : ΘB (p + q) - ιB (r + s) = (ΘB p - ιB r) + (ΘB q - ιB s) := by rw [map_add, map_add]; ring
      rw [e]; exact add_mem hr hs
    | mul_X p v hp =>
      obtain ⟨r, hr⟩ := hp
      obtain ⟨s, hs⟩ : ∃ s, ΘB (X v) - ιB s ∈ M := by
        rcases v with s | a
        · refine ⟨s, ?_⟩
          have : ΘB (X (Sum.inl s)) = ιB s := Subtype.ext (by show Θ _ = ι _; simp [Θ])
          rw [this, sub_self]; exact zero_mem _
        · exact ⟨P.y₀ a, hKM (hwK a)⟩
      refine ⟨r * s, ?_⟩
      have e : ΘB (p * X v) - ιB (r * s) = (ΘB p - ιB r) * ΘB (X v) + ιB r * (ΘB (X v) - ιB s) := by
        rw [map_mul, map_mul]; ring
      rw [e]; exact add_mem (Ideal.mul_mem_right _ _ hr) (Ideal.mul_mem_left _ _ hs)
  have h1 : ∀ b : B, ∃ r, b - ιB r ∈ M := by
    intro b
    obtain ⟨x, s, hs, h⟩ := (hmem b).1 b.2
    obtain ⟨rx, hrx⟩ := hpoly x
    obtain ⟨rs, hrs⟩ := hpoly s
    have h2 := coe_mem_pow_of_mem_map_pow B hB 1 _ (by rw [pow_one]; exact hrs)
    rw [pow_one] at h2
    obtain ⟨t, ht⟩ := (isUnit_of_sub_algebraMap_mem (a := rs) hs h2).exists_right_inv
    have hb : b * ΘB s = ΘB x := Subtype.ext h
    have ht' : ιB rs * ιB t = 1 := by rw [← map_mul, ht, map_one]
    refine ⟨rx * t, ?_⟩
    have e : b - ιB (rx * t) = ιB t * (ΘB x - ιB rx) - b * ιB t * (ΘB s - ιB rs) := by
      rw [map_mul]; linear_combination (-b) * ht' + ιB t * hb
    rw [e]; exact sub_mem (Ideal.mul_mem_left _ _ hrx) (Ideal.mul_mem_left _ _ hrs)
  have hd := exists_sub_mem_map_maximalIdeal_pow B hB h1
  have hHΘ : ∀ x, IsHenselRepresentative κ F (Θ x) := by
    intro x
    induction x using MvPolynomial.induction_on with
    | C ψ => rw [hΘC, hev]; exact isHenselRepresentative_seriesLimit P y hy hG hS ar har ψ
    | add p q hp hq => rw [map_add]; exact isHenselRepresentative_add hR hp hq
    | mul_X p v hp =>
      rw [map_mul]
      refine isHenselRepresentative_mul hR hp ?_
      rcases v with s | a
      · have : Θ (X (Sum.inl s)) = ι s := by simp [Θ]
        rw [this]; exact isHenselRepresentative_algebraMap hR _
      · have : Θ (X (Sum.inr a)) = y a := by simp [Θ]
        rw [this]; exact isHenselRepresentative_solution P y hy hG hS a
  refine ⟨B, hB, hBn, hloc, hu, fun i => ?_, fun b hb => ?_, dvd_of_coe_dvd B hB hd, hd⟩
  · obtain ⟨z, a, hz⟩ := hP i
    exact ⟨_, hcoe z ▸ Subtype.coe_prop _, represents_eval₂_of_isGivenByPolynomial P y hy hG hz⟩
  · obtain ⟨x, s, hs, h⟩ := (hmem b).1 hb
    obtain ⟨d, hd'⟩ := hs.exists_right_inv
    have e : b = Θ x * d := by rw [← h, mul_assoc, hd', mul_one]
    obtain ⟨g', a, k1, k2, -⟩ := isHenselRepresentative_mul hR (hHΘ x) (isHenselRepresentative_of_mul_eq_one hR hd' (hHΘ s))
    exact ⟨g', ⟨a, k1⟩, e ▸ k2⟩

end Desingularization.LogResolution.ThickLocalUniformization
