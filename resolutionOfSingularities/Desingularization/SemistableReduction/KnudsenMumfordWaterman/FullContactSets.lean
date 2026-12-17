import Mathlib
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.ConeComplexes
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.FarkasLemma
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.ContactSets

namespace Desingularization.SemistableReduction.RationalConeComplexes

open Finset

theorem eqOn_ratSpan_of_isContactSet {r : ℕ} {B C : Finset (RatVec r)} {g : RatVec r → ℚ} {m1 m2 : LinearForm r}
    (h1 : IsContactSet B g m1 C) (h2 : IsContactSet B g m2 C) : ∀ x ∈ ratSpan C, m1 x = m2 x := by
  intro x hx
  refine LinearMap.eqOn_span (R := ℚ) ?_ hx
  intro a ha
  rw [((h1.2 a).1 ha).2, ((h2.2 a).1 ha).2]

theorem mem_ratSpan_of_mem_finiteCone {r : ℕ} {B : Finset (RatVec r)} {p : RatVec r} (hp : p ∈ finiteCone B) : p ∈ ratSpan B := by
  obtain ⟨lam, -, hpe⟩ := hp
  rw [hpe]
  exact Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ (Submodule.subset_span (mem_coe.2 ha))

theorem existsFullContactSetMemCone : ExistsFullContactSetMemCone := by
  intro r B g p hpt hp
  classical
  obtain ⟨l, hl⟩ := hpt
  set K := ∑ a ∈ B, |g a| / l a with hK
  have hm0 : IsMajorant B g (K • l) := by
    intro a ha
    have h1 : |g a| / l a ≤ K :=
      single_le_sum (f := fun a => |g a| / l a)
        (fun b hb => div_nonneg (abs_nonneg _) (le_of_lt (hl b hb))) ha
    have h2 : |g a| ≤ K * l a := (div_le_iff₀ (hl a ha)).1 h1
    simp only [LinearMap.smul_apply, smul_eq_mul]
    linarith [le_abs_self (g a)]
  set F := B.powerset.filter (fun C => IsFullContactSet B g C) with hF
  let μ : Finset (RatVec r) → LinearForm r := fun C => if h : IsFullContactSet B g C then Classical.choose h.1 else 0
  have hμ : ∀ C, IsFullContactSet B g C → IsContactSet B g (μ C) C := fun C h => by
    simp only [μ, dif_pos h]
    exact Classical.choose_spec h.1
  have hmemF : ∀ m C, IsContactSet B g m C → ratSpan C = ratSpan B → C ∈ F := by
    intro m C hc hsp
    refine mem_filter.2 ⟨mem_powerset.2 ?_, ⟨m, hc⟩, hsp⟩
    intro a ha
    exact ((hc.2 a).1 ha).1
  have hFne : F.Nonempty := by
    obtain ⟨m', C, hc, hsp, -, -⟩ := existsFullContactLeOfMajorant r B g _ p hm0 hp
    exact ⟨C, hmemF m' C hc hsp⟩
  obtain ⟨Cs, hCsF, hCsmin⟩ := F.exists_min_image (fun C => μ C p) hFne
  have hCsfull : IsFullContactSet B g Cs := (mem_filter.1 hCsF).2
  have hCsB : Cs ⊆ B := mem_powerset.1 (mem_filter.1 hCsF).1
  set ms := μ Cs with hmsd
  have hms : IsContactSet B g ms Cs := hμ Cs hCsfull
  have hpsp : p ∈ ratSpan B := mem_ratSpan_of_mem_finiteCone hp
  have hbest : ∀ m, IsMajorant B g m → ms p ≤ m p := by
    intro m hm
    obtain ⟨m', C, hc, hsp, -, hle⟩ := existsFullContactLeOfMajorant r B g m p hm hp
    have h1 : μ Cs p ≤ μ C p := hCsmin C (hmemF m' C hc hsp)
    have h2 : μ C p = m' p := eqOn_ratSpan_of_isContactSet (hμ C ⟨⟨m', hc⟩, hsp⟩) hc p (hsp ▸ hpsp)
    linarith
  let f : Option (RatVec r) → RatVec r × ℚ := fun o => match o with
    | none => (0, -1)
    | some a => (a, g a)
  by_cases hq : ∃ c : Option (RatVec r) → ℚ, (∀ i, 0 ≤ c i) ∧
      ((p, ms p) : RatVec r × ℚ) = ∑ i ∈ B.insertNone, c i • f i
  · obtain ⟨c, hc, hce⟩ := hq
    rw [sum_insertNone] at hce
    have hfst : p = ∑ a ∈ B, c (some a) • a := by
      have := congrArg Prod.fst hce
      simpa [f, Prod.fst_sum] using this
    have hsnd : ms p = -c none + ∑ a ∈ B, c (some a) * g a := by
      have := congrArg Prod.snd hce
      simp [f, Prod.snd_sum] at this
      linarith
    have hmsp : ms p = ∑ a ∈ B, c (some a) * ms a := by
      conv_lhs => rw [hfst]
      rw [map_sum]
      simp [map_smul]
    have hterm : ∀ a ∈ B, 0 ≤ c (some a) * (ms a - g a) :=
      fun a ha => mul_nonneg (hc _) (sub_nonneg.2 (hms.1 a ha))
    have hdiff : ∑ a ∈ B, c (some a) * (ms a - g a) =
        ∑ a ∈ B, c (some a) * ms a - ∑ a ∈ B, c (some a) * g a := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro a _
      ring
    have hzero : ∀ a ∈ B, c (some a) * (ms a - g a) = 0 := by
      have h0 : ∑ a ∈ B, c (some a) * (ms a - g a) = 0 := by
        have := hc none
        have := sum_nonneg hterm
        linarith
      exact (sum_eq_zero_iff_of_nonneg hterm).1 h0
    refine ⟨Cs, hCsfull, fun a => c (some a), fun a => hc _, ?_⟩
    rw [hfst]
    refine (sum_subset hCsB ?_).symm
    intro x hxB hxC
    have hne : ms x ≠ g x := fun h => hxC ((hms.2 x).2 ⟨hxB, h⟩)
    rcases mul_eq_zero.1 (hzero x hxB) with h | h
    · simp [h]
    · exact absurd (sub_eq_zero.1 h) hne
  · exfalso
    obtain ⟨u, hu, hup⟩ := exists_linearMap_separating_of_not_mem_cone (V := RatVec r × ℚ) B.insertNone f (p, ms p) hq
    set ux : LinearForm r := u.comp (LinearMap.inl ℚ (RatVec r) ℚ) with hux_d
    set s := u ((0 : RatVec r), (1 : ℚ)) with hs_d
    have hux : ∀ x z, u (x, z) = ux x + z * s := by
      intro x z
      have : ((x, z) : RatVec r × ℚ) = (x, 0) + z • ((0 : RatVec r), (1 : ℚ)) := by simp
      rw [this, map_add, map_smul, smul_eq_mul]
      simp [hux_d, hs_d]
    have hs : s ≤ 0 := by
      have h := hu none (by simp)
      simp only [f] at h
      rw [hux] at h
      simp at h
      linarith
    have hua : ∀ a ∈ B, 0 ≤ ux a + g a * s := by
      intro a ha
      have h := hu (some a) (by simp [ha])
      simp only [f] at h
      rwa [hux] at h
    rw [hux] at hup
    rcases lt_or_eq_of_le hs with hs' | hs'
    · set k := -s with hk
      have hk0 : 0 < k := by linarith
      have hmaj : IsMajorant B g (k⁻¹ • ux) := by
        intro a ha
        simp only [LinearMap.smul_apply, smul_eq_mul, inv_mul_eq_div]
        rw [le_div_iff₀ hk0]
        have := hua a ha
        linarith
      have h1 := hbest _ hmaj
      simp only [LinearMap.smul_apply, smul_eq_mul, inv_mul_eq_div] at h1
      rw [le_div_iff₀ hk0] at h1
      linarith
    · rw [hs'] at hua hup
      have h1 : 0 ≤ ux p := nonneg_of_mem_finiteCone hp ux (fun a ha => by simpa using hua a ha)
      simp at hup
      linarith

end Desingularization.SemistableReduction.RationalConeComplexes
