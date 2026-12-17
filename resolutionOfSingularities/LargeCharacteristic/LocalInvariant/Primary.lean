import LargeCharacteristic.LocalInvariant.AdmissibleFacts
import LargeCharacteristic.CentreIdealFacts
import LargeCharacteristic.CentreFacts

noncomputable section

namespace LargeCharacteristic

open IsLocalRing
open scoped ENNReal

namespace LocalInvariant

variable {D : Type*} [CommRing D] [IsLocalRing D]

private theorem primary_mem_ideal_iff {σ k : Type*} [Fintype σ] [Field k] (w : σ → ℝ)
    (hw : ∀ s, 0 ≤ w s) {a : ℝ} (_ha : 0 ≤ a) (g : MvPowerSeries σ k) :
    g ∈ (Centre.standard w hw).ideal a ↔ ENNReal.ofReal a ≤ (Centre.standard w hw).value g := by
  rw [(Centre.standard w hw).mem_ideal_iff (φ := AlgEquiv.refl) (fun _ => rfl),
    (Centre.standard w hw).value_eq_iInf (φ := AlgEquiv.refl) (fun _ => rfl)]
  simp only [le_iInf_iff]
  refine forall_congr' fun b => forall_congr' fun _ => ?_
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun s _ =>
    mul_nonneg (Nat.cast_nonneg _) (hw s) : 0 ≤ exponentWeight (Centre.standard (k := k) w hw).w b)).symm

private theorem primary_mem_plusIdeal {σ k : Type*} [Fintype σ] [Field k] (w : σ → ℝ)
    (hw : ∀ s, 0 ≤ w s) {u : MvPowerSeries σ k} (hu : (Centre.standard w hw).value u ≠ 0) :
    u ∈ (Centre.standard w hw).plusIdeal := by
  classical
  obtain ⟨a, ha0, -, hle⟩ := admissibleFacts_exists_small w
  rw [← admissibleFacts_ideal_eq_plusIdeal (Centre.standard w hw) ha0 hle,
    primary_mem_ideal_iff w hw ha0.le]
  rw [(Centre.standard w hw).value_eq_iInf (φ := AlgEquiv.refl) (fun _ => rfl)] at hu ⊢
  refine le_iInf₂ fun b hb => ?_
  have hnn : 0 ≤ exponentWeight (Centre.standard (k := k) w hw).w b :=
    Finset.sum_nonneg fun s _ => mul_nonneg (Nat.cast_nonneg _) (hw s)
  have hpos : 0 < exponentWeight (Centre.standard (k := k) w hw).w b := by
    refine lt_of_le_of_ne hnn fun h0 => hu (le_antisymm ?_ bot_le)
    refine (iInf₂_le b hb).trans ?_
    rw [← h0, ENNReal.ofReal_zero]
  obtain ⟨s, hs, hws⟩ : ∃ s, b s ≠ 0 ∧ 0 < w s := by
    by_contra hno
    push Not at hno
    have h0 : exponentWeight (Centre.standard (k := k) w hw).w b = 0 := by
      refine Finset.sum_eq_zero fun s _ => ?_
      by_cases hbs : b s = 0
      · simp [hbs]
      · have hw0 : w s = 0 := le_antisymm (hno s hbs) (hw s)
        show (b s : ℝ) * w s = 0
        simp [hw0]
    exact absurd h0 hpos.ne'
  refine ENNReal.ofReal_le_ofReal ((hle s hws).trans ?_)
  have h1 : (b s : ℝ) * w s ≤ exponentWeight (Centre.standard (k := k) w hw).w b :=
    Finset.single_le_sum (f := fun t => (b t : ℝ) * w t)
      (fun t _ => mul_nonneg (Nat.cast_nonneg _) (hw t)) (Finset.mem_univ s)
  refine le_trans ?_ h1
  exact le_mul_of_one_le_left (hw s) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hs)

private theorem primary_value_pow {σ k : Type*} [Fintype σ] [Field k] (C : Centre σ k)
    (u : MvPowerSeries σ k) (n : ℕ) : C.value (u ^ n) = n * C.value u := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, C.value_mul, ih]; push_cast; ring

theorem weightedProjection_ideal_isPrimary (_hD : IsClassDD D) (F : WeightedProjection D) {a : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) :
    (F.ideal a).IsPrimary ∧
      (F.ideal a).radical = Ideal.span (Set.range F.x) ⊔ F.centre.plusIdeal.map F.φ := by
  classical
  have hρ : 0 < projectionRank D F.φ := F.isCharacteristicSystem.deg_eq ▸ F.system.deg_pos
  have hJ : F.ideal a = rootIdeal F.isProjection F.centre a := by
    rw [show F.centre = Centre.standard F.w F.w_nonneg from rfl, rootIdeal_eq_sup F.isProjection F.surjective_eval F.isCharacteristicSystem F.admissible ha1]
    simp [WeightedProjection.ideal, WeightedProjection.centre]
  have hF3 : ∀ g, F.φ g ∈ F.ideal a ↔ g ∈ F.centre.ideal a := fun g => by
    rw [hJ]
    exact rootIdeal_map_mem_iff F.isProjection hρ F.centre g a
  have hF1 : ∀ d, ∃ h, d - F.φ h ∈ Ideal.span (Set.range F.x) := fun d => by
    obtain ⟨h, hh⟩ := rootIdeal_exists_sub_mem F.surjective_eval 0 d
    exact ⟨h, by simpa using hh⟩
  have hxJ : Ideal.span (Set.range F.x) ≤ F.ideal a := le_sup_left
  have hval : ∀ g, g ∈ F.centre.ideal a ↔ ENNReal.ofReal a ≤ F.centre.value g :=
    primary_mem_ideal_iff F.w F.w_nonneg ha.le
  have hred : ∀ d h, d - F.φ h ∈ Ideal.span (Set.range F.x) →
      (d ∈ F.ideal a ↔ h ∈ F.centre.ideal a) := by
    intro d h hdh
    rw [← hF3]
    constructor
    · intro hd
      have h2 := Ideal.sub_mem _ hd (hxJ hdh)
      rwa [sub_sub_cancel] at h2
    · intro hh
      have h2 := Ideal.add_mem _ hh (hxJ hdh)
      rwa [add_sub_cancel] at h2
  have hapos : ENNReal.ofReal a ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact ha
  have hrad_le : (F.ideal a).radical ≤ Ideal.span (Set.range F.x) ⊔ F.centre.plusIdeal.map F.φ := by
    rintro z ⟨k, hk⟩
    obtain ⟨u, hu⟩ := hF1 z
    have hzk : z ^ k - F.φ (u ^ k) ∈ Ideal.span (Set.range F.x) := by
      obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow z (F.φ u) k
      rw [map_pow, hc]
      exact Ideal.mul_mem_right _ _ hu
    have huk : u ^ k ∈ F.centre.ideal a := (hred _ _ hzk).mp hk
    have hv : F.centre.value u ≠ 0 := by
      intro h0
      rw [hval, primary_value_pow, h0, mul_zero] at huk
      exact hapos (le_antisymm huk bot_le)
    have hup : u ∈ F.centre.plusIdeal := primary_mem_plusIdeal F.w F.w_nonneg hv
    have h2 : z = (z - F.φ u) + F.φ u := by ring
    rw [h2]
    exact Ideal.add_mem _ (Ideal.mem_sup_left hu)
      (Ideal.mem_sup_right (Ideal.mem_map_of_mem F.φ hup))
  have hle_rad : Ideal.span (Set.range F.x) ⊔ F.centre.plusIdeal.map F.φ ≤ (F.ideal a).radical := by
    refine sup_le (hxJ.trans Ideal.le_radical) (Ideal.map_le_iff_le_comap.mpr ?_)
    show Ideal.span _ ≤ _
    rw [Ideal.span_le]
    rintro _ ⟨s, hs, rfl⟩
    have hws : 0 < F.centre.w s := hs
    refine ⟨⌈a / F.centre.w s⌉₊, ?_⟩
    rw [← map_pow]
    refine (hF3 _).mpr (F.centre.ideal_antitone ?_ (admissibleFacts_pow_mem F.centre s _))
    exact (div_le_iff₀ hws).mp (Nat.le_ceil _)
  have hrad := le_antisymm hrad_le hle_rad
  refine ⟨Ideal.isPrimary_iff.mpr ⟨fun htop => ?_, fun {y z} hyz => ?_⟩, hrad⟩
  · have h1 : (1 : MvPowerSeries (Fin F.n) (ResidueField D)) ∈ F.centre.ideal a :=
      (hred 1 1 (by simp)).mp (htop ▸ Submodule.mem_top)
    rw [hval, F.centre.value_one] at h1
    exact hapos (le_antisymm h1 bot_le)
  · obtain ⟨v, hv⟩ := hF1 y
    obtain ⟨u, hu⟩ := hF1 z
    have hyz' : y * z - F.φ (v * u) ∈ Ideal.span (Set.range F.x) := by
      have e : y * z - F.φ (v * u) = y * (z - F.φ u) + F.φ u * (y - F.φ v) := by
        rw [map_mul]; ring
      rw [e]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hu) (Ideal.mul_mem_left _ _ hv)
    have hvu : v * u ∈ F.centre.ideal a := (hred _ _ hyz').mp hyz
    by_cases hz : z ∈ (F.ideal a).radical
    · exact Or.inr hz
    · left
      have hu0 : F.centre.value u = 0 := by
        by_contra hne
        apply hz
        rw [hrad]
        have h2 : z = (z - F.φ u) + F.φ u := by ring
        rw [h2]
        exact Ideal.add_mem _ (Ideal.mem_sup_left hu)
          (Ideal.mem_sup_right (Ideal.mem_map_of_mem F.φ (primary_mem_plusIdeal F.w F.w_nonneg hne)))
      rw [hval, F.centre.value_mul, hu0, add_zero] at hvu
      exact (hred _ _ hv).mpr ((hval v).mpr hvu)

end LocalInvariant

end LargeCharacteristic

end
