import Mathlib
import Desingularization.SemistableReduction.StrictSemistability.KnudsenMumfordWaterman
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.ConeComplexes

namespace Desingularization.SemistableReduction.RationalConeComplexes

theorem exists_linearForm_eq_on_isLinearIndep {r : ℕ} {C : Finset (RatVec r)} (hC : IsLinearIndep C) (φ : RatVec r → ℚ) :
    ∃ u : LinearForm r, ∀ a ∈ C, u a = φ a := by
  have hli : LinearIndependent ℚ (fun x : (C : Set (RatVec r)) => (x : RatVec r)) := hC
  let b := Module.Basis.span hli
  obtain ⟨u, hu⟩ := LinearMap.exists_extend (b.constr ℚ (fun x => φ x))
  refine ⟨u, fun a ha => ?_⟩
  have key : ((b ⟨a, Finset.mem_coe.mpr ha⟩ : Submodule.span ℚ (Set.range fun x : (C : Set (RatVec r)) => (x : RatVec r))) : RatVec r) = a := by
    simp [b, Module.Basis.span_apply]
  have h := congrArg (fun f => f (b ⟨a, Finset.mem_coe.mpr ha⟩)) hu
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.constr_basis, key] at h
  exact h

theorem exists_pos_le_of_forall_pos {ι : Type*} [DecidableEq ι] (F : Finset ι) (d : ι → ℚ) (hd : ∀ i ∈ F, 0 < d i) :
    ∃ ε : ℚ, 0 < ε ∧ ∀ i ∈ F, ε ≤ d i := by
  induction F using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert x F hx ih =>
    obtain ⟨ε, hε, h⟩ := ih (fun i hi => hd i (Finset.mem_insert_of_mem hi))
    refine ⟨min ε (d x), lt_min hε (hd x (Finset.mem_insert_self _ _)), fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h i hi)

theorem existsStrictMajorantOfTight : ExistsStrictMajorantOfTight := by
  intro r B S g hs hS
  classical
  obtain ⟨hSB, m, hm, hmS⟩ := hS
  set C := B.filter (fun a => m a = g a) with hCdef
  have hCt : IsTight B g C :=
    ⟨Finset.filter_subset _ _, m, hm, fun a ha => (Finset.mem_filter.mp ha).2⟩
  have hCi : IsLinearIndep C := hs C hCt
  have hSC : S ⊆ C := fun a ha => Finset.mem_filter.mpr ⟨hSB ha, hmS a ha⟩
  obtain ⟨u, hu⟩ := exists_linearForm_eq_on_isLinearIndep hCi (fun a => if a ∈ S then 0 else 1)
  have hmarg : ∀ a ∈ B, a ∉ C → 0 < m a - g a := fun a ha haC => by
    have h1 := hm a ha
    have h2 : m a ≠ g a := fun h => haC (Finset.mem_filter.mpr ⟨ha, h⟩)
    exact sub_pos.mpr (lt_of_le_of_ne h1 (Ne.symm h2))
  obtain ⟨ε, hε, hεB⟩ := exists_pos_le_of_forall_pos (B.filter (fun a => a ∉ C))
    (fun a => (m a - g a) / (|u a| + 1)) (fun a ha => by
      obtain ⟨ha, haC⟩ := Finset.mem_filter.mp ha
      exact div_pos (hmarg a ha haC) (by positivity))
  refine ⟨m + ε • u, fun a ha => ?_, fun a ha haS => ?_⟩
  · have h := hu a (hSC ha)
    simp only [if_pos ha] at h
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h, mul_zero, add_zero]
    exact hmS a ha
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    by_cases haC : a ∈ C
    · have h := hu a haC
      simp only [if_neg haS] at h
      have h2 : m a = g a := (Finset.mem_filter.mp haC).2
      rw [h, h2]; linarith
    · have h1 := hεB a (Finset.mem_filter.mpr ⟨ha, haC⟩)
      have h3 := hmarg a ha haC
      have hpos : (0 : ℚ) < |u a| + 1 := by positivity
      have h4 : (m a - g a) / (|u a| + 1) * (|u a| + 1) = m a - g a := div_mul_cancel₀ _ hpos.ne'
      have h5 : ε * |u a| ≤ (m a - g a) / (|u a| + 1) * |u a| :=
        mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      have h6 := mul_le_mul_of_nonneg_left (neg_abs_le (u a)) hε.le
      have h7 : 0 < (m a - g a) / (|u a| + 1) := div_pos h3 hpos
      nlinarith

theorem tightIffTightFace : TightIffTightFace := by
  intro r B B₀ S g u hu hB₀ hS
  have hB₀B : B₀ ⊆ B := fun a ha => ((hB₀ a).mp ha).1
  constructor
  · rintro ⟨-, m, hm, hmS⟩
    exact ⟨hS, m, fun a ha => hm a (hB₀B ha), hmS⟩
  · rintro ⟨-, m, hm, hmS⟩
    refine ⟨hS.trans hB₀B, m + (∑ a ∈ B, |g a - m a| / u a) • u, fun a ha => ?_, fun a ha => ?_⟩
    · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      by_cases h0 : u a = 0
      · have := hm a ((hB₀ a).mpr ⟨ha, h0⟩)
        rw [h0, mul_zero, add_zero]; exact this
      · have hpos : 0 < u a := lt_of_le_of_ne (hu a ha) (Ne.symm h0)
        have hK : |g a - m a| / u a ≤ ∑ b ∈ B, |g b - m b| / u b :=
          Finset.single_le_sum (f := fun b => |g b - m b| / u b)
            (fun b hb => div_nonneg (abs_nonneg _) (hu b hb)) ha
        have h1 : |g a - m a| ≤ (∑ b ∈ B, |g b - m b| / u b) * u a := by
          have := mul_le_mul_of_nonneg_right hK hpos.le
          rwa [div_mul_cancel₀ _ h0] at this
        have h2 := le_abs_self (g a - m a)
        linarith
    · have h0 : u a = 0 := ((hB₀ a).mp (hS ha)).2
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h0, mul_zero, add_zero]
      exact hmS a ha

theorem tightIffTightImage : TightIffTightImage := by
  intro r r' f B S g g' hf hg
  constructor
  · rintro ⟨hSB, m, hm, hmS⟩
    obtain ⟨h, hh⟩ := LinearMap.exists_leftInverse_of_injective f (LinearMap.ker_eq_bot.mpr hf)
    have hhf : ∀ x, h (f x) = x := fun x => by
      have := congrArg (fun k => k x) hh
      simpa using this
    refine ⟨hSB, Finset.image_subset_image hSB, m ∘ₗ h, ?_, ?_⟩
    · intro b hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      rw [hg a ha, LinearMap.comp_apply, hhf]; exact hm a ha
    · intro b hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      rw [hg a (hSB ha), LinearMap.comp_apply, hhf]; exact hmS a ha
  · rintro ⟨hSB, -, m', hm', hmS'⟩
    refine ⟨hSB, m' ∘ₗ f, fun a ha => ?_, fun a ha => ?_⟩
    · rw [LinearMap.comp_apply, ← hg a ha]; exact hm' _ (Finset.mem_image_of_mem f ha)
    · rw [LinearMap.comp_apply, ← hg a (hSB ha)]; exact hmS' _ (Finset.mem_image_of_mem f ha)

theorem tightContactOfPerturbation : TightContactOfPerturbation := by
  intro r B C S g η ε m hC hε hSC hT
  obtain ⟨hm, hCm⟩ := hC
  obtain ⟨-, m', hm', hmS'⟩ := hT
  refine ⟨hSC, ε⁻¹ • (m' - m), fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨haB, hma⟩ := (hCm a).mp ha
    have h1 : g a + ε * η a ≤ m' a := hm' a haB
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]
    rw [hma, show ε⁻¹ * (m' a - g a) = (m' a - g a) / ε by ring, le_div_iff₀ hε]
    linarith
  · obtain ⟨haB, hma⟩ := (hCm a).mp (hSC ha)
    have h2 : m' a = g a + ε * η a := hmS' a ha
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]
    rw [hma, h2, add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]

end Desingularization.SemistableReduction.RationalConeComplexes
