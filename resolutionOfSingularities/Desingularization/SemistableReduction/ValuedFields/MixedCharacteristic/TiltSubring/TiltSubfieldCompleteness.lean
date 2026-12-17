import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.TiltSubring.TiltSubring
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.TiltOfAlgebraicClosure

open Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.HenselizationClosure Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.SeparableTowerInduction

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {Ωb : Type u} [Field Ωb] [CharP Ωb p] [PerfectRing Ωb p] {wb : Valuation Ωb ℝ≥0} {sh : Ωb →* Ω}
  {F : IntermediateField k Ω}

theorem pthRoot_mem_tiltSubfield (T : IsTilt p w wb sh) (hp : w (p : Ω) < 1) {z : Ωb} (hz : z ∈ tiltSubring T hp F) :
    ∃ y ∈ tiltSubring T hp F, y ^ p = z :=
  ⟨root p 1 z, MemTiltSubring.pthRoot hz 1, by simpa using pthRoot_pow p 1 z⟩

instance instCharPTiltSubring (T : IsTilt p w wb sh) (hp : w (p : Ω) < 1) : CharP (tiltSubring T hp F) p :=
  (RingHom.charP_iff (tiltSubring T hp F).subtype (tiltSubring T hp F).subtype.injective p).2 inferInstance

theorem tiltSubfield_perfectRing (T : IsTilt p w wb sh) (hp : w (p : Ω) < 1) : PerfectRing (tiltSubring T hp F) p :=
  PerfectRing.ofSurjective _ p fun x => by
    obtain ⟨y, hy, hyp⟩ := pthRoot_mem_tiltSubfield T hp x.2
    exact ⟨⟨y, hy⟩, Subtype.ext (by simpa [frobenius_def] using hyp)⟩

theorem isClosed_limit_mem (T : IsTilt p w wb sh) (hp : w (p : Ω) < 1) (hp0 : w (p : Ω) ≠ 0) {z : Ωb}
    (hz : ∀ ε : ℝ≥0, 0 < ε → ∃ y, MemTiltSubring p w sh F y ∧ wb (z - y) < ε) : MemAlgebraicClosure w F (sh z) := by
  by_cases h0 : z = 0
  · rw [h0, T.sharp_zero]; exact mem_closure_of_mem F.zero_mem
  have hz0 : 0 < wb z := pos_iff_ne_zero.2 (by simpa using h0)
  refine mem_closure_trans (L := closureField w F) (fun b hb => hb) fun ε hε => ?_
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos hε hz0) hp
  have hδ : 0 < w (p : Ω) ^ p ^ M * wb z := mul_pos (pow_pos (pos_iff_ne_zero.2 hp0) _) hz0
  obtain ⟨y, hy, hzy⟩ := hz _ hδ
  refine ⟨sh y, hy.sharp, ?_⟩
  have h1 : wb (y * z⁻¹ - 1) ≤ w (p : Ω) ^ p ^ M := by
    have e : y * z⁻¹ - 1 = (y - z) * z⁻¹ := by field_simp
    rw [e, map_mul, map_inv₀, Valuation.map_sub_swap]
    exact (mul_inv_le_iff₀ hz0).2 hzy.le
  have h2 : wb (y * z⁻¹) ≤ 1 := by
    have e : y * z⁻¹ = (y * z⁻¹ - 1) + 1 := by ring
    rw [e]
    exact (wb.map_add _ _).trans (max_le (h1.trans (pow_le_one₀ zero_le hp.le)) (by rw [map_one]))
  have h3 := T.continuous hp.le h2 (by rw [map_one]) M h1
  have e : sh z - sh y = - ((sh (y * z⁻¹) - sh 1) * sh z) := by
    rw [sub_mul, ← map_mul, inv_mul_cancel_right₀ h0, map_one, one_mul]; ring
  rw [e, Valuation.map_neg, map_mul, T.isom z]
  calc w (sh (y * z⁻¹) - sh 1) * wb z ≤ w (p : Ω) ^ (M + 1) * wb z := by gcongr
    _ ≤ w (p : Ω) ^ M * wb z := by
        gcongr ?_ * _
        exact pow_le_pow_of_le_one zero_le hp.le (Nat.le_succ M)
    _ < ε := (lt_div_iff₀ hz0).1 hM

theorem isClosed_tiltSubfield (T : IsTilt p w wb sh) (hp : w (p : Ω) < 1) (hp0 : w (p : Ω) ≠ 0) {z : Ωb}
    (hz : ∀ ε : ℝ≥0, 0 < ε → ∃ y ∈ tiltSubring T hp F, wb (z - y) < ε) : z ∈ tiltSubring T hp F := by
  intro N
  refine isClosed_limit_mem T hp hp0 fun ε hε => ?_
  obtain ⟨y, hy, hzy⟩ := hz (ε ^ p ^ N) (pow_pos hε _)
  refine ⟨root p N y, MemTiltSubring.pthRoot hy N, ?_⟩
  rw [← map_sub]
  rw [← tiltValuation_pthRoot_pow p wb N (z - y)] at hzy
  exact lt_of_pow_lt_pow_left₀ _ zero_le hzy

noncomputable def subringValuation (T : IsTilt p w wb sh) (hp : w (p : Ω) < 1) (F : IntermediateField k Ω) :
    Valuation (tiltSubring T hp F) ℝ≥0 := wb.comap (tiltSubring T hp F).subtype

theorem subfieldValuation_apply (T : IsTilt p w wb sh) (hp : w (p : Ω) < 1) (z : tiltSubring T hp F) :
    subringValuation T hp F z = wb (z : Ωb) := rfl

theorem tiltSubfield_completeSpace (T : IsTilt p w wb sh) (hp : w (p : Ω) < 1) (hp0 : w (p : Ω) ≠ 0) :
    PositiveCharacteristic.IsCompleteValuation (subringValuation T hp F) := by
  intro a ha
  obtain ⟨b, hb⟩ := T.complete (fun n => (a n : Ωb)) ha
  have hbm : b ∈ tiltSubring T hp F := isClosed_tiltSubfield T hp hp0 fun ε hε => by
    obtain ⟨N, hN⟩ := hb ε hε
    exact ⟨a N, (a N).2, by rw [Valuation.map_sub_swap]; exact hN N le_rfl⟩
  exact ⟨⟨b, hbm⟩, hb⟩

theorem valuation_of_mem_closure {x : Ω} (hx : MemAlgebraicClosure w F x) : ∃ c ∈ F, w c = w x := by
  by_cases h0 : x = 0
  · exact ⟨0, F.zero_mem, by rw [h0]⟩
  · obtain ⟨c, hc, h⟩ := hx (w x) (pos_iff_ne_zero.2 (by simpa using h0))
    rw [Valuation.map_sub_swap] at h
    exact ⟨c, hc, Valuation.map_eq_of_sub_lt w h⟩

theorem valuation_tiltSubfield (T : IsTilt p w wb sh) {z : Ωb} (hz : MemTiltSubring p w sh F z) : ∃ c ∈ F, w c = wb z := by
  rw [← T.isom]; exact valuation_of_mem_closure hz.sharp

theorem exists_pthRoots (hF : ∀ a ∈ F, ∃ b ∈ F, b ^ p = a) {a : Ω} (ha : a ∈ F) :
    ∃ s : ℕ → Ω, s 0 = a ∧ (∀ N, s N ∈ F) ∧ ∀ N, s (N + 1) ^ p = s N := by
  choose f hf hfp using fun x : F => hF x.1 x.2
  let s : ℕ → F := fun N => Nat.rec (motive := fun _ => F) ⟨a, ha⟩ (fun _ x => ⟨f x, hf x⟩) N
  let t : ℕ → Ω := fun N => (s N).1
  have h1 : ∀ N, t N ∈ F := fun N => (s N).2
  have h2 : ∀ N, t (N + 1) ^ p = t N := fun N => hfp (s N)
  exact ⟨t, rfl, h1, h2⟩

theorem exists_sharp_eq (T : IsTilt p w wb sh) (hF : ∀ a ∈ F, ∃ b ∈ F, b ^ p = a) {a : Ω} (ha : a ∈ F) :
    ∃ z, MemTiltSubring p w sh F z ∧ sh z = a := by
  obtain ⟨s, hs0, hsF, hs⟩ := exists_pthRoots hF ha
  obtain ⟨z, hz⟩ := T.lift s hs
  refine ⟨z, fun N => by rw [show sh (root p N z) = s N from hz N]; exact mem_closure_of_mem (hsF N), ?_⟩
  rw [← hs0, ← hz 0]
  exact congrArg sh (pthRoot_zero p z).symm

theorem range_subfieldValuation (T : IsTilt p w wb sh) (hp : w (p : Ω) < 1) (hF : ∀ a ∈ F, ∃ b ∈ F, b ^ p = a) :
    Set.range (subringValuation T hp F) = w '' (F : Set Ω) := by
  ext t
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨c, hc, h⟩ := valuation_tiltSubfield T z.2
    exact ⟨c, hc, h⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨z, hz, h⟩ := exists_sharp_eq T hF ha
    exact ⟨⟨z, hz⟩, by rw [subfieldValuation_apply, ← T.isom, h]⟩

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.TiltOfAlgebraicClosure
