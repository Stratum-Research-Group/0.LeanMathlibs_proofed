import Desingularization.LogResolution.AdditivePolynomials.InfiniteDeckTowerCurve
import Desingularization.LogResolution.AdditivePolynomials.SubstitutionCoefficientUniformBound
import Desingularization.LogResolution.AdditivePolynomials.PowerCombinationApproximation
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.AffinoidGeneration
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

theorem completeSpace_of_sphericallyComplete {F : Type*} [PseudoMetricSpace F] (h : Desingularization.AbsorbingWords.SphericallyComplete F) :
    CompleteSpace F := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  choose M hM using fun n : ℕ => Metric.cauchySeq_iff'.1 hu (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨z, hz⟩ := h (Set.range fun n : ℕ => (u (M n), 1 / ((n : ℝ) + 1))) (Set.range_nonempty _) (by
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
    exact ⟨u (max (M n) (M m)), (hM n _ (le_max_left _ _)).le, (hM m _ (le_max_right _ _)).le⟩)
  refine ⟨z, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨M n, fun m hm => ?_⟩
  have h1 := hM n m hm
  have h2 : dist z (u (M n)) ≤ 1 / ((n : ℝ) + 1) := Set.mem_iInter₂.1 hz _ ⟨n, rfl⟩
  have := dist_triangle_right (u m) z (u (M n))
  linarith

variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_eq_of_norm_sub_le_mul {a b : P} {c : ℝ} (hc : c < 1) (h : ‖a - b‖ ≤ c * ‖b‖) : ‖a‖ = ‖b‖ := by
  by_cases hb : b = 0
  · subst hb; simp at h; simp [h]
  · have hb' : 0 < ‖b‖ := norm_pos_iff.2 hb
    have hlt : ‖a - b‖ < ‖b‖ := lt_of_le_of_lt h (by nlinarith)
    have : a = b + (a - b) := by ring
    rw [this]
    exact IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hlt) |>.trans (max_eq_left hlt.le)

lemma exists_pow_pow_eq_of_forall_exists_pow_eq {p : ℕ} {P₀ : Subfield P} (hS : ∀ x ∈ P₀, ∃ y ∈ P₀, y ^ p = x) (n : ℕ) :
    ∀ x ∈ P₀, ∃ y ∈ P₀, y ^ p ^ n = x := by
  induction n with
  | zero => intro x hx; exact ⟨x, hx, by simp⟩
  | succ n ih =>
    intro x hx
    obtain ⟨e, he, rfl⟩ := hS x hx
    obtain ⟨d, hd, rfl⟩ := ih e he
    exact ⟨d, hd, by rw [← pow_mul, pow_succ]⟩

lemma eq_of_forall_exists_roots_norm_sub_le {p : ℕ} [Fact p.Prime] [CharP P p] {c : ℝ} (hc : c < 1) {a b : P}
    (h : ∀ n : ℕ, ∃ a' b' : P, a = a' ^ p ^ n ∧ b = b' ^ p ^ n ∧ ‖a' - b'‖ ≤ c * ‖b'‖) : a = b := by
  set c' := max c 0
  have hc'0 : 0 ≤ c' := le_max_right _ _
  have hc'1 : c' < 1 := max_lt hc one_pos
  have hb : ∀ n : ℕ, ‖a - b‖ ≤ c' ^ n * ‖b‖ := by
    intro n
    obtain ⟨a', b', ha, hb, hab⟩ := h n
    have hab' : ‖a' - b'‖ ≤ c' * ‖b'‖ :=
      hab.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    rw [ha, hb, ← sub_pow_char_pow, norm_pow, norm_pow]
    have hpn : n ≤ p ^ n := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
    calc ‖a' - b'‖ ^ p ^ n ≤ (c' * ‖b'‖) ^ p ^ n := pow_le_pow_left₀ (norm_nonneg _) hab' _
      _ = c' ^ p ^ n * ‖b'‖ ^ p ^ n := mul_pow _ _ _
      _ ≤ c' ^ n * ‖b'‖ ^ p ^ n :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hc'0 hc'1.le hpn) (by positivity)
  have ht : Filter.Tendsto (fun n : ℕ => c' ^ n * ‖b‖) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc'0 hc'1).mul_const ‖b‖
  have h0 : ‖a - b‖ ≤ 0 := ge_of_tendsto' ht hb
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

section
variable {K' : Subfield P} (ι : K' →+* P) {c : ℝ} (hc : c < 1) (hι : ∀ g : K', ‖ι g - g‖ ≤ c * ‖g‖)
include hc hι

lemma norm_embedding_apply (g : K') : ‖ι g‖ = ‖(g : P)‖ := norm_eq_of_norm_sub_le_mul hc (hι g)

lemma embedding_apply_eq_of_mem {p : ℕ} [Fact p.Prime] [CharP P p] {P₀ : Subfield P} (hS : ∀ x ∈ P₀, ∃ y ∈ P₀, y ^ p = x)
    (hle : P₀ ≤ K') (g : K') (hg : (g : P) ∈ P₀) : ι g = g := by
  refine eq_of_forall_exists_roots_norm_sub_le (p := p) hc fun n => ?_
  obtain ⟨d, hd, hdg⟩ := exists_pow_pow_eq_of_forall_exists_pow_eq hS n _ hg
  let d' : K' := ⟨d, hle hd⟩
  have hg' : g = d' ^ p ^ n := Subtype.ext (by simp [d', hdg])
  refine ⟨ι d', d, by rw [hg', map_pow], hdg.symm, hι d'⟩

lemma isometry_embedding : Isometry ι :=
  AddMonoidHomClass.isometry_of_norm ι fun g => norm_embedding_apply ι hc hι g

lemma isClosed_fieldRange_of_sphericallyComplete (hsph : Desingularization.AbsorbingWords.SphericallyComplete K') : IsClosed (ι.fieldRange : Set P) := by
  have : CompleteSpace K' := completeSpace_of_sphericallyComplete hsph
  rw [RingHom.coe_fieldRange]
  exact (isometry_embedding ι hc hι).isUniformInducing.isComplete_range.isClosed

lemma le_fieldRange_of_forall_exists_pow_eq {p : ℕ} [Fact p.Prime] [CharP P p] {P₀ : Subfield P}
    (hS : ∀ x ∈ P₀, ∃ y ∈ P₀, y ^ p = x) (hle : P₀ ≤ K') : P₀ ≤ ι.fieldRange := by
  intro x hx
  exact ⟨⟨x, hle hx⟩, embedding_apply_eq_of_mem ι hc hι hS hle ⟨x, hle hx⟩ hx⟩

lemma isOrthonormalPBasis_fieldRange {p j : ℕ} (u : Fin j → K') (h : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) :
    Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun i => (⟨ι (u i), ⟨_, rfl⟩⟩ : ι.fieldRange)) := by
  classical
  set φ : K' →+* ι.fieldRange := ι.rangeRestrictField
  have hφ : ∀ g, (φ g : P) = ι g := fun g => rfl
  have hv : (fun i => (⟨ι (u i), ⟨_, rfl⟩⟩ : ι.fieldRange)) = fun i => φ (u i) := by
    funext i; exact Subtype.ext rfl
  have hs : Function.Surjective φ := fun y => by
    obtain ⟨x, hx⟩ := y.2
    exact ⟨x, Subtype.ext hx⟩
  have hn : ∀ g, ‖φ g‖ = ‖g‖ := fun g => norm_embedding_apply ι hc hι g
  rw [hv]
  refine ⟨fun y => ?_, fun a J => ?_⟩
  · obtain ⟨x, rfl⟩ := hs y
    obtain ⟨b, hb⟩ := h.1 x
    exact ⟨fun I => φ (b I), by rw [hb]; simp [map_sum, map_mul, map_prod, map_pow]⟩
  · choose b hb using fun I => hs (a I)
    have hab : a = fun I => φ (b I) := funext fun I => (hb I).symm
    obtain ⟨h1, h2⟩ := h.2 b J
    subst hab
    refine ⟨?_, fun m => by rw [hn]; exact h2 m⟩
    rw [hn]
    have : (∑ I, (∏ m, φ (u m) ^ (I m : ℕ)) * φ (b I) ^ p) =
        φ (∑ I, (∏ m, u m ^ (I m : ℕ)) * b I ^ p) := by
      simp [map_sum, map_mul, map_prod, map_pow]
    rw [this, hn]; exact h1

end

end Desingularization.LogResolution.AnalyticFrames.AffinoidGeneration
