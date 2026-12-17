import Desingularization.SemistableReduction.ImmediateRadicialExtensions.VirtualCoordinateDefs
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.DistanceToSubfield
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.OrthonormalPowerBasis

variable {M : Type u} [NormedField M] [IsUltrametricDist M]

structure IsOrthonormalPowBasis (q : ℕ) {T : Type} [Fintype T] (β : T → M) (F : Set M) : Prop where
  le1 : ∀ t, ‖β t‖ ≤ 1
  mem : ∀ t, β t ∈ F
  span : ∀ x : M, ∃ a : T → M, x = ∑ t, β t * a t ^ q
  orth : ∀ (a : T → M) t, ‖a t‖ ^ q ≤ ‖∑ t', β t' * a t' ^ q‖
  comp : ∀ x ∈ F, ∀ a : T → M, x = ∑ t, β t * a t ^ q → ∀ t, a t ∈ F

variable {p : ℕ} [Fact p.Prime] [CharP M p]

lemma sum_pow_char_pow {T : Type} [Fintype T] (f : T → M) (n : ℕ) :
    (∑ t, f t) ^ p ^ n = ∑ t, f t ^ p ^ n := by rw [_root_.sum_pow_char_pow]

lemma IsOrthonormalPowBasis.mul_pow_pow {n m : ℕ} {T T' : Type} [Fintype T] [Fintype T'] {β : T → M} {γ : T' → M}
    {F : Subfield M} (hβ : IsOrthonormalPowBasis (p ^ n) β F) (hγ : IsOrthonormalPowBasis (p ^ m) γ F) :
    IsOrthonormalPowBasis (p ^ (m + n)) (fun tt : T × T' => β tt.1 * γ tt.2 ^ p ^ n) F := by
  have key : ∀ c : T × T' → M, ∑ tt : T × T', β tt.1 * γ tt.2 ^ p ^ n * c tt ^ p ^ (m + n) =
      ∑ t, β t * (∑ t', γ t' * c (t, t') ^ p ^ m) ^ p ^ n := by
    intro c
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [sum_pow_char_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t' _ => ?_
    rw [mul_pow, ← pow_mul, ← pow_add]; ring
  refine ⟨fun tt => ?_, fun tt => ?_, fun x => ?_, fun c tt => ?_, fun x hx c hc tt => ?_⟩
  · rw [norm_mul, norm_pow]
    exact mul_le_one₀ (hβ.le1 _) (by positivity) (pow_le_one₀ (norm_nonneg _) (hγ.le1 _))
  · exact F.mul_mem (hβ.mem _) (F.pow_mem (hγ.mem _) _)
  · obtain ⟨a, ha⟩ := hβ.span x
    choose b hb using fun t => hγ.span (a t)
    refine ⟨fun tt => b tt.1 tt.2, ?_⟩
    rw [key]; conv_lhs => rw [ha]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← hb t]
  · rw [key]
    have h1 := hβ.orth (fun t => ∑ t', γ t' * c (t, t') ^ p ^ m) tt.1
    have h2 := hγ.orth (fun t' => c (tt.1, t')) tt.2
    calc ‖c tt‖ ^ p ^ (m + n) = (‖c (tt.1, tt.2)‖ ^ p ^ m) ^ p ^ n := by rw [← pow_mul, ← pow_add]
      _ ≤ ‖∑ t', γ t' * c (tt.1, t') ^ p ^ m‖ ^ p ^ n :=
          pow_le_pow_left₀ (by positivity) h2 _
      _ ≤ _ := h1
  · rw [key] at hc
    have h1 := hβ.comp x hx _ hc tt.1
    exact hγ.comp _ h1 (fun t' => c (tt.1, t')) rfl tt.2

lemma IsOrthonormalPowBasis.pow_zero_const_one (F : Subfield M) : IsOrthonormalPowBasis (p ^ 0) (fun _ : Unit => (1 : M)) F := by
  refine ⟨fun _ => by simp, fun _ => F.one_mem, fun x => ⟨fun _ => x, by simp⟩,
    fun a t => by simp, fun x hx a ha t => ?_⟩
  simp at ha; rw [← ha]; exact hx

lemma IsOrthonormalPowBasis.exists_of_pow_one {T : Type} [Fintype T] {β : T → M} {F : Subfield M} (hβ : IsOrthonormalPowBasis (p ^ 1) β F) :
    ∀ n : ℕ, ∃ (T' : Type) (_ : Fintype T') (γ : T' → M), IsOrthonormalPowBasis (p ^ n) γ F
  | 0 => ⟨Unit, inferInstance, _, IsOrthonormalPowBasis.pow_zero_const_one F⟩
  | n + 1 => by
    obtain ⟨T', _, γ, hγ⟩ := IsOrthonormalPowBasis.exists_of_pow_one hβ n
    exact ⟨T × T', inferInstance, _, IsOrthonormalPowBasis.mul_pow_pow hβ hγ⟩

end Desingularization.SemistableReduction.AlgClosedValuedFields.OrthonormalPowerBasis
