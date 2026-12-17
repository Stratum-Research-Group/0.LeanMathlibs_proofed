import Desingularization.LogResolution.OrthonormalFrames.RestrictedRelationsTransfer
import Desingularization.LogResolution.OrthonormalFrames.OrthonormalFlagBasis
import Desingularization.LogResolution.OrthonormalFrames.TateAlgebraDecomposition
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.ClosedGeneratedSubring
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.DeckTransformations Desingularization.PolydiscAutomorphisms.SubstitutionInverse

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ}

lemma isClosed_coeffField [CompleteSpace P] (T : UltrametricSetting p η n n' j) : IsClosed (T.K' : Set P) := by
  have : CompleteSpace T.K' := Desingularization.PolydiscAutomorphisms.SubstitutionInverse.completeSpace_of_sphericallyComplete T.sph
  exact (completeSpace_coe_iff_isComplete.1 this).isClosed

lemma exists_coeffField_norm_eq (T : UltrametricSetting p η n n' j) (r : ℝ) (hr : 0 ≤ r) : ∃ c : T.K', ‖c‖ = r := by
  obtain ⟨x, hx, hxr⟩ := T.P₀_onto r hr
  exact ⟨⟨x, T.le₁ hx⟩, hxr⟩

def spanRangeSubring (T : UltrametricSetting p η n n' j) : Subring P where
  carrier := Submodule.span T.K' (Set.range η)
  mul_mem' {a b} ha hb := by
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, rfl⟩ := hx
      induction hb using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨g', rfl⟩ := hy
        exact Submodule.subset_span ⟨g * g', map_mul η g g'⟩
      | zero => simp
      | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
      | smul c y _ hy =>
        rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy
    | zero => simp
    | add x z _ _ hx hz => rw [add_mul]; exact Submodule.add_mem _ hx hz
    | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx
  one_mem' := Submodule.subset_span ⟨1, map_one η⟩
  add_mem' := Submodule.add_mem _
  zero_mem' := Submodule.zero_mem _
  neg_mem' := Submodule.neg_mem _

lemma mem_spanRangeSubring_of_mem_coeffField (T : UltrametricSetting p η n n' j) {c : P} (hc : c ∈ T.K') : c ∈ spanRangeSubring T := by
  have : c = (⟨c, hc⟩ : T.K') • η 1 := by rw [map_one, Subfield.smul_def, smul_eq_mul, mul_one]
  rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)

lemma mem_span_of_mem_closure (T : UltrametricSetting p η n n' j) {z : P}
    (hz : z ∈ Subring.closure ((T.K' : Set P) ∪ Set.range η)) :
    z ∈ Submodule.span T.K' (Set.range η) := by
  have : Subring.closure ((T.K' : Set P) ∪ Set.range η) ≤ spanRangeSubring T := by
    rw [Subring.closure_le]
    rintro y (hy | ⟨g, rfl⟩)
    · exact mem_spanRangeSubring_of_mem_coeffField T hy
    · exact Submodule.subset_span ⟨g, rfl⟩
  exact this hz

lemma exists_finset_of_mem_span (T : UltrametricSetting p η n n' j) {z : P} (hz : z ∈ Submodule.span T.K' (Set.range η)) :
    ∃ S : Finset K, ∀ V : Submodule T.K' P, (∀ g ∈ S, η g ∈ V) → z ∈ V := by
  classical
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hz
  exact ⟨c.support, fun V hV => Submodule.sum_mem _ fun g hg => Submodule.smul_mem _ _ (hV g hg)⟩

lemma linearIndependent_of_isOrthonormalFlagBasis (T : UltrametricSetting p η n n' j) {M : ℕ} {h : Fin M → K} {A : Matrix (Fin M) (Fin M) P}
    (hOrthonormalFlag : IsOrthonormalFlagBasis T h A) : LinearIndependent T.K' (fun a => η (h a)) := by
  classical
  set x : Fin M → P := fun a => ∑ l, A a l * η (h l) with hxdef
  have hxli : LinearIndependent T.K' x := by
    rw [Fintype.linearIndependent_iff]
    intro g hg a
    have := hOrthonormalFlag.orth (fun b => (g b : P)) (fun b => (g b).2) a
    have e : ∑ b, (g b : P) * ∑ l, A b l * η (h l) = 0 := by
      rw [← hg]; simp only [Subfield.smul_def, smul_eq_mul, hxdef]
    rw [e, norm_zero] at this
    exact Subtype.ext (norm_le_zero_iff.1 this)
  have hle : Submodule.span T.K' (Set.range x) ≤
      Submodule.span T.K' (Set.range fun a => η (h a)) := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    apply Submodule.sum_mem; intro l _
    have hA := hOrthonormalFlag.mem a l
    have : A a l * η (h l) = (⟨A a l, hA⟩ : T.K') • η (h l) := by
      rw [Subfield.smul_def, smul_eq_mul]
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  rw [linearIndependent_iff_card_le_finrank_span]
  have h1 := linearIndependent_iff_card_le_finrank_span.1 hxli
  refine h1.trans ?_
  unfold Set.finrank
  have : FiniteDimensional T.K' (Submodule.span T.K' (Set.range fun a => η (h a))) :=
    FiniteDimensional.span_of_finite _ (Set.finite_range _)
  exact Submodule.finrank_mono hle

lemma exists_mvPolynomial_eval₂_eq_of_mem_adjoin (T : UltrametricSetting p η n n' j) {M : ℕ} (x : Fin M → P) (G : Set K)
    (hG : ∀ g ∈ G, η g ∈ Submodule.span T.K' (Set.range x)) :
    ∀ g ∈ Algebra.adjoin T.B₀ G, ∃ Q : MvPolynomial (Fin M) T.K',
      MvPolynomial.eval₂ T.K'.subtype x Q = η g := by
  intro g hg
  induction hg using Algebra.adjoin_induction with
  | mem g hg =>
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun T.K').1 (hG g hg)
    refine ⟨∑ a, MvPolynomial.C (c a) * MvPolynomial.X a, ?_⟩
    rw [← hc]
    simp [MvPolynomial.eval₂_sum, Subfield.smul_def]
  | algebraMap b =>
    refine ⟨MvPolynomial.C ⟨η (algebraMap T.B₀ K b), T.B₀_le _ (by simp)⟩, ?_⟩
    rw [MvPolynomial.eval₂_C]; rfl
  | add a b _ _ ha hb =>
    obtain ⟨Q1, h1⟩ := ha; obtain ⟨Q2, h2⟩ := hb
    exact ⟨Q1 + Q2, by rw [MvPolynomial.eval₂_add, h1, h2, map_add]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨Q1, h1⟩ := ha; obtain ⟨Q2, h2⟩ := hb
    exact ⟨Q1 * Q2, by rw [MvPolynomial.eval₂_mul, h1, h2, map_mul]⟩

lemma eval₂_mem_closure (T : UltrametricSetting p η n n' j) {M : ℕ} (x : Fin M → P)
    (Q : MvPolynomial (Fin M) T.K') :
    MvPolynomial.eval₂ T.K'.subtype x Q ∈ Subring.closure ((T.K' : Set P) ∪ Set.range x) := by
  induction Q using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.eval₂_C]; exact Subring.subset_closure (Or.inl c.2)
  | add f g hf hg => rw [MvPolynomial.eval₂_add]; exact Subring.add_mem _ hf hg
  | mul_X f a hf =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    exact Subring.mul_mem _ hf (Subring.subset_closure (Or.inr ⟨a, rfl⟩))

end
end Desingularization.LogResolution.DeckTransformations.ClosedGeneratedSubring
