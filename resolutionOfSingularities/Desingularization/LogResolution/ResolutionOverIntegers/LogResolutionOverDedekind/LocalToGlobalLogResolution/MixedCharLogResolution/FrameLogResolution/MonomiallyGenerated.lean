import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ComponentConductor
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
open scoped Pointwise

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonomialBlowupCenter

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem coe_ne_zero_of_not_mem {A : Subalgebra k K} {p : Ideal A} {b : A} (hb : b ∉ p) : (b : K) ≠ 0 :=
  fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact zero_mem _)

theorem le_localizationAt (A : Subalgebra k K) (p : Ideal A) : A ≤ localizationAt A p :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem mem_localizationAt_iff {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) {x : K} :
    x ∈ localizationAt A p ↔ ∃ a b : A, b ∉ p ∧ x = a / b := by
  have h1 : (1 : A) ∉ p := (Ideal.ne_top_iff_one p).1 hp.ne_top
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨b, hb, rfl⟩
      · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
      · exact ⟨1, b, hb, by simp⟩
    | algebraMap r => exact ⟨algebraMap k A r, 1, h1, by simp⟩
    | add x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a
      obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * t + s * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by
        push_cast; rw [div_add_div _ _ (coe_ne_zero_of_not_mem hs) (coe_ne_zero_of_not_mem ht)]⟩
    | mul x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a
      obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by
        push_cast; rw [div_mul_div_comm]⟩
  · rintro ⟨a, b, hb, rfl⟩
    rw [div_eq_mul_inv]
    exact mul_mem (le_localizationAt A p a.2) (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩))

theorem mul_mem_boundaryMonoid {π : IdealSheaf k K} {R : Subalgebra k K} {a b : K} (ha : a ∈ boundaryMonoid π R) (hb : b ∈ boundaryMonoid π R) :
    a * b ∈ boundaryMonoid π R := by
  refine ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, fun f hf => ?_⟩
  obtain ⟨hfR, n, hn⟩ := ha.2.2 hf
  obtain ⟨-, m, hm⟩ := hb.2.2 hf
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (show f ^ n ∈ Submodule.span R {a} from hn)
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 (show f ^ m ∈ Submodule.span R {b} from hm)
  refine ⟨hfR, n + m, Submodule.mem_span_singleton.2 ⟨r * s, ?_⟩⟩
  simp only [Subalgebra.smul_def, smul_eq_mul] at hr hs ⊢
  rw [pow_add, ← hr, ← hs]
  push_cast
  ring

theorem spanIn_subset {R : Subalgebra k K} {S : Set K} (hS : S ⊆ R) : spanIn R S ⊆ R := by
  intro x hx
  have h1 : x ∈ (1 : Submodule R K) :=
    Submodule.span_le.2 (fun s hs => Submodule.mem_one.2 ⟨⟨s, hS hs⟩, rfl⟩) hx
  obtain ⟨y, hy⟩ := Submodule.mem_one.1 h1
  rw [← hy]
  exact y.2

theorem one_mem_boundaryMonoid {π : IdealSheaf k K} {R : Subalgebra k K} (hπ : π R ⊆ R) : (1 : K) ∈ boundaryMonoid π R := by
  refine ⟨R.one_mem, one_ne_zero, fun f hf => ⟨hπ hf, 1, ?_⟩⟩
  rw [pow_one]
  exact Submodule.mem_span_singleton.2 ⟨⟨f, hπ hf⟩, by simp [Subalgebra.smul_def]⟩

def IsMonomiallyGenerated (π : IdealSheaf k K) (R : Subalgebra k K) (X : Submodule R K) : Prop :=
  ∃ G : Set K, G ⊆ boundaryMonoid π R ∧ X = Submodule.span R G

theorem IsMonomiallyGenerated.mul {π : IdealSheaf k K} {R : Subalgebra k K} {X Y : Submodule R K} (hX : IsMonomiallyGenerated π R X) (hY : IsMonomiallyGenerated π R Y) :
    IsMonomiallyGenerated π R (X * Y) := by
  obtain ⟨G, hG, rfl⟩ := hX
  obtain ⟨H, hH, rfl⟩ := hY
  refine ⟨G * H, ?_, Submodule.span_mul_span _ _ _⟩
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact mul_mem_boundaryMonoid (hG ha) (hH hb)

theorem IsMonomiallyGenerated.one {π : IdealSheaf k K} {R : Subalgebra k K} (h1 : (1 : K) ∈ boundaryMonoid π R) : IsMonomiallyGenerated π R 1 :=
  ⟨{1}, by simpa using h1, Submodule.one_eq_span⟩

theorem IsMonomiallyGenerated.pow {π : IdealSheaf k K} {R : Subalgebra k K} (h1 : (1 : K) ∈ boundaryMonoid π R) {X : Submodule R K}
    (hX : IsMonomiallyGenerated π R X) (n : ℕ) : IsMonomiallyGenerated π R (X ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact IsMonomiallyGenerated.one h1
  | succ n ih => rw [pow_succ]; exact ih.mul hX

theorem IsMonomiallyGenerated.sup {π : IdealSheaf k K} {R : Subalgebra k K} {X Y : Submodule R K} (hX : IsMonomiallyGenerated π R X) (hY : IsMonomiallyGenerated π R Y) :
    IsMonomiallyGenerated π R (X ⊔ Y) := by
  obtain ⟨G, hG, rfl⟩ := hX
  obtain ⟨H, hH, rfl⟩ := hY
  exact ⟨G ∪ H, Set.union_subset hG hH, (Submodule.span_union _ _).symm⟩

theorem isMonomialIdealAt_of_isMonomiallyGenerated {π J : IdealSheaf k K} {R : Subalgebra k K} {X : Submodule R K} (hX : IsMonomiallyGenerated π R X)
    (hJ : J R = (X : Set K)) : IsMonomialIdealAt π J R := by
  obtain ⟨G, hG, rfl⟩ := hX
  unfold IsMonomialIdealAt
  rw [hJ]
  show ((Submodule.span R G : Submodule R K) : Set K) =
    ((Submodule.span R (((Submodule.span R G : Submodule R K) : Set K) ∩ boundaryMonoid π R) : Submodule R K) : Set K)
  congr 1
  exact le_antisymm (Submodule.span_mono (fun x hx => ⟨Submodule.subset_span hx, hG hx⟩))
    (Submodule.span_le.2 (fun x hx => hx.1))

theorem idealMul_powAddDivisorIdeal_eq (JJ : IdealSheaf k K) (Ds : Set (Subalgebra k K)) (e : ℕ) (R : Subalgebra k K) :
    idealMul JJ (powAddDivisorIdeal JJ Ds e) R = ((Submodule.span R (JJ R) *
      (Submodule.span R (JJ R) ^ e ⊔ Submodule.span R (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal Ds R)) : Submodule R K) : Set K) := by
  have hset : {f | ∃ a ∈ JJ R, ∃ b ∈ powAddDivisorIdeal JJ Ds e R, f = a * b} = JJ R * powAddDivisorIdeal JJ Ds e R := by
    ext f
    simp only [Set.mem_setOf_eq, Set.mem_mul]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a, ha, b, hb, rfl⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a, ha, b, hb, rfl⟩
  show ((Submodule.span R {f | ∃ a ∈ JJ R, ∃ b ∈ powAddDivisorIdeal JJ Ds e R, f = a * b} : Submodule R K) : Set K) = _
  rw [hset, ← Submodule.span_mul_span]
  congr 2
  show Submodule.span R ((Submodule.span R (((Submodule.span R (JJ R)) ^ e : Submodule R K) ∪
    Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal Ds R) : Submodule R K) : Set K) = _
  rw [Submodule.span_eq, Submodule.span_union, Submodule.span_eq]

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonomialBlowupCenter
